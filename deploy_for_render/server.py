#!/usr/bin/env python3
"""RPG游戏局域网联机服务器：静态托管 + 2~4人 WebSocket 房间。"""
import argparse
import asyncio
import json
import os
import random
import re
import socket
import threading
import time
import webbrowser
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict

from aiohttp import WSMsgType, web

PROTOCOL_VERSION = 1
MAX_PLAYERS = 4
ROOM_RE = re.compile(r"^[A-Z0-9]{6}$")
COLORS = ("#68d8c0", "#ff8a80", "#ffd166", "#8ab4ff")


def room_code() -> str:
    alphabet = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"
    return "".join(random.choice(alphabet) for _ in range(6))


def clean_name(value) -> str:
    name = "".join(ch for ch in str(value or "冒险者").strip() if ch not in "<>\r\n\t")
    return name[:12] or "冒险者"


def safe_number(value, low, high, default=0.0):
    try:
        return max(low, min(high, float(value)))
    except (TypeError, ValueError):
        return default


def safe_insect_looks(value):
    if not isinstance(value, dict):
        return None
    color = str(value.get("color", ""))[:20]
    icon = str(value.get("icon", ""))[:4]
    if not icon or not color.startswith("#") or len(color) not in (4, 5, 7, 9):
        return None
    return {
        "name": str(value.get("name", "昆虫"))[:20],
        "icon": icon,
        "color": color,
        "r": safe_number(value.get("r"), 1, 32, 6),
        "score": safe_number(value.get("score"), 0, 9999, 0),
        "speed": safe_number(value.get("speed"), 0, 999, 0),
        "habitat": str(value.get("habitat", ""))[:20],
    }


@dataclass
class Client:
    player_id: str
    ws: web.WebSocketResponse
    name: str
    color: str
    room: str
    last_seen: float = field(default_factory=time.monotonic)
    last_state_at: float = 0.0
    state: dict = field(default_factory=dict)
    # v6 怪物同步限速字段
    last_enemy_spawn_at: float = 0.0
    last_enemy_state_at: float = 0.0
    last_enemy_snapshot_at: float = 0.0
    # v10 建筑同步限速字段
    last_building_at: float = 0.0
    # v13 箱子内容同步限速字段 (与 last_building_at 独立 — 客户端建箱子时
    # 几乎同时发 build_place + chest_update, 间隔 < 0.15s, 共用会被吃掉)
    last_chest_update_at: float = 0.0
    # v11 昆虫同步限速字段
    last_insect_snapshot_at: float = 0.0


class RoomManager:
    """内存房间后端；未来可用同一接口替换 Redis/云后端。"""
    def __init__(self):
        self.rooms: Dict[str, Dict[str, Client]] = {}
        # 怪物权威状态 — v6 怪物同步. 每个房间一个 List[dict].
        # enemy dict 字段: i, type, x, y, hp, maxHp, damage, speed, xp, r, isBoss, tx, ty, dead
        self.enemies: Dict[str, List[dict]] = {}
        # 房间怪物 i -> 下一个可用整数 id; i 在房间内是稳定 id.
        self.enemy_seq: Dict[str, int] = {}
        # v9 天气/时间权威状态 — host 是权威. 房间空时为 0/'clear'.
        # day_time: 自创建以来累计秒数; weather_type: 'clear'/'rain'/'thunderstorm'/'sandstorm'.
        # host 退出后冻结; 新 host 接管时沿用当前值.
        self.day_time: Dict[str, float] = {}
        self.weather_type: Dict[str, str] = {}
        # v10 建筑权威状态 — server 是权威 (P29 表格). 房间级 List[dict].
        # building dict 字段: bid (uuid), id ('wood_floor' 之类), tx, ty, owner (pid), at (ms timestamp).
        # 玩家 A 放的房子, 玩家 B 也立即看到; 玩家 B 也可以拆除 A 的房子 (返还材料也走 broadcast).
        self.buildings: Dict[str, List[dict]] = {}
        self.building_seq: Dict[str, int] = {}
        # v11 昆虫权威状态 — server 是权威.
        # insect dict 字段: i (index, client 单调增), type ('butterfly'/'firefly'/...),
        #   tx, ty (tile coords), alive (bool), phase (0..TAU 视觉用,server 偶尔同步种子),
        #   vx, vy (方向速度). client 端 INSECT_TYPES 是 const, type 字段足够走 cfg 路线.
        # 27 只昆虫 × 50 字节 = ~1.4KB/s 初始下发 + 200ms snapshot.
        self.insects: Dict[str, List[dict]] = {}
        # 树/石头变化：初始地图由纯函数生成，只记录被采集后的稀疏变化。
        self.resource_changes: Dict[str, Dict[str, dict]] = {}
        # v12 农场权威状态: 房间级 List[dict] (见 create 注释).
        self.farm_tiles: Dict[str, List[dict]] = {}
        # v13 箱子内容权威状态 — server 是权威 (P29 表格). 房间级 List[dict].
        # chest dict 字段: bid (uuid, 与对应建筑 __bid 一致), type ('chest_wood'/'chest_iron'/'chest_diamond'),
        #   items (list, 每个 {type, count} 或 None), label, labelEmoji, locked (bool), lockCode (str).
        # 任意玩家放/取/锁/标签都广播 peer_chest_update 给其他人, 晚加入者从 welcome 收到全量.
        # 拆箱子时由 build_remove 广播 peer_build_remove 即可, 但 chests 列表也要同步清理,
        #   所以这里多加一个 chest_remove handler 用于同步删 chests[] (但不动 buildings — 走原 build_remove 链路).
        self.chests: Dict[str, List[dict]] = {}

    def create(self, preferred: str = "") -> str:
        code = preferred or room_code()
        while not preferred and code in self.rooms:
            code = room_code()
        self.rooms[code] = {}
        self.enemies[code] = []
        self.enemy_seq[code] = 0
        # v9: 新房间从 0/'clear' 开始; 既存房间 (例如 host 退出后接管) 保留上次状态.
        self.day_time.setdefault(code, 0.0)
        self.weather_type.setdefault(code, "clear")
        # v10: 新房间无建筑; 既存房间沿用.
        self.buildings.setdefault(code, [])
        self.building_seq.setdefault(code, 0)
        # v11: 新房间无昆虫; HTML 启动 game 时 push_initial_insects 把所有昆虫一次性发送
        # (v11 insects 初始化交给 client + serve 一致的 spawned 列表, 见 handler)
        self.insects.setdefault(code, [])
        self.resource_changes.setdefault(code, {})
        # v12 农场权威状态 — server 是权威 (P29 表格). 房间级 List[dict].
        # farm dict 字段: tx, ty, state ('tilled'/'planted'/'growing'/'mature'),
        #   crop (seed id 或 null), watered (bool), plantedAt, wetAt, owner (pid).
        # 任意玩家翻/播/浇/收获都广播 peer_farm_state 给其他人, 晚加入者从 welcome 收到全量.
        self.farm_tiles.setdefault(code, [])
        # v13: 新房间无 chests 数据; 既存房间沿用. (锁和内容都跟着走.)
        self.chests.setdefault(code, [])
        return code

    def get(self, code: str):
        return self.rooms.get(code)

    def remove(self, client: Client):
        room = self.rooms.get(client.room)
        if not room:
            return
        room.pop(client.player_id, None)
        if not room:
            self.rooms.pop(client.room, None)
            # 房间清空时清掉怪物 (v6 怪物是房间级权威)
            self.enemies.pop(client.room, None)
            self.enemy_seq.pop(client.room, None)
            # v9: 房间空时清掉 day_time/weather_type, 下次创建从 0/'clear' 重新开始.
            self.day_time.pop(client.room, None)
            self.weather_type.pop(client.room, None)
            # v10: 房间空时清掉 buildings, 下次创建从空重新开始.
            self.buildings.pop(client.room, None)
            self.building_seq.pop(client.room, None)
            # v11: 房间空时清掉 insects.
            self.insects.pop(client.room, None)
            self.resource_changes.pop(client.room, None)
            # v12: 房间空时清掉 farm_tiles.
            self.farm_tiles.pop(client.room, None)
            # v13: 房间空时清掉 chests.
            self.chests.pop(client.room, None)


async def send_json(ws, payload):
    if not ws.closed:
        await ws.send_str(json.dumps(payload, ensure_ascii=False, separators=(",", ":")))


async def broadcast(manager, room_code_value, payload, exclude=None):
    room = manager.get(room_code_value) or {}
    dead = []
    text = json.dumps(payload, ensure_ascii=False, separators=(",", ":"))
    for pid, member in tuple(room.items()):
        if pid == exclude or member.ws.closed:
            continue
        try:
            await member.ws.send_str(text)
        except (ConnectionError, RuntimeError):
            dead.append(member)
    for member in dead:
        manager.remove(member)


def member_view(c: Client):
    return {"id": c.player_id, "name": c.name, "color": c.color, "state": c.state}


async def ws_handler(request):
    manager: RoomManager = request.app["rooms"]
    ws = web.WebSocketResponse(heartbeat=15, max_msg_size=8192)
    await ws.prepare(request)
    client = None
    try:
        first = await asyncio.wait_for(ws.receive(), timeout=10)
        if first.type != WSMsgType.TEXT:
            await ws.close(code=4000, message=b"hello required")
            return ws
        try:
            hello = json.loads(first.data)
        except json.JSONDecodeError:
            hello = {}
        if hello.get("t") != "hello" or hello.get("ver") != PROTOCOL_VERSION:
            await send_json(ws, {"t": "error", "code": "version", "message": "联机版本不一致"})
            await ws.close()
            return ws

        action = hello.get("action")
        requested = str(hello.get("room", "")).strip().upper()
        if action == "create":
            if requested and not ROOM_RE.fullmatch(requested):
                await send_json(ws, {"t": "error", "code": "invalid_room", "message": "自定房间号必须是 6 位字母或数字"})
                await asyncio.sleep(0.4)
                await ws.close()
                return ws
            if requested and manager.get(requested) is not None:
                await send_json(ws, {"t": "error", "code": "room_exists", "message": f"房间 {requested} 已存在 — 请换一个 6 位房间号"})
                await asyncio.sleep(0.4)
                await ws.close()
                return ws
            requested = manager.create(requested)
        elif action != "join" or not ROOM_RE.fullmatch(requested) or manager.get(requested) is None:
            msg = "请输入正确的 6 位房间号" if not ROOM_RE.fullmatch(requested) else f"房间 {requested} 不存在 — 请确认房主分享的 6 位房间号"
            await send_json(ws, {"t": "error", "code": "room_not_found", "message": msg})
            await asyncio.sleep(0.4)
            await ws.close()
            return ws

        room = manager.get(requested)
        if len(room) >= MAX_PLAYERS:
            await send_json(ws, {"t": "error", "code": "room_full", "message": "房间已满（最多4人）"})
            await ws.close()
            return ws

        pid = f"P{random.randrange(1000, 10000)}"
        while pid in room:
            pid = f"P{random.randrange(1000, 10000)}"
        color = COLORS[len(room) % len(COLORS)]
        client = Client(pid, ws, clean_name(hello.get("name")), color, requested)
        # v6: 房间怪物在 welcome 时一次性发给新 joiner, 避免历史 spawn 风暴.
        # 同时附带 host_id (房间第一个 joiner = host), 让客户端决定谁跑 AI / 谁推 enemy_state.
        # 注意: 计算 host_id 必须在 room[pid]=client 之前, 否则 self 永远第一个.
        host_id = next(iter(room.keys()), pid)  # 若房间空, 则新加入者自己是 host.
        room[pid] = client
        enemy_snapshot = list(manager.enemies.get(requested, []))
        # v9: 下发房间当前权威 day_time / weather_type, 让新加入者 base 一致.
        welcome_day_time = float(manager.day_time.get(requested, 0.0))
        welcome_weather_type = str(manager.weather_type.get(requested, "clear"))
        # v10: 下发房间当前所有建筑, 让新加入者直接 spawnBuildings 批量渲染.
        welcome_buildings = list(manager.buildings.get(requested, []))
        # v11: 下发房间当前昆虫权威状态 (由 host 在 game 启动时 push_initial 一次性填入).
        welcome_insects = list(manager.insects.get(requested, []))
        welcome_resource_changes = list(manager.resource_changes.get(requested, {}).values())
        # v12: 下发房间当前农场状态.
        welcome_farm_tiles = list(manager.farm_tiles.get(requested, []))
        # v13: 下发房间当前所有箱子内容/锁/标签 — 让新加入者直接 applyChestInitial 一次性灌入.
        # chests 是稀疏的: 只下发确实存在的箱子 (走 __bid 索引). 客人收到后对每个 chest 寻找对应建筑.
        welcome_chests = list(manager.chests.get(requested, []))
        await send_json(ws, {
            "t": "welcome", "ver": PROTOCOL_VERSION, "you": pid, "room": requested,
            "color": color,
            "members": [member_view(c) for c in room.values() if c.player_id != pid],
            "enemies": enemy_snapshot,
            "host_id": host_id,
            "day_time": welcome_day_time,
            "weather_type": welcome_weather_type,
            "buildings": welcome_buildings,
            "insects": welcome_insects,
            "resource_changes": welcome_resource_changes,
            "farm_tiles": welcome_farm_tiles,
            "chests": welcome_chests,
        })
        await broadcast(manager, requested, {"t": "peer_joined", **member_view(client)}, exclude=pid)

        async for msg in ws:
            if msg.type != WSMsgType.TEXT:
                if msg.type in (WSMsgType.ERROR, WSMsgType.CLOSE, WSMsgType.CLOSED):
                    break
                continue
            if len(msg.data) > 8192:
                continue
            try:
                data = json.loads(msg.data)
            except json.JSONDecodeError:
                continue
            client.last_seen = time.monotonic()
            kind = data.get("t")
            if kind == "ping":
                await send_json(ws, {"t": "pong", "ts": data.get("ts"), "serverTs": int(time.time() * 1000)})
            elif kind == "state":
                now = time.monotonic()
                if now - client.last_state_at < 0.045:
                    continue
                client.last_state_at = now
                state = {
                    "x": safe_number(data.get("x"), 0, 2560),
                    "y": safe_number(data.get("y"), 0, 1920),
                    "fx": safe_number(data.get("fx"), -1, 1),
                    "fy": safe_number(data.get("fy"), -1, 1),
                    "hp": safe_number(data.get("hp"), 0, 9999),
                    "maxHp": safe_number(data.get("maxHp"), 1, 9999, 100),
                    "level": int(safe_number(data.get("level"), 1, 999, 1)),
                    "steps": safe_number(data.get("steps"), 0, 1e9),
                    "attack": safe_number(data.get("attack"), 0, 1),
                    "hurt": safe_number(data.get("hurt"), 0, 2),
                    "torch": bool(data.get("torch")),
                    "seq": int(safe_number(data.get("seq"), 0, 2**31 - 1)),
                }
                client.state = state
                # v9: 只有 host 的 dt 用于推进 day_time. 房间当前 host 是 next(iter(room)).
                room_now = manager.get(requested) or {}
                current_host = next(iter(room_now), pid)
                if pid == current_host:
                    dt = safe_number(data.get("dt"), 0, 0.1, 0.0)
                    if dt > 0:
                        prev = float(manager.day_time.get(requested, 0.0))
                        manager.day_time[requested] = prev + dt
                await broadcast(manager, requested, {"t": "peer_state", "id": pid, **state}, exclude=pid)
            elif kind == "attack":
                await broadcast(manager, requested, {
                    "t": "peer_attack", "id": pid,
                    "fx": safe_number(data.get("fx"), -1, 1),
                    "fy": safe_number(data.get("fy"), -1, 1),
                    "combo": int(safe_number(data.get("combo"), 1, 3, 1)),
                }, exclude=pid)
            elif kind == "chat":
                text = "".join(ch for ch in str(data.get("text", "")) if ch not in "<>\r\n")[:80].strip()
                if text:
                    await broadcast(manager, requested, {"t": "chat", "id": pid, "name": client.name, "text": text})
            # ===== v13 箱子内容/门开关同步 (2026-08-15) =====
            # 设计: server 是权威 (P29 表格). 客户端 take/put/lock/label 任何修改本地 chests[] 后,
            # 调 netSend({t:'chest_update', bid, items, label, labelEmoji, locked, lockCode}).
            # server 验证 bid 存在 (房间 chest 列表中) + 限速 + 写权威表 + broadcast peer_chest_update.
            # 拆箱子走原有 build_remove 链路 (peer_build_remove 已包含), 但 chests[] 也要清理,
            # 所以 client 在拆箱子前发 chest_remove, server 同步删.
            # 门开关是低频事件: 不限速, 直接 broadcast peer_door_toggle.
            elif kind == "chest_update":
                bid = str(data.get("bid", "")).strip()[:64]
                items = data.get("items")
                if not bid or not isinstance(items, list):
                    continue
                clist = manager.chests.setdefault(requested, [])
                # 必须 chest 已存在 — 防止 client 乱发不存在的 bid 注入服务器.
                idx = None
                for i, c in enumerate(clist):
                    if isinstance(c, dict) and c.get("bid") == bid:
                        idx = i
                        break
                if idx is None:
                    continue
                # 限速: 同一 client 0.15s 内只接一次 (防 spam, 防止恶意刷广播)
                now = time.monotonic()
                if now - client.last_chest_update_at < 0.15:
                    continue
                client.last_chest_update_at = now
                # 校验并裁剪 items (容量上限 64 格, 每个 {type, count})
                safe_items = []
                for raw in items[:64]:
                    if raw is None:
                        safe_items.append(None)
                        continue
                    if not isinstance(raw, dict):
                        continue
                    tp = str(raw.get("type", ""))[:32]
                    cnt = int(safe_number(raw.get("count"), 0, 999, 1))
                    if not tp:
                        continue
                    safe_items.append({"type": tp, "count": cnt})
                # 截断到当前 type 容量
                chest_type = str(clist[idx].get("type", "chest_wood"))[:20]
                cap = {"chest_wood": 16, "chest_iron": 32, "chest_diamond": 64}.get(chest_type, 16)
                safe_items = safe_items[:cap]
                # 校验 label / labelEmoji / locked / lockCode
                label = str(data.get("label", clist[idx].get("label", "")))[:8]
                label_emoji = str(data.get("labelEmoji", clist[idx].get("labelEmoji", "")))[:4]
                locked_raw = data.get("locked")
                locked = bool(locked_raw) if locked_raw is not None else bool(clist[idx].get("locked", False))
                lock_code = str(data.get("lockCode", clist[idx].get("lockCode", "")))[:4]
                # 写权威表
                entry = {
                    "bid": bid,
                    "type": chest_type,
                    "items": safe_items,
                    "label": label,
                    "labelEmoji": label_emoji,
                    "locked": locked,
                    "lockCode": lock_code,
                }
                clist[idx] = entry
                await broadcast(manager, requested, {
                    "t": "peer_chest_update", "bid": bid, "items": safe_items,
                    "label": label, "labelEmoji": label_emoji,
                    "locked": locked, "lockCode": lock_code,
                }, exclude=pid)
            elif kind == "chest_remove":
                bid = str(data.get("bid", "")).strip()[:64]
                if not bid:
                    continue
                clist = manager.chests.get(requested, [])
                idx = None
                for i, c in enumerate(clist):
                    if isinstance(c, dict) and c.get("bid") == bid:
                        idx = i
                        break
                if idx is None:
                    continue
                clist.pop(idx)
                await broadcast(manager, requested, {
                    "t": "peer_chest_remove", "bid": bid,
                }, exclude=pid)
            elif kind == "door_toggle":
                bid = str(data.get("bid", "")).strip()[:64]
                if not bid:
                    continue
                open_state = bool(data.get("open", False))
                # 不限速 — 门开关是低频事件 (玩家走近按 E, 不是每帧事件)
                await broadcast(manager, requested, {
                    "t": "peer_door_toggle", "bid": bid, "open": open_state,
                }, exclude=pid)
            # ===== v10 建筑放置/拆除同步 =====
            # 设计: server 是权威 (P29 表格). 客户端 buildPlace 成功后 netSend(build_place),
            # server 限速 + 写权威表 + broadcast peer_build_place (exclude=pid, 发起者本地已加).
            # build_remove 同理. welcome 时下发 buildings[] 给新 joiner.
            elif kind == "build_place":
                bid = str(data.get("bid", "")).strip()[:32]
                bid_id = str(data.get("id", "wood_floor"))[:20]
                tx = int(safe_number(data.get("tx"), -10, 200, -1))
                ty = int(safe_number(data.get("ty"), -10, 200, -1))
                if not bid or not bid_id or tx < 0 or ty < 0:
                    continue
                # 限速: 同一 client 0.15s 内只接一次
                now = time.monotonic()
                if now - client.last_building_at < 0.15:
                    continue
                client.last_building_at = now
                # 写权威表 (重复 tile 拒绝; 房间上限 200)
                blist = manager.buildings.setdefault(requested, [])
                if len(blist) >= 200:
                    continue
                if any(b.get("tx") == tx and b.get("ty") == ty for b in blist):
                    continue
                entry = {
                    "bid": bid,
                    "id": bid_id,
                    "tx": tx,
                    "ty": ty,
                    "owner": pid,
                    "at": int(time.time() * 1000),
                }
                blist.append(entry)
                # v13: 如果是箱子建筑, 同步在 chests[] 创建空条目, 让后续 chest_update 能找到 bid.
                # (client 端的 buildPlace() 已经先 push 本地 chests[], 然后立刻发 chest_update; server
                # 必须先有 chest 条目才能验证 bid 存在并广播更新.)
                if bid_id in ("chest_wood", "chest_iron", "chest_diamond"):
                    clist = manager.chests.setdefault(requested, [])
                    if not any(isinstance(c, dict) and c.get("bid") == bid for c in clist):
                        cap = {"chest_wood": 16, "chest_iron": 32, "chest_diamond": 64}.get(bid_id, 16)
                        clist.append({
                            "bid": bid,
                            "type": bid_id,
                            "items": [None] * cap,
                            "label": "",
                            "labelEmoji": "",
                            "locked": False,
                            "lockCode": "",
                        })
                await broadcast(manager, requested, {
                    "t": "peer_build_place",
                    "bid": bid, "id": bid_id, "tx": tx, "ty": ty, "owner": pid,
                }, exclude=pid)
            elif kind == "build_remove":
                bid = str(data.get("bid", "")).strip()[:32]
                # 仅允许拆自己所有的建筑 (避免恶意拆别人房子)
                # 不限制 owner 时, 玩家可以拆队友房子 (按 v5 文档建议)
                blist = manager.buildings.get(requested, [])
                # 找 bid 对应的 index
                idx = None
                for i, b in enumerate(blist):
                    if b.get("bid") == bid:
                        idx = i
                        break
                if idx is None:
                    continue
                removed = blist.pop(idx)
                # v13: 如果拆的是箱子, 同步在 chests[] 删掉 (避免 chests 列表里留下孤儿条目)
                removed_id = str(removed.get("id", "")) if isinstance(removed, dict) else ""
                if removed_id in ("chest_wood", "chest_iron", "chest_diamond"):
                    clist = manager.chests.get(requested, [])
                    for i, c in enumerate(list(clist)):
                        if isinstance(c, dict) and c.get("bid") == bid:
                            clist.pop(i)
                            break
                await broadcast(manager, requested, {
                    "t": "peer_build_remove", "bid": bid,
                }, exclude=pid)
            # ===== v9 天气/时间同步 =====
            # 设计: host 是权威. 客户端每帧 state 消息多带 dt (本帧秒数 0..0.033),
            # server 累加进房间 day_time. 天气变化是事件, host 端 enterWeather() 触发时
            # 发 weather_change {type, elapsed}, server 写房间 weather_type 并广播 peer_weather_change.
            elif kind == "weather_change":
                room_now = manager.get(requested) or {}
                current_host = next(iter(room_now), pid)
                if pid != current_host:
                    continue
                wt = str(data.get("type", "clear"))[:20]
                if wt not in ("clear", "rain", "thunderstorm", "sandstorm"):
                    continue
                we = safe_number(data.get("elapsed"), 0, 120, 0.0)
                manager.weather_type[requested] = wt
                await broadcast(manager, requested, {"t": "peer_weather_change", "type": wt, "elapsed": we}, exclude=pid)
            elif kind == "resource_change":
                # 持续地面同步：服务端维护每格“基准 old + 当前 new”的状态链。
                # 只有客户端提交的 old 与服务端当前值相同才接受，避免延迟/重复消息把新地面覆盖回旧状态。
                tx = int(safe_number(data.get("tx"), -1, 79, -1))
                ty = int(safe_number(data.get("ty"), -1, 59, -1))
                old_t = int(safe_number(data.get("old"), 0, 9, -1))
                new_t = int(safe_number(data.get("new"), 0, 9, -1))
                if tx < 0 or ty < 0 or old_t in (2, 7) or new_t in (2, 7):
                    continue
                room_changes = manager.resource_changes.setdefault(requested, {})
                key = f"{tx},{ty}"
                previous = room_changes.get(key)
                if previous is not None and int(previous.get("new", -1)) != old_t:
                    continue
                base_old = int(previous.get("old", old_t)) if previous is not None else old_t
                entry = {"tx": tx, "ty": ty, "old": base_old, "new": new_t, "owner": pid}
                if base_old == new_t:
                    room_changes.pop(key, None)
                else:
                    room_changes[key] = entry
                await broadcast(manager, requested, {
                    "t": "peer_resource_change", "tx": tx, "ty": ty,
                    "old": old_t, "new": new_t, "owner": pid,
                }, exclude=pid)
            # ===== v11 昆虫同步 =====
            # 设计: server 是权威 (P29). host 在 game 启动 spawnInsects() 完成后,
            # 一次性 push_initial_insects 把权威列表传给 server. server 再下发给后续 joiner.
            # host 端每 200ms 发 insect_snapshot 走自己 AI (类比 enemy_snapshot 200ms).
            # catch_event 是离散事件 (抓捕一次性). 抓捕后 alive=false, 端不再绘制.
            # 注意: v11 不在这里加 last_insect_at 限速 (因为字段多但 client-driven, 详见 netTick).
            elif kind == "insect_push_initial":
                # host 一次性把整个权威昆虫列表推上来,server 写并广播
                ilist = data.get("insects")
                if not isinstance(ilist, list):
                    continue
                # 主机第一次初始化；如果列表已经存在，只允许当前房主用完整列表刷新外观定义。
                room_now = manager.get(requested) or {}
                current_host = next(iter(room_now), pid)
                if manager.insects.get(requested) and pid != current_host:
                    continue
                valid = []
                for raw in ilist[:60]:  # 房间总上限 60
                    if not isinstance(raw, dict):
                        continue
                    i = int(safe_number(raw.get("i"), -1, 9999, -1))
                    tp = str(raw.get("type", ""))[:20]
                    tx = int(safe_number(raw.get("tx"), -10, 200, -1))
                    ty = int(safe_number(raw.get("ty"), -10, 200, -1))
                    if i < 0 or not tp or tx < 0 or ty < 0:
                        continue
                    valid.append({
                        "i": i,
                        "type": tp,
                        "tx": tx,
                        "ty": ty,
                        "x": safe_number(raw.get("x"), -1000, 5000, tx * 32 + 16),
                        "y": safe_number(raw.get("y"), -1000, 5000, ty * 32 + 16),
                        "alive": bool(raw.get("alive", True)),
                        "phase": safe_number(raw.get("phase"), 0, 6.28318, 0.0),
                        "vx": safe_number(raw.get("vx"), -200, 200, 0.0),
                        "vy": safe_number(raw.get("vy"), -200, 200, 0.0),
                        "looks": safe_insect_looks(raw.get("looks")),
                    })
                manager.insects[requested] = valid
                # 后续 joiner 通过 welcome 收到,这里不广播 (push 的时候房间里还没其他人)
                # 但若已有其他人,广播一次让他们看到 host 的权威状态
                await broadcast(manager, requested, {"t": "peer_insect_initial", "insects": valid}, exclude=pid)
            elif kind == "insect_snapshot":
                # host 200ms 推一次完整昆虫快照. server 5Hz 限速, 写权威表 + broadcast
                room_now = manager.get(requested) or {}
                current_host = next(iter(room_now), pid)
                if pid != current_host:
                    continue
                now = time.monotonic()
                if now - client.last_insect_snapshot_at < 0.18:
                    continue
                client.last_insect_snapshot_at = now
                raw_list = data.get("insects")
                if not isinstance(raw_list, list):
                    continue
                safe_list = []
                insect_list = manager.insects.setdefault(requested, [])
                for raw in raw_list[:60]:
                    if not isinstance(raw, dict):
                        continue
                    i = int(safe_number(raw.get("i"), -1, 9999, -1))
                    if i < 0:
                        continue
                    # pad
                    while len(insect_list) <= i:
                        insect_list.append(None)
                    nx = safe_number(raw.get("x"), -1000, 5000, 0)
                    ny = safe_number(raw.get("y"), -1000, 5000, 0)
                    na = bool(raw.get("alive", True))
                    # 只更新动态字段，保留 push_initial 写入的 type/tx/ty/phase/vx/vy；
                    # 否则晚加入者的 welcome 会丢昆虫种类，无法还原相同外观。
                    old = insect_list[i] if isinstance(insect_list[i], dict) else {"i": i}
                    tp = str(raw.get("type", old.get("type", "")))[:20]
                    ed = {**old, "i": i, "x": nx, "y": ny, "alive": na}
                    if tp:
                        ed["type"] = tp
                    insect_list[i] = ed
                    safe_list.append(ed)
                if safe_list:
                    await broadcast(manager, requested, {
                        "t": "peer_insect_snapshot", "insects": safe_list
                    }, exclude=pid)
            elif kind == "catch_insect":
                # 任何玩家抓到 → server 标 alive=false + broadcast (排除发起者, 发起者本地已标).
                i = int(safe_number(data.get("i"), -1, 9999, -1))
                if i < 0:
                    continue
                insect_list = manager.insects.get(requested, [])
                if i < len(insect_list) and insect_list[i]:
                    insect_list[i]["alive"] = False
                await broadcast(manager, requested, {
                    "t": "peer_catch_insect", "i": i, "owner": pid
                }, exclude=pid)
            # ===== v12 农场同步 =====
            # 设计: server 是权威 (P29 表格). 客户端 doFarmAction() 任何分支(till/plant/water/harvest)
            # 本地修改 farmTiles[] 后, 调 netApplyFarmState(tx,ty,...) 一次性发 'farm_state'.
            # server 维护房间 farm_tiles, 按 op 应用修改 (add/update/remove), 然后广播 peer_farm_state
            # (排除发起者, 发起者本地已应用). 晚加入者通过 welcome 收到 m.farm_tiles 一次性灌入.
            elif kind == "farm_state":
                tx = int(safe_number(data.get("tx"), -1, 79, -1))
                ty = int(safe_number(data.get("ty"), -1, 59, -1))
                if tx < 0 or ty < 0:
                    continue
                op = str(data.get("op", ""))[:16]
                farm_list = manager.farm_tiles.setdefault(requested, [])
                if op == "remove":
                    # 收获时移除田块
                    idx = None
                    for i, f in enumerate(farm_list):
                        if isinstance(f, dict) and int(f.get("tx", -1)) == tx and int(f.get("ty", -1)) == ty:
                            idx = i
                            break
                    if idx is None:
                        continue
                    farm_list.pop(idx)
                    await broadcast(manager, requested, {
                        "t": "peer_farm_state", "op": "remove", "tx": tx, "ty": ty, "owner": pid,
                    }, exclude=pid)
                    continue
                # add / update: 用客户端的整块状态作权威
                state = str(data.get("state", "tilled"))[:16]
                if state not in ("tilled", "planted", "growing", "mature"):
                    state = "tilled"
                crop_raw = data.get("crop", None)
                crop = None
                if isinstance(crop_raw, str) and crop_raw:
                    crop = crop_raw[:20]
                watered = bool(data.get("watered", False))
                planted_at = safe_number(data.get("plantedAt"), 0, 1e12, 0.0)
                wet_at = safe_number(data.get("wetAt"), 0, 1e12, 0.0)
                # upsert: 按 (tx,ty) 找旧块
                entry = {
                    "tx": tx, "ty": ty, "state": state, "crop": crop,
                    "watered": watered, "plantedAt": planted_at, "wetAt": wet_at,
                    "owner": pid,
                }
                replaced = False
                for i, f in enumerate(farm_list):
                    if isinstance(f, dict) and int(f.get("tx", -1)) == tx and int(f.get("ty", -1)) == ty:
                        farm_list[i] = entry
                        replaced = True
                        break
                if not replaced:
                    # 房间上限 200 (与建筑一致)
                    if len(farm_list) < 200:
                        farm_list.append(entry)
                    else:
                        continue
                out_op = "add" if not replaced else "update"
                await broadcast(manager, requested, {
                    "t": "peer_farm_state",
                    "op": out_op,
                    "tx": tx, "ty": ty,
                    "state": state, "crop": crop, "watered": watered,
                    "plantedAt": planted_at, "wetAt": wet_at, "owner": pid,
                }, exclude=pid)
            # ===== v6 怪物同步 (200ms 快照 + 事件) =====
            # 设计: server 只做无状态转发 + 简单权威 (damage 扣血, kill 设 dead).
            # i = client 端 enemies 数组 index; 两端默认 spawn 一致, 动态 spawn 用 enemies.length-1.
            # 这样 i 在两端语义一致, server 不用维护.
            elif kind == "enemy_spawn":
                # 客户端发: {t, i, type, x, y, hp, maxHp, damage, speed, xp, r, isBoss, tx, ty}
                # server: 限速 + 广播. i 来自客户端.
                now = time.monotonic()
                if now - client.last_enemy_spawn_at < 0.1:
                    continue
                client.last_enemy_spawn_at = now
                ei = int(safe_number(data.get("i"), -1, 9999, -1))
                if ei < 0:
                    continue
                # 构造广播 payload (用 client 的数据 + clamp)
                ed = {
                    "i": ei,
                    "type": str(data.get("type", "slime"))[:20],
                    "x": safe_number(data.get("x"), -1000, 5000, 0),
                    "y": safe_number(data.get("y"), -1000, 5000, 0),
                    "hp": safe_number(data.get("hp"), 0, 99999, 10),
                    "maxHp": safe_number(data.get("maxHp"), 1, 99999, 10),
                    "damage": safe_number(data.get("damage"), 0, 9999, 1),
                    "speed": safe_number(data.get("speed"), 0, 9999, 60),
                    "xp": safe_number(data.get("xp"), 0, 99999, 1),
                    "r": safe_number(data.get("r"), 1, 200, 16),
                    "isBoss": bool(data.get("isBoss")),
                    "tx": int(safe_number(data.get("tx"), -100, 200, 0)),
                    "ty": int(safe_number(data.get("ty"), -100, 200, 0)),
                    "dead": False,
                }
                # 写入 server 端的 enemy_list (用于 enemy_state 后续 update; 默认 19 个怪 server 没有)
                enemy_list = manager.enemies.setdefault(requested, [])
                while len(enemy_list) <= ei:
                    enemy_list.append(None)
                enemy_list[ei] = ed
                await broadcast(manager, requested, {"t": "peer_enemy_spawn", **ed})
            elif kind == "enemy_snapshot":
                # v7：主机一次发送整批怪物快照，避免逐怪消息被限速器丢掉。
                # 只有房间当前 host 可以成为怪物位置权威；客人不能反向覆盖位置。
                room_now = manager.get(requested) or {}
                current_host = next(iter(room_now), pid)
                if pid != current_host:
                    continue
                now = time.monotonic()
                if now - client.last_enemy_snapshot_at < 0.18:
                    continue
                client.last_enemy_snapshot_at = now
                raw_list = data.get("enemies")
                if not isinstance(raw_list, list):
                    continue
                snap_seq = int(safe_number(data.get("seq"), 0, 2**31 - 1, 0))
                safe_list = []
                enemy_list = manager.enemies.setdefault(requested, [])
                for raw in raw_list[:64]:
                    if not isinstance(raw, dict):
                        continue
                    ei = int(safe_number(raw.get("i"), -1, 9999, -1))
                    if ei < 0:
                        continue
                    while len(enemy_list) <= ei:
                        enemy_list.append(None)
                    ed = enemy_list[ei] or {"i": ei}
                    nx = safe_number(raw.get("x"), -1000, 5000, ed.get("x", 0))
                    ny = safe_number(raw.get("y"), -1000, 5000, ed.get("y", 0))
                    nh = safe_number(raw.get("hp"), 0, 99999, ed.get("hp", 0))
                    nd = bool(raw.get("dead", False))
                    ed.update({"i": ei, "x": nx, "y": ny, "hp": nh, "dead": nd})
                    enemy_list[ei] = ed
                    safe_list.append({"i": ei, "x": nx, "y": ny, "hp": nh, "dead": nd})
                if safe_list:
                    await broadcast(manager, requested, {
                        "t": "peer_enemy_snapshot", "seq": snap_seq, "enemies": safe_list
                    }, exclude=pid)
            elif kind == "enemy_state":
                # 客户端发: {t, i, x, y, hp, dead}
                # 5Hz 限速, server update + 广播.
                now = time.monotonic()
                if now - client.last_enemy_state_at < 0.18:
                    continue
                client.last_enemy_state_at = now
                ei = int(safe_number(data.get("i"), -1, 9999, -1))
                if ei < 0:
                    continue
                # server 端存 (pad if needed)
                enemy_list = manager.enemies.setdefault(requested, [])
                while len(enemy_list) <= ei:
                    enemy_list.append(None)
                ed = enemy_list[ei]
                if ed is None:
                    # 默认怪 server 没存, 只广播不存
                    ed = {"i": ei}
                nx = safe_number(data.get("x"), -1000, 5000, ed.get("x", 0))
                ny = safe_number(data.get("y"), -1000, 5000, ed.get("y", 0))
                nh = safe_number(data.get("hp"), 0, 99999, ed.get("hp", 0))
                nd = bool(data.get("dead", False))
                ed["x"] = nx; ed["y"] = ny; ed["hp"] = nh; ed["dead"] = nd
                enemy_list[ei] = ed
                await broadcast(manager, requested, {
                    "t": "peer_enemy_state", "i": ei, "x": nx, "y": ny, "hp": nh, "dead": nd
                })
            elif kind == "enemy_damage":
                # 客户端发: {t, i, dmg}. server 不扣血 (发起者已扣血), 只广播给其他客户端.
                # 避免两端都扣导致双扣.
                ei = int(safe_number(data.get("i"), -1, 9999, -1))
                if ei < 0:
                    continue
                dmg = safe_number(data.get("dmg"), 0, 99999, 0)
                if dmg <= 0:
                    continue
                # 广播 dmg, 让其他客户端扣血 (排除发起者 — 发起者已扣)
                await broadcast(manager, requested, {"t": "peer_enemy_damage", "i": ei, "dmg": dmg}, exclude=pid)
            elif kind == "enemy_kill":
                # 客户端发: {t, i}. server 设 dead=true + 广播.
                ei = int(safe_number(data.get("i"), -1, 9999, -1))
                if ei < 0:
                    continue
                enemy_list = manager.enemies.get(requested)
                if enemy_list and ei < len(enemy_list) and enemy_list[ei]:
                    enemy_list[ei]["dead"] = True
                    enemy_list[ei]["hp"] = 0
                await broadcast(manager, requested, {"t": "peer_enemy_kill", "i": ei})
    except (asyncio.TimeoutError, ConnectionError):
        pass
    finally:
        if client:
            manager.remove(client)
            await broadcast(manager, client.room, {"t": "peer_left", "id": client.player_id})
    return ws


async def health(request):
    manager = request.app["rooms"]
    return web.json_response({"ok": True, "protocol": PROTOCOL_VERSION, "rooms": len(manager.rooms)})


async def index(request):
    return web.FileResponse(request.app["root"] / "RPG游戏.html")


async def cleanup_loop(app):
    try:
        while True:
            await asyncio.sleep(5)
            now = time.monotonic()
            stale = [c for room in app["rooms"].rooms.values() for c in room.values() if now - c.last_seen > 35]
            for client in stale:
                await client.ws.close(code=4001, message=b"timeout")
    except asyncio.CancelledError:
        pass


async def start_background(app):
    app["cleanup_task"] = asyncio.create_task(cleanup_loop(app))


async def stop_background(app):
    app["cleanup_task"].cancel()
    await asyncio.gather(app["cleanup_task"], return_exceptions=True)


def local_ip():
    """返回主用局域网 IPv4 (默认路由出口). 失败回退 127.0.0.1."""
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as sock:
            sock.connect(("8.8.8.8", 80))
            return sock.getsockname()[0]
    except OSError:
        return "127.0.0.1"


def list_lan_ips() -> list:
    """枚举本机所有 IPv4 (排除回环/虚拟/链路本地/APIPA), 按接口优先级排序."""
    seen = []
    try:
        # 主机名 -> 所有网卡 IPv4 (含回环和虚拟)
        infos = socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET)
        for info in infos:
            ip = info[4][0]
            if ip in seen:
                continue
            seen.append(ip)
    except OSError:
        pass
    # 兜底: 用 UDP 套接字拿到主用路由 IP
    primary = local_ip()
    if primary not in seen:
        seen.append(primary)
    filtered = []
    for ip in seen:
        # 跳过 127.x (回环), 169.254.x (APIPA), 0.0.0.0
        if ip.startswith("127.") or ip.startswith("169.254.") or ip == "0.0.0.0":
            continue
        filtered.append(ip)
    # 主用 IP 排在最前
    filtered.sort(key=lambda x: 0 if x == primary else 1)
    return filtered


def make_app(root: Path):
    app = web.Application()
    app["root"] = root
    app["rooms"] = RoomManager()
    app.router.add_get("/", index)
    app.router.add_get("/RPG游戏.html", index)
    app.router.add_get("/ws", ws_handler)
    app.router.add_get("/health", health)
    # Render 默认探活路径 /healthz, 别名同 /health
    app.router.add_get("/healthz", health)
    app.on_startup.append(start_background)
    app.on_cleanup.append(stop_background)
    return app


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--host", default="0.0.0.0")
    parser.add_argument(
        "--port",
        type=int,
        default=int(os.environ.get("PORT", "8765")),
        help="监听端口. 默认读 PORT 环境变量 (Render 会注入).",
    )
    parser.add_argument(
        "--lan-ips-file",
        default=None,
        help="可选: 把局域网 IP 列表写入这个文件 (一行一个, UTF-8), 供启动脚本读取. 默认写入 server.py 同目录的 .lan_ips.",
    )
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    # 检测云端模式: 有 RENDER / DYNO / PORT 环境变量 -> 云
    is_cloud = bool(os.environ.get("RENDER") or os.environ.get("DYNO"))
    lan_ips = list_lan_ips()
    # 默认把局域网 IP 列表写到 server.py 同目录的 .lan_ips (启动脚本会读取)
    lan_ips_path = Path(args.lan_ips_file) if args.lan_ips_file else (root / ".lan_ips")
    try:
        lan_ips_path.write_text("\n".join(lan_ips) + "\n", encoding="utf-8")
    except OSError as exc:
        print(f"[WARN] 写入 {lan_ips_path} 失败: {exc}")
    print("=" * 56)
    if is_cloud:
        print("RPG多人联机云服务器已启动 (Render)")
        print(f"健康检查: http://0.0.0.0:{args.port}/healthz")
        print(f"WebSocket: ws://0.0.0.0:{args.port}/ws")
        print("客户端请使用 Render 分配的 https://<app>.onrender.com 域名连接")
    else:
        print("RPG多人联机服务器已启动")
        print(f"本机打开: http://127.0.0.1:{args.port}/")
        if lan_ips:
            if len(lan_ips) == 1:
                print(f"同一Wi-Fi设备打开: http://{lan_ips[0]}:{args.port}/")
            else:
                print("同一Wi-Fi设备打开 (任选其一):")
                for ip in lan_ips:
                    print(f"  http://{ip}:{args.port}/")
        else:
            print("[WARN] 未发现可用局域网 IP, 朋友可能连不上.")
    print("按 Ctrl+C 关闭服务器")
    print("=" * 56)
    # 本地模式才自动打开浏览器 (云模式没有浏览器)
    if not is_cloud:
        threading.Timer(1.2, lambda: webbrowser.open(f"http://127.0.0.1:{args.port}/")).start()
    web.run_app(make_app(root), host=args.host, port=args.port, print=None)


if __name__ == "__main__":
    main()
