#!/usr/bin/env python3
"""
Deterministic verifier for the 7 level-data and enemy-ID JumpEngine dispatch sites
in Super Mario Bros. (`super-mario.nes`) and the static CFG (`CfgData.lean` /
`StackShapeData.lean`).

The 7 sites covered:
  1. $9664 (len 47): DecodeAreaData
  2. $9743 (len  3): ProcessAreaData / AreaStyle
  3. $C27F (len 55): InitEnemyFrenzy / Enemy_ID dispatch
  4. $C7A8 (len  6): HandleGroupEnemies sub-dispatch ($C7A0)
  5. $C88F (len 34): RunEnemyObjectsCore ($C88F)
  6. $C907 (len 21): RunNormalEnemies ($C8E0 / $C905)
  7. $C987 (len  7): RunLargeEnemies ($C965 / $C982)
"""

import os
import re
import sys
from collections import defaultdict, deque

REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
ROM_PATH = os.path.join(REPO, "super-mario.nes")
CFG_PATH = os.path.join(REPO, "NesMario", "Static", "CfgData.lean")
SHAPE_PATH = os.path.join(REPO, "NesMario", "Static", "StackShapeData.lean")

SEVEN_SITES = [
    (0x9664, 47, "DecodeAreaData"),
    (0x9743, 3, "AreaStyle"),
    (0xC27F, 55, "EnemyInitDispatch"),
    (0xC7A8, 6, "GroupEnemiesDispatch"),
    (0xC88F, 34, "RunEnemyObjectsCore"),
    (0xC907, 21, "RunNormalEnemies"),
    (0xC987, 7, "RunLargeEnemies"),
]


def load_prg():
    data = open(ROM_PATH, "rb").read()
    assert len(data) >= 16 + 32768, f"Unexpected ROM size: {len(data)}"
    return data[16 : 16 + 32768]


def rb(prg, addr):
    assert 0x8000 <= addr <= 0xFFFF, f"Address out of PRG range: {hex(addr)}"
    return prg[addr - 0x8000]


def rw(prg, addr):
    return rb(prg, addr) | (rb(prg, addr + 1) << 8)


def ptr_idx(ptr, h_offs):
    return h_offs[(ptr & 0x60) >> 5] + (ptr & 0x1F)


def parse_shape_and_dispatch():
    txt = open(SHAPE_PATH, encoding="utf-8").read()
    sm = txt.split("def shapeTable")[1].split("def flagTable")[0]
    shapes = {}
    for a, k, d in re.findall(r"\((0x[0-9A-Fa-f]+|\d+),\s*(0x[0-9A-Fa-f]+|\d+),\s*(0x[0-9A-Fa-f]+|\d+)\)", sm):
        shapes[int(a, 0)] = (int(k, 0), int(d, 0))
    dm = txt.split("def dispatchSites")[1]
    disps = {}
    for a, ln in re.findall(r"\((0x[0-9A-Fa-f]+|\d+),\s*(\d+)\)", dm):
        disps[int(a, 0)] = int(ln, 0)
    return shapes, disps


def parse_cfg_edges():
    txt = open(CFG_PATH, encoding="utf-8").read()
    blk = txt.split("def cfgEdges")[1].split("def cfgExits")[0]
    fwd = defaultdict(list)
    rev = defaultdict(list)
    for a, b in re.findall(r"\((0x[0-9A-Fa-f]+|\d+),\s*(0x[0-9A-Fa-f]+|\d+)\)", blk):
        u, v = int(a, 0), int(b, 0)
        fwd[u].append(v)
        rev[v].append(u)
    return fwd, rev


def bfs(starts, fwd):
    vis = set(starts)
    q = deque(starts)
    while q:
        u = q.popleft()
        for v in fwd.get(u, ()):
            if v not in vis:
                vis.add(v)
                q.append(v)
    return vis


def main():
    prg = load_prg()
    shapes, disps = parse_shape_and_dispatch()
    fwd, rev = parse_cfg_edges()

    # 1. Verify exact 7 dispatchSites lengths
    for pc, expected_len, name in SEVEN_SITES:
        got = disps.get(pc)
        assert got == expected_len, f"{name} {hex(pc)}: expected {expected_len}, got {got}"
    print("[OK] All 7 dispatchSites match expected table lengths.")

    # 2. Verify all 39 reachable AreaPointers map into 0..33
    area_addr_offsets = [rb(prg, 0x9CBC + i) for i in range(36)]
    area_h = [rb(prg, 0x9D28 + i) for i in range(4)]
    area_lo = [rb(prg, 0x9D2C + i) for i in range(34)]
    area_hi = [rb(prg, 0x9D4E + i) for i in range(34)]
    enemy_h = [rb(prg, 0x9CE0 + i) for i in range(4)]
    enemy_lo = [rb(prg, 0x9CE4 + i) for i in range(34)]
    enemy_hi = [rb(prg, 0x9D06 + i) for i in range(34)]

    reach_ptrs = set(area_addr_offsets)
    row0e_ptrs = set()
    changed = True
    while changed:
        changed = False
        for p in sorted(reach_ptrs):
            ai = ptr_idx(p, area_h)
            ei = ptr_idx(p, enemy_h)
            assert ai < 34 and ei < 34, f"AreaPointer {hex(p)} out of bounds: ai={ai}, ei={ei}"
            e_addr = enemy_lo[ei] | (enemy_hi[ei] << 8)
            off = e_addr
            while rb(prg, off) != 0xFF:
                row = rb(prg, off) & 0x0F
                if row == 0x0E:
                    np = rb(prg, off + 1)
                    row0e_ptrs.add(np)
                    if np not in reach_ptrs:
                        reach_ptrs.add(np)
                        changed = True
                    off += 3
                else:
                    off += 2

    assert len(reach_ptrs) == 39, f"Expected 39 reachable pointers, got {len(reach_ptrs)}"
    assert len(row0e_ptrs) == 23, f"Expected 23 row-0E pointers, got {len(row0e_ptrs)}"
    print(f"[OK] All {len(reach_ptrs)} AreaPointers (36 world/area + {len(row0e_ptrs)} row-$0E) map to 0..33.")

    # 3. Verify all 34 area tables row-$0D d6=1 bytes <= 11
    row0d_d6_vals = set()
    for i in range(34):
        addr = (area_lo[i] | (area_hi[i] << 8)) + 2
        while rb(prg, addr) != 0xFD:
            row = rb(prg, addr) & 0x0F
            b2 = rb(prg, addr + 1)
            if row == 0x0D and (b2 & 0x40) != 0:
                v = b2 & 0x3F
                assert v <= 11, f"Area table {i} at {hex(addr)}: d6=1 val {v} > 11"
                row0d_d6_vals.add(v)
            addr += 2
    assert max(row0d_d6_vals) == 11
    print(f"[OK] All 34 area tables row-$0D d6=1 values in {sorted(row0d_d6_vals)} (max index 34+11=45 < 47).")

    # 4. Verify all 34 enemy tables IDs <= $35 or in [$37..$3E]
    enemy_ids = set()
    for i in range(34):
        addr = enemy_lo[i] | (enemy_hi[i] << 8)
        while rb(prg, addr) != 0xFF:
            row = rb(prg, addr) & 0x0F
            if row == 0x0E:
                addr += 3
            elif row == 0x0F:
                addr += 2
            else:
                eid = rb(prg, addr + 1) & 0x3F
                assert eid <= 0x35 or (0x37 <= eid <= 0x3E), (
                    f"Enemy table {i} at {hex(addr)}: unsafe Enemy_ID {hex(eid)}"
                )
                assert eid != 0x3F
                enemy_ids.add(eid)
                addr += 2
    print(f"[OK] All 34 enemy tables yield {len(enemy_ids)} distinct IDs (max {hex(max(enemy_ids))}), all <= $35 or [$37..$3E].")

    # 5. ROM auxiliary enemy-ID tables
    swim_cc = [rb(prg, 0xC69A + i) for i in range(2)]
    bowser_ids = [rb(prg, 0xD736 + i) for i in range(8)]
    frenzy_ids = [rb(prg, 0x9728 + i) for i in range(3)]
    assert all(x <= 0x35 for x in swim_cc + bowser_ids + frenzy_ids)
    assert swim_cc == [0x0A, 0x0B]
    assert bowser_ids == [0x06, 0x00, 0x02, 0x12, 0x11, 0x07, 0x05, 0x2D]
    assert frenzy_ids == [0x14, 0x17, 0x18]
    print("[OK] ROM enemy ID tables SwimCC_IDData, BowserIdentities, FrenzyIDData all <= $35.")

    # 6. HandleGroupEnemies ($C71B..$C75E) only writes {0x00, 0x02, 0x06} <= 0x35 into Enemy_ID ($16,X)
    assert [rb(prg, a) for a in range(0xC71B, 0xC732)] == [
        0xA0, 0x00, 0x38, 0xE9, 0x37, 0x48, 0xC9, 0x04, 0xB0, 0x0B, 0x48, 0xA0, 0x06,
        0xAD, 0x6A, 0x07, 0xF0, 0x02, 0xA0, 0x02, 0x68, 0x84, 0x01
    ]
    assert [rb(prg, a) for a in range(0xC75B, 0xC75F)] == [0xA5, 0x01, 0x95, 0x16]
    # AreaStyle ($0733) guard at $9C9A..$9CA5: cmp #$03; bcc ...; sta $0733
    assert rb(prg, 0x9C9A) == 0xC9 and rb(prg, 0x9C9B) == 0x03 and rb(prg, 0x9CA3) == 0x8D and rw(prg, 0x9CA4) == 0x0733
    print("[OK] HandleGroupEnemies spawned IDs in {0x00, 0x02, 0x06} <= $35; AreaStyle $9CA3 guarded by cmp #$03.")

    # 7. Entry closures and X=$08 restoration for $C7A0, $C8E0/$C905, $C965/$C982
    assert rev[0xC7A0] == [], f"Unexpected CFG preds to $C7A0: {rev[0xC7A0]}"
    assert rev[0xC8E0] == [], f"Unexpected CFG preds to $C8E0: {rev[0xC8E0]}"
    assert rev[0xC965] == [], f"Unexpected CFG preds to $C965: {rev[0xC965]}"
    assert rev[0xC905] == [0xC8FF], f"Unexpected CFG preds to $C905: {rev[0xC905]}"
    assert rev[0xC982] == [0xC976], f"Unexpected CFG preds to $C982: {rev[0xC982]}"

    c27f_targets = [rw(prg, 0xC27F + 3 + 2 * i) for i in range(55)]
    c88f_targets = [rw(prg, 0xC88F + 3 + 2 * i) for i in range(34)]
    assert [i for i, t in enumerate(c27f_targets) if t == 0xC7A0] == [18, 20, 21, 22, 23]
    assert [i for i, t in enumerate(c88f_targets) if t == 0xC8E0] == [0]
    assert [i for i, t in enumerate(c88f_targets) if t == 0xC965] == [16, 17, 18, 19, 20, 21, 22]

    writers = {
        0x9866, 0x9920, 0x99CB, 0x9AEC, 0xB920, 0xBA15, 0xBC4B, 0xC134, 0xC208,
        0xC224, 0xC3D9, 0xC6C3, 0xC75D, 0xC99C, 0xD1AD, 0xD773, 0xD9B9, 0xE02D,
    }
    r_c8e0 = bfs([0xF1AF, 0xF152, 0xE87D, 0xE243, 0xDFC1, 0xDA33, 0xD853], fwd)
    r_c965 = bfs([0xF1AF, 0xF152, 0xE273, 0xDB45], fwd)
    assert sorted(r_c8e0 & writers) == [0xC99C, 0xD9B9, 0xE02D]
    assert sorted(r_c965 & writers) == []
    assert [u for u in r_c8e0 | r_c965 if u in disps] == []
    assert rb(prg, 0xC998) == 0xA9 and rb(prg, 0xC999) == 0x00 and rb(prg, 0xC99C) == 0x95 and rb(prg, 0xC99D) == 0x16
    assert [rb(prg, a) for a in range(0xD9B7, 0xD9BB)] == [0x29, 0x01, 0x95, 0x16]
    assert [rb(prg, a) for a in range(0xE02B, 0xE02F)] == [0x29, 0x01, 0x95, 0x16]

    # Intra-procedural dataflow verification: every callee called between $C8E0..$C8FC and $C965..$C974
    # leaves X == mem[$08] on every reachable RTS exit (assuming callees restore X on their exits).
    x_mods = {0xAA, 0xA2, 0xA6, 0xB6, 0xAE, 0xBE, 0xE8, 0xCA, 0xBA}

    # Check $F1F6 preserves entry X (saves via $F1F6 STX $04, restores at $F221 LDX $04 before RTS $F22A)
    assert [rb(prg, 0xF1F6), rb(prg, 0xF1F7)] == [0x86, 0x04]
    assert [rb(prg, 0xF221), rb(prg, 0xF222)] == [0xA6, 0x04]
    assert rb(prg, 0xF22A) == 0x60

    def sub_restores_x(entry, known_ok):
        # Dataflow over (pc, x_state) where x_state in {"orig", "08", "plus1", "bad"}
        init = (entry, "08")
        vis = {init}
        q = deque([init])
        bad_rts = []
        while q:
            u, xs = q.popleft()
            op = rb(prg, u)
            if op == 0x60:  # RTS
                if xs != "08" and xs != "orig":
                    bad_rts.append(u)
                continue
            if op == 0x20:  # JSR target
                tgt = rw(prg, u + 1)
                if tgt == 0xF1F6:  # preserves entry X (and handles STX $04 -> LDX $04)
                    xs_after = xs
                elif tgt in known_ok:
                    xs_after = "08"
                else:
                    xs_after = "bad"
                nxt = u + 3
                if nxt in fwd.get(u, ()) and (nxt, xs_after) not in vis:
                    vis.add((nxt, xs_after))
                    q.append((nxt, xs_after))
                continue
            if op == 0xA6 and rb(prg, u + 1) == 0x08:  # LDX $08
                xs_after = "08"
            elif op == 0xE8 and xs in ("orig", "08"):  # INX
                xs_after = "plus1"
            elif op == 0xCA and xs == "plus1":  # DEX cancelling INX
                xs_after = "08"
            elif op in x_mods:
                xs_after = "bad"
            else:
                xs_after = xs
            for v in fwd.get(u, ()):
                if (v, xs_after) not in vis:
                    vis.add((v, xs_after))
                    q.append((v, xs_after))
        return bad_rts

    candidates = [0xF1AF, 0xF152, 0xE87D, 0xE243, 0xDFC1, 0xDA33, 0xD853, 0xE273, 0xDB45]
    all_subs = set(candidates) | {rw(prg, u + 1) for u in r_c8e0 | r_c965 if rb(prg, u) == 0x20}
    ok_subs = set()
    changed = True
    while changed:
        changed = False
        for s in all_subs:
            if s not in ok_subs and sub_restores_x(s, ok_subs) == []:
                ok_subs.add(s)
                changed = True
    not_ok = {s: sub_restores_x(s, ok_subs) for s in candidates if s not in ok_subs}
    assert not not_ok, f"Callees did not restore X=$08: {not_ok}"
    print(f"[OK] All {len(candidates)} immediate callees of $C8E0/$C965 restore X=$08 on every RTS path.")
    print("[OK] Entry closures verified for $C7A0 ($C7A8), $C8E0/$C905 ($C907), $C965/$C982 ($C987).")


if __name__ == "__main__":
    main()
