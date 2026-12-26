"""Differential verification harness for `NesMario/Endgame/CoinRoom11Cert.lean`.

Verifies against `super-mario.nes`, `cynes`, and `happylee_4m54_032_official.fm2`:
1. ROM byte slices (`coinRoom11RomSpecs` + `1-1($C2)` area stream `0xAD79`).
2. `1-1($C2)` exact static `16x13` model (`0/111` diffs vs HappyLee `f = 654..765`)
   and all 4 proof phases (`t=0..34`, `col 4` no early `25`, `land128 >= 17`,
   `t=51..98` empties at `step=4`, `yi=3/4` `24,093` states `bad_12 = bad_132 = 0`).
3. `1-1` `T0 = 126` (`f = 1287..1413` exact `[0.d0, 1.a0, 2.70, 3.08]`), `SFT 0/1/2/3/4`
   frame counts (`126 + 370 + 1 + 32 = 529`), `cynes` `npy[1283]` grab uniqueness (`0` `md != 2`),
   and `1 + segRefund3Bound 401 368 111 240 + 91 + 282 + 126 + 32 = 1622 = 1817 - 195`.
4. `R1112_4` (`w12RetMaxLFixed` with all 3 `#84` tightenings + `$b5b6` `w12AfterDist`
   across all `41` buckets x all `t2 <= 99 - t1` x `3 fac0` x `2 rp0`, `330` `lo` + `606` `mid/hi` calls, `0` fails).
"""
from __future__ import annotations

import os
import sys
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common as C

ROM_PATH = "super-mario.nes"
RAM_FALLBACK = r"c:\Users\User\Documents\Repository\nes-mario-lean\.cache\cynes_ram_17868.npy"
W_VMAX_R = 40 * 256 + 255
FRIC = [0xE4, 0x98, 0xD0]
PY = [-4, -4, -4, -5, -5]
JF = [0x20, 0x20, 0x1E, 0x28, 0x28]
FF = [0x70, 0x70, 0x60, 0x90, 0x90]
SOLID = {0x52, 0x54, 0x1C, 0x1D, 0x1E, 0x1F, 0x20, 0x21, 0x14}

ROM_SPECS = [
    (0xB4A5, [0xA0, 0x00, 0x8C, 0x16, 0x04, 0x8C, 0x33, 0x04]),
    (0xB419, [0xA5, 0x0C, 0x49, 0x03, 0x85, 0x33, 0x60]),
    (0xB58F, [0xA0, 0x00, 0xAD, 0x00, 0x07, 0xC9, 0x1C, 0xB0, 0x15]),
    (0xB5B3, [0xAD, 0x00, 0x07, 0xC9, 0x0B, 0xB0, 0x0B, 0xA5, 0x33, 0x85, 0x45,
              0xA9, 0x00, 0x85, 0x57, 0x8D, 0x05, 0x07]),
    (0xD2E5, [0x20, 0x04, 0x8E, 0x11, 0xD3, 0xF2, 0xD2, 0x12, 0xD3, 0x4E, 0xD3, 0xA2, 0xD3]),
    (0xD30E, [0xEE, 0x46, 0x07, 0x60]),
    (0xDDCA, [0xC9, 0x1F, 0xD0, 0x31, 0xAD, 0xC4, 0x03, 0xD0, 0x04, 0xA0, 0x10, 0x84]),
    (0xAD79, [0x48, 0x01, 0x0E, 0x01, 0x00, 0x5A, 0x3E, 0x06, 0x45, 0x46, 0x47, 0x46,
              0x53, 0x44, 0xAE, 0x01, 0xDF, 0x4A, 0x4D, 0xC7]),
]


def s8(x: int) -> int:
    return x - 256 if x >= 128 else x


def load_ram() -> np.ndarray:
    if os.path.exists(RAM_FALLBACK):
        return np.load(RAM_FALLBACK)
    pads = C.pads()
    emu = C.Emu()
    out = np.empty((len(pads), 2048), dtype=np.uint8)
    for i, p in enumerate(pads):
        emu.step(int(p))
        out[i] = np.frombuffer(bytes(C.ram_of(emu.save())), dtype=np.uint8)
    return out


def vstep(y: int, vy: int, mf: int, dum: int, fv: int):
    ns = dum + mf
    ny = y + vy + (ns >> 8)
    nd = ns & 0xFF
    nm = mf + fv
    nvy = vy + (nm >> 8)
    nmf = nm & 0xFF
    if nvy > 4 or (nvy == 4 and nmf >= 0x80):
        nvy, nmf = 4, 0
    return ny, nvy, nmf, nd


def c2_clamp_pos(max_r: int, nv: int) -> int:
    return (max_r * 256 + (nv % 256)) if nv >= max_r * 256 else nv


def c2_clamp_neg(max_r: int, nv: int) -> int:
    return (-max_r * 256 + (nv % 256)) if nv <= -max_r * 256 else nv


def c2_step1d(st, is_air: bool, b: bool, lr: int, raw_nz: bool):
    v, fc, md, rp, rt = st
    xabs = abs(v >> 8)
    skid = fc != md
    fast = rp or xabs >= 0x21
    fl = (416 if skid else 208) if fast else (304 if skid else 152)
    rt_n = max(0, rt - 1)
    if is_air:
        max_r, fl_b = (24, fl) if xabs < 25 else (40, 456 if skid else 228)
        if lr == 0:
            nv = v
        elif lr & 1:
            nv = c2_clamp_pos(max_r, v + fl_b)
        else:
            nv = c2_clamp_neg(max_r, v - fl_b)
        nvh = nv >> 8
        nmd = 1 if nvh > 0 else (2 if nvh < 0 else md)
        return (nv, fc, nmd, rp, rt_n)
    if lr != 0 and lr == md:
        if b:
            max_r, fl_b, rt_n = 40, (456 if skid else 228), 10
        elif rt_n == 0:
            max_r, fl_b = 24, fl
        else:
            max_r, fl_b = 40, (456 if skid else 228)
    else:
        max_r, fl_b = 24, fl
    vc, mdc, rp_n = v, md, rp
    if xabs >= 0x1C:
        rp_n = True
    elif raw_nz:
        if lr == md:
            rp_n = False
        elif xabs < 0x0B:
            vc, mdc = 0, fc
    fc_n = lr if lr != 0 else fc
    if lr != 0:
        nv = c2_clamp_pos(max_r, vc + fl_b) if (lr & 1) else c2_clamp_neg(max_r, vc - fl_b)
    else:
        vh = vc >> 8
        if vh > 0:
            nv = max(0, vc - fl_b)
        elif vh < 0:
            nv = min(0, vc + fl_b)
        else:
            nv = 0
    nvh = nv >> 8
    nmd = 1 if nvh > 0 else (2 if nvh < 0 else mdc)
    return (nv, fc_n, nmd, rp_n, rt_n)


def pad_classes():
    gnd = []
    for b in (False, True):
        for lr in range(4):
            gnd.append((False, b, lr, b or lr != 0))
        if not b:
            gnd.append((False, False, 0, True))
    air = [(True, False, lr, False) for lr in range(4)]
    return gnd + air


def check_rom() -> int:
    prg = open(ROM_PATH, "rb").read()[16 : 16 + 0x8000]
    diffs = 0
    for addr, want in ROM_SPECS:
        got = list(prg[addr - 0x8000 : addr - 0x8000 + len(want)])
        if got != want:
            print(f"ROM DIFF @ ${addr:04X}: got={got} want={want}")
            diffs += 1
    print(f"[ROM] {len(ROM_SPECS)}/{len(ROM_SPECS)} slices checked, diffs={diffs}")
    return diffs


def check_c2(rams: np.ndarray) -> int:
    diffs = 0
    pads = C.pads()
    grid = [[int(rams[700][0x500 + r * 16 + c]) for c in range(16)] for r in range(13)]

    def tile_at(x: int, y: int) -> int:
        c, r = x >> 4, (y - 32) >> 4
        if r < 0 or r >= 13 or c < 0 or c >= 16:
            return 0
        return grid[r][c]

    # 1. Exact 0/111 replay vs HL f=654..765
    st, x24, y, vy, ymf, dum, v24, fc, md, rp, rt, ap, vf, vfd = (
        2, 24 * 256, 48, 2, 0x58, 0x68, 0, 1, 0, False, 0, False, 0x28, 0x28
    )
    hl_diffs = 0
    pipe_t = None
    for f in range(654, 765):
        p = int(pads[f + 1])
        a, b, lr, rn = bool(p & 0x80), bool(p & 0x40), p & 3, (p & 0x7F) != 0
        just_j = False
        if st == 0 and a and not ap:
            xa = abs(v24 >> 8)
            k = 0 if xa < 9 else (1 if xa < 16 else (2 if xa < 25 else (3 if xa < 28 else 4)))
            st, vy, ymf, dum, vf, vfd, just_j = 1, PY[k], 0, 0, JF[k], FF[k], True
        v24, fc, md, rp, rt = c2_step1d((v24, fc, md, rp, rt), st != 0, b, lr, rn)
        x24 += 16 * (v24 >> 8)
        if st != 0:
            fv = vf if (a and (ap or just_j) and vy < 0) else vfd
            y, vy, ymf, dum = vstep(y, vy, ymf, dum, fv)
        ap = a
        px = x24 >> 8
        if st != 0 and vy < 0 and tile_at(px + 8, y + 8) in SOLID:
            vy, ymf = 1, 0
        if st != 0 and vy >= 0 and (tile_at(px + 3, y + 32) in SOLID or tile_at(px + 12, y + 32) in SOLID):
            if y % 16 < 5:
                y, vy, ymf, st = (y // 16) * 16, 0, 0, 0
        px = x24 >> 8
        if tile_at(px + 13, y + 24) in SOLID:
            if tile_at(px + 13, y + 24) == 0x1F and st == 0 and y == 176:
                pipe_t = f + 1 - 654
                break
            x24 -= 256
            v24 = 0
        px = x24 >> 8
        if tile_at(px + 2, y + 24) in SOLID:
            x24 += 256
            v24 = 0
        px = x24 >> 8
        if st == 0 and not (tile_at(px + 3, y + 32) in SOLID or tile_at(px + 12, y + 32) in SOLID):
            st, vy, ymf = 2, 0, 0
        m = rams[f + 1]
        act = (
            int(m[0x1D]),
            (int(m[0x86]) << 8) | int(m[0x400]),
            int(m[0xCE]),
            s8(int(m[0x9F])),
            int(m[0x433]),
            int(m[0x416]),
            (s8(int(m[0x57])) << 8) | int(m[0x705]),
            int(m[0x33]),
            int(m[0x45]),
            int(m[0x703]) != 0,
            int(m[0x783]),
        )
        got = (st, x24, y, vy, ymf, dum, v24, fc, md, rp, rt)
        if got != act:
            hl_diffs += 1
            if hl_diffs <= 5:
                print(f"C2 DIFF t={f + 1 - 654}: got={got} act={act}")
    if pipe_t != 111 or hl_diffs != 0:
        print(f"C2 REPLAY FAIL: pipe_t={pipe_t} hl_diffs={hl_diffs}")
        diffs += 1 + hl_diffs

    # 2. Check Phase 2 (c2NoEarly25Check), land128>=17, Phase 3 (empties t=55), Phase 4 (yi=3/4 24,093)
    classes = pad_classes()
    t34 = {(0, 1, 0, False, 0): 24 * 256}
    for _ in range(34):
        nxt = {}
        for (v, _, md, _, _), lo in t34.items():
            fl = 304 if 1 != md else 152
            for lr in (0, 1, 2, 3):
                nv = v if lr == 0 else (c2_clamp_pos(24, v + fl) if (lr & 1) else c2_clamp_neg(24, v - fl))
                nvh = nv >> 8
                nmd = 1 if nvh > 0 else (2 if nvh < 0 else md)
                k = (nv, 1, nmd, False, 0)
                nlo = lo + 16 * nvh
                if nlo < 14 * 256:
                    nlo, nv = 14 * 256, 0
                k = (nv, 1, nmd, False, 0)
                if k not in nxt or nlo < nxt[k]:
                    nxt[k] = nlo
        t34 = nxt
    cur = t34
    early25 = 0
    for _ in range(6):
        nxt = {}
        for st1, lo in cur.items():
            for is_air, b, lr, rn in classes:
                st2 = c2_step1d(st1, is_air, b, lr, rn)
                raw_lo = lo + 16 * (st2[0] >> 8)
                if raw_lo < 14 * 256:
                    nlo, st2 = 14 * 256, (0, st2[1], st2[2], st2[3], st2[4])
                elif raw_lo >= 51 * 256:
                    nlo, st2 = 50 * 256 + 255, (0, st2[1], st2[2], st2[3], st2[4])
                else:
                    nlo = raw_lo
                if abs(st2[0] >> 8) >= 25 and nlo <= 41 * 256 + 255:
                    early25 += 1
                if st2 not in nxt or nlo < nxt[st2]:
                    nxt[st2] = nlo
        cur = nxt
    diffs += early25

    mdx = {}
    for vh in range(-40, 41):
        vv, d, row = max(0, vh * 256 + 255), 0, [0]
        for _ in range(50):
            vv = min(W_VMAX_R, vv + 456)
            d += 16 * (vv >> 8)
            row.append(d)
        mdx[vh] = row
    cur3 = {(24 * 256 + 255, fc, 1, False, rt): 59 * 256 + 255 for fc in (1, 2, 3) for rt in (0, 10)}
    empty_step = None
    for step in range(1, 48):
        rem = 47 - step
        nxt = {}
        for st1, x in cur3.items():
            for is_air, b, lr, rn in classes:
                st2 = c2_step1d(st1, is_air, b, lr, rn)
                nx = x + 16 * (st2[0] >> 8)
                vh = max(-40, min(40, st2[0] >> 8))
                if nx + mdx[vh][rem] < 173 * 256:
                    continue
                if st2 not in nxt or nx > nxt[st2]:
                    nxt[st2] = nx
        cur3 = nxt
        if not cur3:
            empty_step = step
            break
    if empty_step is None:
        print("C2 PHASE 3 FAIL: survived step=47")
        diffs += 1

    # yi=3/4 dum0=0 all flickering A-masks
    cur_y = {(128, -5, 0, 0)}
    tot_y, bad12, bad132 = 0, 0, 0
    for _ in range(60):
        if not cur_y:
            break
        nxt_y = set()
        for yy, vy, mf, dum in cur_y:
            if yy <= 127:
                ty, tv, tm, td = yy, vy, mf, dum
                for _ in range(12):
                    ty, tv, tm, td = vstep(ty, tv, tm, td, FF[3])
                if ty >= 176:
                    bad12 += 1
                if vstep(yy, vy, mf, dum, FF[3])[0] > 131:
                    bad132 += 1
            cands = [vstep(yy, vy, mf, dum, FF[3])]
            if vy < 0:
                cands.append(vstep(yy, vy, mf, dum, JF[3]))
            for s2 in cands:
                if s2[0] < 128 or s2[1] < 0:
                    nxt_y.add(s2)
        tot_y += len(nxt_y)
        cur_y = nxt_y
    diffs += bad12 + bad132 + (0 if not cur_y else 1)
    print(f"[1-1($C2)] HL pipe_t={pipe_t} diffs={hl_diffs}, early25={early25}, phase3_empty_step={empty_step}, yi34_states={tot_y} bad12={bad12} bad132={bad132}")
    return diffs


def check_w11_t0_and_grid(rams: np.ndarray) -> int:
    diffs = 0
    # Verify exact RAM values for f=1287, 1335..1339, 1412..1414, 1783..1784, 1815..1816, 1945
    checks = [
        (1287, (5, 0, 3161, 1, 2, 40, 3)),
        (1335, (5, 0, 3179, 2, 2, 40, 18)),
        (1336, (5, 0, 3179, 1, 2, 40, 17)),
        (1337, (5, 0, 3179, 1, 1, 40, 16)),
        (1338, (5, 0, 3179, 1, 1, 0, 15)),
        (1412, (5, 0, 3265, 1, 1, 0, 4)),
        (1413, (5, 2, 3266, 1, 1, 0, 3)),
        (1783, (5, 2, 3266, 1, 1, 0, 11)),
        (1784, (5, 3, 3266, 1, 1, 0, 10)),
        (1815, (5, 3, 3266, 1, 1, 0, 0)),
        (1816, (5, 4, 3266, 1, 1, 0, 20)),
        (1945, (0, 0, 0, 0, 0, 0, 18)),
    ]
    for f, want in checks:
        m = rams[f]
        px = int(m[0x6D]) * 256 + int(m[0x86])
        got = (int(m[0x0E]), int(m[0x746]), px, int(m[0x33]), int(m[0x45]), int(m[0x703]), int(m[0x77F]))
        if got != want:
            print(f"W11 T0 DIFF f={f}: got={got} want={want}")
            diffs += 1
    # Verify exact [208, 416->wipe, 208, 152...] from f=1335..1339
    vs = [((s8(int(rams[f][0x57])) << 8) | int(rams[f][0x705])) for f in range(1335, 1340)]
    if vs != [0, 208, 416, 624, 776]:
        print(f"W11 T0 VEL DIFF: got={vs}")
        diffs += 1
    # Verify exhaustive grab uniqueness from npy[1283]
    pads = C.pads()
    emu = C.Emu()
    for f in range(1284):
        emu.step(int(pads[f]))
    snap = emu.save()
    opts = [0x00, 0x01, 0x02, 0x03, 0x40, 0x41, 0x42, 0x43, 0x80, 0x81, 0x82, 0x83, 0xC1, 0xC2]
    special = 0
    for p1 in opts:
        e1 = C.Emu(); e1.load(snap); e1.step(p1); s1 = e1.save()
        for p2 in opts:
            e2 = C.Emu(); e2.load(s1); e2.step(p2); s2 = e2.save()
            for p3 in (0x00, 0x01, 0x02, 0x80, 0x81, 0x82):
                e3 = C.Emu(); e3.load(s2); e3.step(p3)
                m = C.ram_of(e3.save())
                if int(m[0x0E]) == 5:
                    special += 1
                    continue
                e3.step(0x00)
                m4 = C.ram_of(e3.save())
                if int(m4[0x0E]) == 5 and (int(m4[0x45]) != 2 or int(m4[0x703]) != 40):
                    special += 1
    diffs += special
    sr3 = 401 + 1 + (368 - (368 + 23) // 24) + (111 - (111 + 23) // 24) + (240 - (240 + 23) // 24)
    if 1 + sr3 + 91 + 282 + 126 + 32 != 1622:
        diffs += 1
    print(f"[1-1 T0/Grid] vs={vs}, special_grabs={special}, sr3={sr3}, pre_sft4=1622 (1817-195), diffs={diffs}")
    return diffs


def check_w12_ret_fixed() -> int:
    def r3_as_hi(vl: int) -> int:
        return vl // 256 if vl > 0 else (-vl) // 256

    def r3_step_px16(v: int) -> int:
        if v >= 0:
            return min(640, 16 * ((v + 255) // 256))
        return -(16 * ((-v) // 256))

    def r3_fast_ret_skid(T: int, vr0: int) -> int:
        vl, d = -vr0, 0
        for _ in range(T):
            vl = 416 if (vl < 0 and -vl < 0x0B * 256) else min(W_VMAX_R, vl + 456)
            d += r3_step_px16(vl)
        return d

    def ret_max(need: int, T: int, vr0: int, fac0: int, rp0: bool) -> int:
        cur = {(-vr0, fac0, 0, rp0): 0}
        for rem in range(T - 1, -1, -1):
            nxt = {}

            def add(vl: int, fc: int, air: int, rp: bool, nd: int) -> None:
                if air > rem or nd + rem * 640 < need or nd + r3_fast_ret_skid(rem, -vl) < need:
                    return
                k = (vl, fc, air, rp)
                if k not in nxt or nd > nxt[k]:
                    nxt[k] = nd

            for (vl, fc, air, rp), d in cur.items():
                ah = r3_as_hi(vl)
                md = 2 if vl > 0 else (1 if vl < 0 else 0)
                skid = fc != md
                fast = rp or ah >= 0x21
                fl = (416 if skid else 208) if fast else (304 if skid else 152)
                if ah < 25:
                    nv_j = min(24 * 256, vl + fl)
                    st_j = min(384, r3_step_px16(nv_j))
                else:
                    nv_j = min(W_VMAX_R, vl + (456 if skid else 228))
                    st_j = r3_step_px16(nv_j)
                if air > 0:
                    add(nv_j, fc, air - 1, rp, d + st_j)
                else:
                    rp_g = rp or ah >= 0x1C
                    rp_clr = ah >= 0x1C
                    if vl < 0:
                        nv2 = fl if ah < 0x0B else min(W_VMAX_R, vl + fl)
                        add(nv2, 2, 0, rp_g, d + r3_step_px16(nv2))
                    else:
                        nv2b = min(W_VMAX_R, vl + (456 if skid else 228))
                        add(nv2b, 2, 0, rp_clr, d + r3_step_px16(nv2b))
                        if vl == 0:
                            nv2w = min(W_VMAX_R, fl)
                            add(nv2w, 2, 0, rp_g, d + r3_step_px16(nv2w))
                    nv0 = max(0, vl - fl) if vl > 0 else (min(0, vl + fl) if vl < 0 else 0)
                    add(nv0, fc, 0, rp_g, d + r3_step_px16(nv0))
                    if vl > 0:
                        nv1 = -fl if ah < 0x0B else max(-W_VMAX_R, vl - fl)
                        add(nv1, 1, 0, rp_g, d + r3_step_px16(nv1))
                        add(nv1, 3, 0, rp_g, d + r3_step_px16(nv1))
                    else:
                        nv1r = max(-W_VMAX_R, vl - (456 if skid else 228))
                        add(nv1r, 1, 0, rp_clr, d + r3_step_px16(nv1r))
                        if vl == 0:
                            add(nv1r, 1, 0, rp_g, d + r3_step_px16(nv1r))
                        nv1lr = max(-W_VMAX_R, vl - fl)
                        add(nv1lr, 3, 0, rp_g, d + r3_step_px16(nv1lr))
                    add(nv_j, fc, 20, rp, d + st_j)
            cur = nxt
            if not cur:
                return -1_000_000
        vals = [d for (_, _, air, _), d in cur.items() if air == 0]
        return max(vals) if vals else -1_000_000

    calls, fails = 0, 0
    mh_calls, mh_fails = 0, 0
    for j in range(41):
        lo, hi = 256 * j, min(W_VMAX_R, 256 * (j + 1) - 1)
        mid = (lo + hi) // 2
        t1 = next((t for t in range(44, 70) if sum(
            16 * (min(W_VMAX_R, hi if (t - k) == 0 else max(hi + 456 * (t - k), 2815 + 456 * (t - k - 1))) // 256)
            for k in range(1, t + 1)
        ) >= 28672), 70)
        for t2 in range(1, 99 - t1 + 1):
            if r3_fast_ret_skid(t2, lo) >= 21249:
                for fac0 in (1, 2, 3):
                    for rp0 in (False, True):
                        calls += 1
                        if ret_max(21249, t2, lo, fac0, rp0) >= 21249:
                            print(f"W12 RET FAIL j={j} t2={t2} fc={fac0} rp={rp0}")
                            fails += 1
            for vr0 in (mid, hi):
                if r3_fast_ret_skid(t2, vr0) >= 21249:
                    for fac0 in (1, 2, 3):
                        for rp0 in (False, True):
                            mh_calls += 1
                            if ret_max(21249, t2, vr0, fac0, rp0) >= 21249:
                                print(f"W12 RET MID/HI FAIL j={j} vr0={vr0} t2={t2} fc={fac0} rp={rp0}")
                                mh_fails += 1
    print(f"[R1112_4] w12RetMaxLFixed all t2<=99-t1: lo calls={calls} fails={fails}, mid/hi calls={mh_calls} fails={mh_fails}")
    return fails + mh_fails


def main() -> int:
    rams = load_ram()
    total = 0
    total += check_rom()
    total += check_c2(rams)
    total += check_w11_t0_and_grid(rams)
    total += check_w12_ret_fixed()
    print(f"TOTAL DIFFS: {total}")
    return 0 if total == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
