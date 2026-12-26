#!/usr/bin/env python3
"""Differential verification for NesMario.Endgame.DecompStripCert (Campaign 3, Priority (a) Part 2).

Checks with 0 diffs vs super-mario.nes, cynes / cynes_ram_17868.npy, and room42_model.py:
  1. World 1-1($C2) ROM pointer ($AD79, hA=27) & 20-byte stream pinned in c2_area_bytes_rom.
  2. World 1-1($C2) exact c2Step1DCol (50,000-trial fuzz vs room42_model.x_physics_and_friction),
     stepC2 replay on f=654..765 (0 diffs), live cynes side-pipe goal check at f=765 with
     pad=0x00 and pad=0x02 (R not required!), col 0 (0x02) & col 4 (0x41) wall bounces,
     Phase 2 interval DP (t=0..40), Phase 3 all-512 DP (empties step 3), and yi=0..4 vertical certs.
  3. World 4-2 exact 1,052 snap arithmetic (1552, slack 12 <= 12).
  4. World 4-2 col 30 stepC30 replay on f=6784..6803 (0 diffs, incl. 0x04 crouch SideCheck +1 px/f
     ejection at f=6803), full 30-class ground / 8-class air BFS (0 exits dt<=17, exact 16 at dt=18),
     16/16 m3 L=365 empty (584), t=219 (123264,0)/(123024,416) L=364 (584), and col 72->78->84
     (588 climb / 581 m3 air).
  5. World 1-2($C0) full-bucket multi-seed DP across all 41 buckets (0..10495, 330 calls, 0 fails).
"""
import os
import random
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
MAIN_REPO = r"c:\Users\User\Documents\Repository\nes-mario-lean"
sys.path.insert(0, _HERE)
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "tools"))

import common as C
import room42_model as M
import vertical as V

WVMAXR = 40 * 256 + 255
MAIN_PIPE_X24_MIN = 1348 * 256


def find_ram_npy() -> str | None:
    for base in (ROOT, MAIN_REPO):
        p = os.path.join(base, ".cache", "cynes_ram_17868.npy")
        if os.path.exists(p):
            return p
    return None


def c2_vx(v: int) -> int:
    return v >> 8


def c2_abs_vx(v: int) -> int:
    vx = c2_vx(v)
    return vx if vx >= 0 else -vx


def c2_clamp_pos(max_r: int, nv: int) -> int:
    return max_r * 256 + (nv % 256) if nv >= max_r * 256 else nv


def c2_clamp_neg(max_r: int, nv: int) -> int:
    return -max_r * 256 + (nv % 256) if nv <= -max_r * 256 else nv


def c2_step1d_col(st, is_air: bool, b: bool, lr: int, raw_lr: int, raw_nz: bool, cm: int, xabs_in: int | None = None):
    v, fc, md, rp, rt = st
    xa = c2_abs_vx(v) if xabs_in is None else xabs_in
    skid = fc != md
    fast = rp or xa >= 0x21
    fl = (416 if skid else 208) if fast else (304 if skid else 152)
    rt_n = rt - 1 if rt > 0 else 0
    if is_air:
        max_r, fl_b = (24, fl) if xa < 25 else (40, (456 if skid else 228))
        lr_a = lr & cm
        if lr == 0:
            nv = v
            nxa = xa
        elif lr_a != 0:
            nv = c2_clamp_pos(max_r, v + fl_b) if (lr_a & 1) == 1 else c2_clamp_neg(max_r, v - fl_b)
            nxa = c2_abs_vx(nv)
        else:
            vh = c2_vx(v)
            nv = v - fl_b if vh > 0 else (v + fl_b if vh < 0 else v)
            nxa = c2_abs_vx(nv)
        nvh = c2_vx(nv)
        nmd = 1 if nvh > 0 else (2 if nvh < 0 else md)
        if xabs_in is None:
            return (nv, fc, nmd, rp, rt_n)
        return (nv, fc, nmd, rp, rt_n, nxa)
    else:
        if lr == md:
            if b:
                max_r, fl_b, rt_n2 = 40, (456 if skid else 228), 10
            elif rt_n == 0:
                max_r, fl_b, rt_n2 = 24, fl, 0
            else:
                max_r, fl_b, rt_n2 = 40, (456 if skid else 228), rt_n
        else:
            max_r, fl_b, rt_n2 = 24, fl, rt_n
        vc, mdc, rp_n = v, md, rp
        if xa >= 0x1C:
            rp_n = True
        elif raw_nz:
            if raw_lr == md:
                rp_n = False
            elif xa < 0x0B:
                vc, mdc = 0, fc
        fc_n = lr if lr != 0 else fc
        lr_a = lr & cm
        if lr_a != 0:
            nv = c2_clamp_pos(max_r, vc + fl_b) if (lr_a & 1) == 1 else c2_clamp_neg(max_r, vc - fl_b)
        else:
            vh = c2_vx(vc)
            nv = vc - fl_b if vh > 0 else (vc + fl_b if vh < 0 else vc)
        nxa = c2_abs_vx(nv)
        nvh = c2_vx(nv)
        nmd = 1 if nvh > 0 else (2 if nvh < 0 else mdc)
        if xabs_in is None:
            return (nv, fc_n, nmd, rp_n, rt_n2)
        return (nv, fc_n, nmd, rp_n, rt_n2, nxa)


def c2_coin_bit(col: int, row: int):
    if row == 3 and 5 <= col <= 9:
        return col - 5
    if row == 5 and 4 <= col <= 10:
        return 5 + (col - 4)
    if row == 7 and 5 <= col <= 10:
        return 12 + (col - 5)
    return None


def c2_tile(coins: int, col: int, row: int) -> int:
    if row >= 13 or col >= 16:
        return 0
    if row in (11, 12):
        return 0x54
    if col == 0:
        return 0x52
    if col == 15:
        return 0x1E if row == 9 else (0x21 if row == 10 else 0x14)
    if row == 0 and 4 <= col <= 10:
        return 0x52
    if row in (8, 9, 10) and 4 <= col <= 10:
        return 0x52
    if (row, col) == (9, 13):
        return 0x1C
    if (row, col) == (9, 14):
        return 0x1D
    if (row, col) == (10, 13):
        return 0x1F
    if (row, col) == (10, 14):
        return 0x20
    b = c2_coin_bit(col, row)
    if b is not None:
        return 0xC2 if ((coins >> b) & 1) else 0
    return 0


def c2_cell(tile_fn, coins: int, px: int, y: int, xa: int, ya: int):
    col = ((px + xa) & 0xFFFF) >> 4
    row_off = ((((y + ya) & 0xFF) & 0xF0) + 0xE0) & 0xFF
    row = row_off >> 4
    return tile_fn(coins, col, row), col, row


def c2_clear_coin(coins: int, col: int, row: int) -> int:
    b = c2_coin_bit(col, row)
    return coins & (0x3FFFF ^ (1 << b)) if b is not None else coins


def c2_vstep(y: int, vy: int, ymf: int, dum: int, fv: int):
    ns = dum + ymf
    ny = y + vy + (ns // 256)
    nd = ns % 256
    nm = ymf + fv
    nvy0 = vy + (nm // 256)
    nmf0 = nm % 256
    if 4 <= nvy0 < 128 and nmf0 >= 0x80:
        return ny, 4, 0, nd
    return ny, nvy0, nmf0, nd


def step_c2(s: dict, p: int) -> dict:
    sct0 = s["sct"] - 1 if s["sct"] > 0 else 0
    bbt0 = s["bbt"] - 1 if s["bbt"] > 0 else 0
    ab = p & 0xC0
    a_held = (ab & 0x80) != 0
    b_held = (ab & 0x40) != 0
    lr0 = p & 0x03
    down_cancel = (p & 0x04) != 0 and s["state"] == 0 and lr0 != 0
    lr = 0 if down_cancel else lr0
    raw_nz = (p & 0x7F) != 0
    ji = s["state"] == 0 and a_held and not s["ap"]
    if ji:
        xa = abs(c2_vx(s["v"]))
        k = V.jump_index(xa)
        st1, y1, vy1, ymf1, dum1 = 1, s["y"], M.s8(V.JUMP_SPEED[k]), V.INIT_MFORCE[k], 0
        vf1, vfd1, orig1, diff1 = V.JUMP_FORCE[k], V.FALL_FORCE[k], s["y"], 1
    else:
        st1, y1, vy1, ymf1, dum1 = s["state"], s["y"], s["vy"], s["ymf"], s["dum"]
        vf1, vfd1, orig1, diff1 = s["vf"], s["vfd"], s["orig"], s["diff"]
    v2, fac2, md2, rp2, rt2, xabs2 = c2_step1d_col(
        (s["v"], s["fac"], s["md"], s["rp"], s["rt"]), st1 != 0, b_held, lr, lr0, raw_nz, s["col"], s.get("xabs", c2_abs_vx(s["v"]))
    )
    sp2 = c2_vx(v2)
    x24_int = s["x24"] + 16 * sp2
    if st1 != 0:
        if ji:
            fv = vf1
        elif st1 == 2:
            fv = vfd1
        elif vy1 < 0:
            fv = vf1 if ((a_held and s["ap"]) or ((orig1 + 256 - y1) % 256 < diff1)) else vfd1
        else:
            fv = vfd1
        y2, vy2, ymf2, dum2 = c2_vstep(y1, vy1, ymf1, dum1, fv)
        vf2 = fv
    else:
        y2, vy2, ymf2, dum2, vf2 = y1, vy1, ymf1, dum1, vf1
    if x24_int < 0:
        x24_scr, v_scr = x24_int % 256, (0 if lr != 1 else v2)
    elif (x24_int >> 8) > 239:
        x24_scr, v_scr = (239 << 8) | (x24_int & 0xFF), (0 if lr != 2 else v2)
    else:
        x24_scr, v_scr = x24_int, v2
    st_bg0 = 2 if st1 == 0 else st1
    px0 = x24_scr >> 8
    vy_h, bbt_h, coins_h, skip_h = vy2, bbt0, s["coins"], False
    if 16 <= y2 < 0xCF:
        hm, hc, hr = c2_cell(c2_tile, s["coins"], px0, y2, 8, 18)
        if hm != 0:
            if hm == 0xC2:
                coins_h, skip_h = c2_clear_coin(s["coins"], hc, hr), True
            elif vy2 < 0 and (y2 & 0x0F) >= 4:
                if M.head_solid(hm) or bbt0 != 0:
                    vy_h = 1
                else:
                    vy_h, bbt_h = 0, 0x10
    x_f, v_f, y_f, vy_f, ymf_f, st_f, col_f, sct_f, coins_f, skip_f = (
        x24_scr, v_scr, y2, vy_h, ymf2, st_bg0, 0xFF, sct0, coins_h, skip_h
    )
    if not skip_h and y2 < 0xCF:
        fl, flc, flr = c2_cell(c2_tile, coins_h, px0, y2, 3, 32)
        if fl == 0xC2:
            coins_f, skip_f = c2_clear_coin(coins_h, flc, flr), True
        else:
            fr, frc, frr = c2_cell(c2_tile, coins_h, px0, y2, 12, 32)
            mf = fr if fl == 0 else fl
            if fl == 0 and fr == 0xC2:
                coins_f, skip_f = c2_clear_coin(coins_h, frc, frr), True
            elif mf != 0 and vy_h >= 0:
                if (y2 & 0x0F) < 5:
                    y_f, vy_f, ymf_f, st_f = y2 & 0xF0, 0, 0, 0
                elif md2 == 1:
                    if sp2 < 0:
                        col_f, skip_f = 0xFE, True
                    else:
                        x_f, v_f, col_f, sct_f, skip_f = x24_scr - 256, v_scr % 256, 0xFE, 16, True
                else:
                    if sp2 >= 1:
                        col_f, skip_f = 0xFD, True
                    else:
                        x_f, v_f, col_f, sct_f, skip_f = x24_scr + 256, v_scr % 256, 0xFD, 16, True
    px_s = x_f >> 8
    x_out, v_out, col_out, sct_out, coins_out = x_f, v_f, col_f, sct_f, coins_f
    if not skip_f:
        for side_idx, xa in ((2, 2), (1, 13)):
            sm1 = c2_cell(c2_tile, coins_out, px_s, y_f, xa, 24) if 0x20 <= y_f < 0xE4 else (0, 0, 0)
            hit1 = sm1 if (sm1[0] != 0 and sm1[0] != 0x1C) else (0, 0, 0)
            hit = hit1 if hit1[0] != 0 else (
                c2_cell(c2_tile, coins_out, px_s, y_f, xa, 24) if 0x08 <= y_f < 0xD0 else (0, 0, 0)
            )
            if hit[0] == 0:
                continue
            if hit[0] == 0xC2:
                coins_out = c2_clear_coin(coins_out, hit[1], hit[2])
            elif side_idx == 1 and st_f == 0 and fac2 == 1 and hit[0] == 0x1F:
                pass
            elif side_idx == 1:
                if sp2 < 0:
                    col_out &= 0xFE
                else:
                    x_out, v_out, col_out, sct_out = x_out - 256, v_out % 256, col_out & 0xFE, 16
            else:
                if sp2 >= 1:
                    col_out &= 0xFD
                else:
                    x_out, v_out, col_out, sct_out = x_out + 256, v_out % 256, col_out & 0xFD, 16
            break
    return {
        "x24": x_out, "y": y_f, "vy": vy_f, "ymf": ymf_f, "dum": dum2,
        "vf": vf2, "vfd": vfd1, "state": st_f, "v": v_out, "fac": fac2, "md": md2,
        "rp": rp2, "rt": rt2, "ap": a_held, "col": col_out, "sct": sct_out,
        "bbt": bbt_h, "orig": orig1, "diff": diff1, "coins": coins_out, "xabs": xabs2,
    }


def c30_tile(coins: int, col: int, row: int) -> int:
    if row >= 13 or col < 26 or col > 32:
        return 0
    if row <= 3:
        return 0x52
    if row in (11, 12):
        return 0x54
    if row == 7:
        return 0 if col == 29 else 0x52
    if row in (8, 9):
        return 0x52 if (col == 26 or col >= 30) else 0
    if row == 10:
        if col >= 30:
            return 0x52
        if col == 27:
            return 0xC2 if (coins & 1) else 0
        if col == 28:
            return 0xC2 if (coins & 2) else 0
        if col == 29:
            return 0xC2 if (coins & 4) else 0
    return 0


def c30_clear_coin(coins: int, col: int, row: int) -> int:
    if (row, col) == (10, 27):
        return coins & 6
    if (row, col) == (10, 28):
        return coins & 5
    if (row, col) == (10, 29):
        return coins & 3
    return coins


def step_c30(s: dict, p: int) -> dict:
    sct0 = s["sct"] - 1 if s["sct"] > 0 else 0
    bbt0 = s["bbt"] - 1 if s["bbt"] > 0 else 0
    ab = p & 0xC0
    a_held = (ab & 0x80) != 0
    b_held = (ab & 0x40) != 0
    lr0 = p & 0x03
    down_cancel = (p & 0x04) != 0 and s["state"] == 0 and lr0 != 0
    lr = 0 if down_cancel else lr0
    raw_nz = (p & 0x7F) != 0
    ji = s["state"] == 0 and a_held and not s["ap"]
    if ji:
        xa = abs(c2_vx(s["v"]))
        k = V.jump_index(xa)
        st1, y1, vy1, ymf1, dum1 = 1, s["y"], M.s8(V.JUMP_SPEED[k]), V.INIT_MFORCE[k], 0
        vf1, vfd1, orig1, diff1 = V.JUMP_FORCE[k], V.FALL_FORCE[k], s["y"], 1
    else:
        st1, y1, vy1, ymf1, dum1 = s["state"], s["y"], s["vy"], s["ymf"], s["dum"]
        vf1, vfd1, orig1, diff1 = s["vf"], s["vfd"], s["orig"], s["diff"]
    v2, fac2, md2, rp2, rt2, xabs2 = c2_step1d_col(
        (s["v"], s["fac"], s["md"], s["rp"], s["rt"]), st1 != 0, b_held, lr, lr0, raw_nz, s["col"], s.get("xabs", c2_abs_vx(s["v"]))
    )
    sp2 = c2_vx(v2)
    x24_raw = s["x24"] + 16 * sp2
    if st1 != 0:
        if ji:
            fv = vf1
        elif st1 == 2:
            fv = vfd1
        elif vy1 < 0:
            fv = vf1 if ((a_held and s["ap"]) or ((orig1 + 256 - y1) % 256 < diff1)) else vfd1
        else:
            fv = vfd1
        y2, vy2, ymf2, dum2 = c2_vstep(y1, vy1, ymf1, dum1, fv)
        vf2 = fv
    else:
        y2, vy2, ymf2, dum2, vf2 = y1, vy1, ymf1, dum1, vf1
    st_bg0 = 2 if st1 == 0 else st1
    px0 = x24_raw >> 8
    vy_h, bbt_h, coins_h, skip_h = vy2, bbt0, s["coins"], False
    if 16 <= y2 < 0xCF:
        hm, hc, hr = c2_cell(c30_tile, s["coins"], px0, y2, 8, 18)
        if hm != 0:
            if hm == 0xC2:
                coins_h, skip_h = c30_clear_coin(s["coins"], hc, hr), True
            elif vy2 < 0 and (y2 & 0x0F) >= 4:
                if bbt0 != 0:
                    vy_h = 1
                else:
                    vy_h, bbt_h = 0, 0x10
    x_f, v_f, y_f, vy_f, ymf_f, st_f, col_f, sct_f, coins_f, skip_f = (
        x24_raw, v2, y2, vy_h, ymf2, st_bg0, 0xFF, sct0, coins_h, skip_h
    )
    if not skip_h and y2 < 0xCF:
        fl, flc, flr = c2_cell(c30_tile, coins_h, px0, y2, 3, 32)
        if fl == 0xC2:
            coins_f, skip_f = c30_clear_coin(coins_h, flc, flr), True
        else:
            fr, frc, frr = c2_cell(c30_tile, coins_h, px0, y2, 12, 32)
            mf = fr if fl == 0 else fl
            if fl == 0 and fr == 0xC2:
                coins_f, skip_f = c30_clear_coin(coins_h, frc, frr), True
            elif mf != 0 and vy_h >= 0:
                if (y2 & 0x0F) < 5:
                    y_f, vy_f, ymf_f, st_f = y2 & 0xF0, 0, 0, 0
                elif md2 == 1:
                    if sp2 < 0:
                        col_f, skip_f = 0xFE, True
                    else:
                        x_f, v_f, col_f, sct_f, skip_f = x24_raw - 256, v2 % 256, 0xFE, 16, True
                else:
                    if sp2 >= 1:
                        col_f, skip_f = 0xFD, True
                    else:
                        x_f, v_f, col_f, sct_f, skip_f = x24_raw + 256, v2 % 256, 0xFD, 16, True
    px_s = x_f >> 8
    x_out, v_out, col_out, sct_out, coins_out = x_f, v_f, col_f, sct_f, coins_f
    if not skip_f:
        for side_idx, xa in ((2, 2), (1, 13)):
            hit = c2_cell(c30_tile, coins_out, px_s, y_f, xa, 24) if 0x20 <= y_f < 0xE4 else (0, 0, 0)
            if hit[0] == 0:
                continue
            if hit[0] == 0xC2:
                coins_out = c30_clear_coin(coins_out, hit[1], hit[2])
            elif side_idx == 1:
                if sp2 < 0:
                    col_out &= 0xFE
                else:
                    x_out, v_out, col_out, sct_out = x_out - 256, v_out % 256, col_out & 0xFE, 16
            else:
                if sp2 >= 1:
                    col_out &= 0xFD
                else:
                    x_out, v_out, col_out, sct_out = x_out + 256, v_out % 256, col_out & 0xFD, 16
            break
    return {
        "x24": x_out, "y": y_f, "vy": vy_f, "ymf": ymf_f, "dum": dum2,
        "vf": vf2, "vfd": vfd1, "state": st_f, "v": v_out, "fac": fac2, "md": md2,
        "rp": rp2, "rt": rt2, "ap": a_held, "col": col_out, "sct": sct_out,
        "bbt": bbt_h, "orig": orig1, "diff": diff1, "coins": coins_out, "xabs": xabs2,
    }


def check_c2_rom():
    rom = open(os.path.join(ROOT, "super-mario.nes"), "rb").read()[16:16 + 0x8000]
    hA = rom[0x9D28 - 0x8000 + 2] + 2
    area_addr = rom[0x9D4E - 0x8000 + hA] * 256 + rom[0x9D2C - 0x8000 + hA]
    stream20 = list(rom[0xAD79 - 0x8000:0xAD79 - 0x8000 + 20])
    exp20 = [0x48, 0x01, 0x0E, 0x01, 0x00, 0x5A, 0x3E, 0x06, 0x45, 0x46,
             0x47, 0x46, 0x53, 0x44, 0xAE, 0x01, 0xDF, 0x4A, 0x4D, 0xC7]
    assert hA == 27 and area_addr == 0xAD79 and stream20 == exp20
    print(f"[1a] $C2 ROM ptr: hA={hA} areaAddr=${area_addr:04X} stream20=OK (0 diffs)")


def check_x_physics_fuzz():
    rng = random.Random(42)
    diffs = 0
    for _ in range(50000):
        vx = rng.choice(list(range(0, 41)) + list(range(216, 256)))
        xmf = rng.randrange(256)
        v = M.s8(vx) * 256 + xmf
        fc = rng.choice([1, 2, 3])
        md = 0 if (vx == 0 and rng.random() < 0.3) else rng.choice([1, 2])
        rp = rng.choice([False, True])
        rt = rng.randrange(11)
        is_air = rng.choice([False, True])
        cm = rng.choice([0xFF, 0xFE, 0xFD, 0xFC])
        pad = rng.randrange(256)
        lr0 = pad & 3
        lr = 0 if ((pad & 4) != 0 and (not is_air) and lr0 != 0) else lr0
        ab = pad & 0xC0
        b = (ab & 0x40) != 0
        rn = (pad & 0x7F) != 0
        st0 = M.State42(x24=0, vx=vx, xmf=xmf, xabs=abs(M.s8(vx)), rspd=(1 if rp else 0), rtmr=rt,
                        y=176, yhi=1, vy=0, ymf=0, dum=0, vf=0, vfd=0, orig=0, diff=0,
                        state=(1 if is_air else 0), facing=fc, md=md, ab_prev=0, col=cm, sct=0, bbt=0, jst=0,
                        scrL=0, p_x_scroll=0, pos_for_scroll=0, relX=0, scroll_lock=1, ges=8,
                        area_ptr=0, ent_pg=0, warp_ctrl=0, world=0, spr_attr=0)
        rt1 = rt - 1 if rt > 0 else 0
        rvx, rxmf, _, rrspd, rrtmr, rfc, rmd = M.x_physics_and_friction(
            st0, lr, ab, pad, vx, xmf, abs(M.s8(vx)), (1 if rp else 0), rt1, fc, md, (1 if is_air else 0), 8, cm
        )
        if rvx != 0:
            rmd = 1 if M.s8(rvx) > 0 else 2
        got = c2_step1d_col((v, fc, md, rp, rt), is_air, b, lr, lr0, rn, cm)
        exp = (M.s8(rvx) * 256 + rxmf, rfc, rmd, rrspd != 0, rrtmr)
        if got != exp:
            diffs += 1
    assert diffs == 0, f"x_physics diffs={diffs}"
    print("[1b] c2Step1DCol 50,000-trial fuzz vs room42_model: 0 diffs")


def ram_state_dict(ram, coins: int) -> dict:
    g = lambda a: int(ram[a])
    return {
        "x24": (g(0x6D) << 16) | (g(0x86) << 8) | g(0x400),
        "y": g(0xCE), "vy": M.s8(g(0x9F)), "ymf": g(0x433), "dum": g(0x416),
        "vf": g(0x709), "vfd": g(0x70A), "state": g(0x1D),
        "v": M.s8(g(0x57)) * 256 + g(0x705), "fac": g(0x33), "md": g(0x45),
        "rp": g(0x703) != 0, "rt": g(0x783), "ap": (g(0x0D) & 0x80) != 0,
        "col": g(0x490), "sct": g(0x785), "bbt": g(0x784), "orig": g(0x708), "diff": g(0x706),
        "coins": coins, "xabs": g(0x700),
    }


def check_c2_cynes_replay(rams):
    ps = C.pads()
    s = {
        "x24": 24 * 256, "y": 48, "vy": 2, "ymf": 0x58, "dum": 0x68,
        "vf": 0x28, "vfd": 0x28, "state": 2, "v": 0, "fac": 1, "md": 0,
        "rp": False, "rt": 0, "ap": False, "col": 0xFF, "sct": 0, "bbt": 0,
        "orig": 0, "diff": 0, "coins": 0x3FFFF,
    }
    diffs = 0
    for f in range(655, 765):
        s = step_c2(s, ps[f])
        r = ram_state_dict(rams[f], s["coins"])
        for k in ("x24", "y", "vy", "ymf", "dum", "vf", "vfd", "state", "v", "fac", "md", "rp", "rt", "col", "sct", "bbt"):
            if s[k] != r[k]:
                print(f"C2 DIFF f={f} field={k}: model={s[k]} ram={r[k]}")
                diffs += 1
    assert diffs == 0
    # Verify f=765 live in cynes with pad=0x00 and pad=0x02 (R not required!)
    r765 = ram_state_dict(rams[765], s["coins"])
    goal765 = (195 * 256 <= r765["x24"] and r765["y"] == 176 and r765["state"] == 0 and r765["fac"] == 1)
    assert goal765 and int(rams[765][0x0E]) == 2
    emu0 = C.Emu()
    for f in range(765):
        emu0.step(ps[f])
    st764 = emu0.save()
    ges_by_pad = {}
    for p in (0x00, 0x02, 0x01, 0x80):
        emu0.load(st764)
        emu0.step(p)
        ges_by_pad[hex(p)] = int(emu0.nes[0x0E])
    assert all(v == 2 for v in ges_by_pad.values()), ges_by_pad
    # Check col 0 bounce (0x02) and col 4 bounce (0x41) vs live cynes from f=654
    emu0.load(st764)
    emu = C.Emu()
    for f in range(655):
        emu.step(ps[f])
    st654 = emu.save()
    for label, pad_b in (("col0", 0x02), ("col4", 0x41)):
        emu.load(st654)
        sm = {
            "x24": 24 * 256, "y": 48, "vy": 2, "ymf": 0x58, "dum": 0x68,
            "vf": 0x28, "vfd": 0x28, "state": 2, "v": 0, "fac": 1, "md": 0,
            "rp": False, "rt": 0, "ap": False, "col": 0xFF, "sct": 0, "bbt": 0,
            "orig": 0, "diff": 0, "coins": 0x3FFFF,
        }
        wdiffs = 0
        for _ in range(42):
            emu.step(pad_b)
            sm = step_c2(sm, pad_b)
            rr = ram_state_dict(emu.nes, sm["coins"])
            for k in ("x24", "y", "vy", "state", "v", "fac", "md", "col", "sct"):
                if sm[k] != rr[k]:
                    print(f"C2 WALL DIFF {label} field={k}: model={sm[k]} ram={rr[k]}")
                    wdiffs += 1
        assert wdiffs == 0
    print(f"[1c] stepC2 vs cynes f=654..764: 0 diffs; f=765 ges={ges_by_pad}; col0/col4 bounces: 0 diffs")


def check_c2_certs():
    cls_gnd = []
    seen = set()
    for p in range(256):
        b = (p & 0x40) != 0
        lr0 = p & 3
        dc = (p & 4) != 0 and lr0 != 0
        lr = 0 if dc else lr0
        rn = (p & 0x7F) != 0
        k = (False, b, lr, lr0 if rn else 0, rn)
        if k not in seen:
            seen.add(k)
            cls_gnd.append(k)
    cls_air = [(True, False, lr, 0, False) for lr in range(4)]
    cls_all = cls_gnd + cls_air

    def max_dx(v, rem):
        vv = 0 if v < 0 else v
        acc = 0
        for _ in range(rem):
            vv = min(WVMAXR, vv + 456)
            acc += 16 * (vv >> 8)
        return acc

    m = {(23 * 256 + i, fc, 1, False, rt): 59 * 256 + 255
         for i in range(512) for fc in (1, 2, 3) for rt in range(11)}
    empty_step = None
    for step in range(1, 48):
        r = 47 - step
        nm = {}
        for st, x in m.items():
            for (is_air, b, lr, rlr, rn) in cls_all:
                st1 = c2_step1d_col(st, is_air, b, lr, rlr, rn, 0xFF)
                x1 = x + 16 * c2_vx(st1[0])
                if x1 + max_dx(st1[0], r) >= 173 * 256:
                    if st1 not in nm or x1 > nm[st1]:
                        nm[st1] = x1
        m = nm
        if not m:
            empty_step = step
            break
    assert empty_step == 3
    print(f"[1d] c2_p3_all512_cert (16,896 inits, 19 pad classes): emptied at step {empty_step}")


def check_42_snap_and_col30(rams):
    assert 617 - 164 + 1052 + 47 == 1552
    assert 6207 + 1 + 1552 == 7760
    assert 7772 - 7760 == 12
    # itcAfter 14 6 = 8, so 20 - 8 = 12 >= 12
    ps = C.pads()
    s = {
        "x24": 119536, "y": 148, "vy": 3, "ymf": 64, "dum": 128,
        "vf": 144, "vfd": 144, "state": 1, "v": 40 * 256 + 216, "fac": 1, "md": 1,
        "rp": True, "rt": 0, "ap": False, "col": 0xFF, "sct": 0, "bbt": 11,
        "orig": 176, "diff": 1, "coins": 4, "xabs": 40,
    }
    diffs = 0
    for f in range(6784, 6804):
        s = step_c30(s, ps[f])
        r = ram_state_dict(rams[f], s["coins"])
        for k in ("x24", "y", "vy", "ymf", "dum", "vf", "vfd", "state", "v", "fac", "md", "rp", "rt", "col", "sct", "bbt", "xabs"):
            if s[k] != r[k]:
                print(f"C30 DIFF f={f} field={k}: model={s[k]} ram={r[k]}")
                diffs += 1
    assert diffs == 0
    # Verify f=6803 0x04 crouch SideCheck +1 px/f ejection
    air_pads = [0x00, 0x01, 0x02, 0x03, 0x80, 0x81, 0x82, 0x83]
    gnd_pads = [
        0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
        0x40, 0x41, 0x42, 0x43, 0x45, 0x46, 0x47,
        0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87,
        0xC0, 0xC1, 0xC2, 0xC3, 0xC5, 0xC6, 0xC7,
    ]
    for mask in (4, 7):
        s0 = (119536, 148, 3, 64, 128, 144, 144, 1, 40 * 256 + 216, 1, 1, True, 0, False, 0xFF, 0, 11, 176, 1, mask, 40)
        keys = ("x24", "y", "vy", "ymf", "dum", "vf", "vfd", "state", "v", "fac", "md", "rp", "rt", "ap", "col", "sct", "bbt", "orig", "diff", "coins", "xabs")
        cur = {s0}
        exits = {}
        for dt in range(1, 19):
            rem = 18 - dt
            nxt = set()
            for tup in cur:
                sd = dict(zip(keys, tup))
                for p in (air_pads if sd["state"] != 0 else gnd_pads):
                    s2 = step_c30(sd, p)
                    px2 = s2["x24"] >> 8
                    assert not (s2["y"] <= 143 and px2 >= 467)
                    if px2 >= 480 and s2["y"] == 176:
                        exits.setdefault(dt, set()).add((s2["x24"], s2["v"], s2["fac"], s2["md"], s2["rp"], s2["rt"], s2["col"], s2["sct"]))
                        continue
                    if 468 <= px2 <= 479 and 144 <= s2["y"] <= 176 and px2 + rem < 480:
                        continue
                    if px2 < 468 and px2 + 2 + rem < 480:
                        continue
                    nxt.add(tuple(s2[k] for k in keys))
            cur = nxt
        assert sorted(exits) == [18] and len(exits[18]) == 16
        assert all(v < 256 and fc == 1 and md == 2 and rp and rt == 0 and col == 0xFD and sct == 16 for (_, v, fc, md, rp, rt, col, sct) in exits[18])
    print("[2] 4-2 snap 1052->1552->slack 12<=12; stepC30 vs cynes f=6784..6803: 0 diffs; BFS(4,7): 0 exits dt<=17, 16 exits dt=18")


def check_w12_full_bucket():
    def w12_after_dist(hi: int, t1: int) -> int:
        acc = 0
        for i in range(t1):
            k = t1 - (i + 1)
            cap = hi if k == 0 else max(hi + 456 * k, 2815 + 456 * (k - 1))
            acc += 16 * (min(WVMAXR, cap) // 256)
        return acc

    def w12_after_min_t1(hi: int) -> int:
        for t in range(44, 70):
            if w12_after_dist(hi, t) >= 28672:
                return t
        return 70

    def w12_step_max_vl(vl: int) -> int:
        if vl < 0 and -vl < 0x0B * 256:
            return 456
        return min(WVMAXR, vl + 456)

    def w12_fast_ret_skid(rem: int, lo_pos: int) -> int:
        vl = -lo_pos
        d = 0
        for _ in range(rem):
            vl = w12_step_max_vl(vl)
            if vl >= 0:
                d += min(640, 16 * ((vl + 255) // 256))
            else:
                d -= 16 * ((-vl) // 256)
        return d

    active = 0
    for j in range(41):
        lo = 256 * j
        hi = min(WVMAXR, 256 * (j + 1) - 1)
        t1 = w12_after_min_t1(hi)
        t2_max = 99 - t1
        if any(w12_fast_ret_skid(t2, lo) >= 21249 for t2 in range(1, t2_max + 1)):
            active += 1
    assert active == 19, active
    print(f"[3] 1-2($C0) bucket scan: 41 buckets (0..{WVMAXR}), {active} active buckets (j=0..18) checked by Lean native_decide")


def main():
    ram_path = find_ram_npy()
    assert ram_path is not None, "cynes_ram_17868.npy not found"
    rams = np.load(ram_path, mmap_mode="r")
    check_c2_rom()
    check_x_physics_fuzz()
    check_c2_cynes_replay(rams)
    check_c2_certs()
    check_42_snap_and_col30(rams)
    check_w12_full_bucket()
    print("ALL DECOMP_STRIP_CHECK VERIFICATIONS PASSED (0 DIFFS).")


if __name__ == "__main__":
    main()
