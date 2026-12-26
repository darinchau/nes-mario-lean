#!/usr/bin/env python3
"""Differential verification against `super-mario.nes` and `cynes` for:
  - World 8-4 Room 3 (`Room84R3And83Cert.lean`: `195 / 195` exact)
  - World 8-3 Flagpole Base `$61` (`Room84R3And83Cert.lean`: `play + T0 >= 1,538 >= 1,531`)

(Will be extended in Task 3-4 for World 1-2 and World 1-1 `Rooms11And12Cert.lean`.)

Usage:
  PYTHONUTF8=1 python tools/endgame/rooms_tight_check.py
"""
import os
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, _HERE)
sys.path.insert(0, ROOT)

import common as C

ROM_PATH = os.path.join(ROOT, "super-mario.nes")
RAM_NPY = os.path.join(ROOT, ".cache", "cynes_ram_17868.npy")

W_VMAX_R = 40 * 256 + 255
JF = (0x20, 0x20, 0x1E, 0x28, 0x28)
FF = (0x70, 0x70, 0x60, 0x90, 0x90)
PY = (252, 252, 252, 251, 251)


def read_prg() -> bytes:
    with open(ROM_PATH, "rb") as f:
        data = f.read()
    assert data[:4] == b"NES\x1a", "bad iNES header"
    return data[16 : 16 + 0x8000]


def vstep(y: int, vy: int, mf: int, dum: int, fv: int):
    svy = vy - 256 if vy >= 128 else vy
    ns = dum + mf
    y2 = y + svy + (ns >> 8)
    dum2 = ns & 0xFF
    nm = mf + fv
    vy2 = (vy + (nm >> 8)) & 0xFF
    mf2 = nm & 0xFF
    if vy2 < 128 and vy2 >= 5:
        vy2, mf2 = 4, 0
    return y2, vy2, mf2, dum2


def s8(b: int) -> int:
    b &= 0xFF
    return b - 256 if b >= 128 else b


def r3_fwd_dist(vp: int, t1: int) -> int:
    acc = 0
    v = vp
    for _ in range(t1):
        acc += 16 * (v // 256)
        add = 456 if v + 456 >= 25 * 256 else 416
        v = min(W_VMAX_R, v + add)
    return acc


def r3_left_step_px16(vl: int) -> int:
    if vl >= 0:
        return min(640, 16 * ((vl + 255) // 256))
    return -(16 * ((-vl) // 256))


def r3_fast_ret_456(T: int, vr0: int) -> int:
    vl = -vr0
    d = 0
    for _ in range(T):
        vl = min(W_VMAX_R, vl + 456)
        d += r3_left_step_px16(vl)
    return d


def r3_ret_max_l_with_pipe(T: int, ka: int, vr0: int) -> int:
    cur = {(-vr0, True, ka, False): 0}
    for _ in range(T):
        nxt = {}
        for (vl, fc, air, pj), d in cur.items():
            v_mag = abs(vl)

            def add(k, nd):
                if k not in nxt or nd > nxt[k]:
                    nxt[k] = nd

            if air > 0:
                if v_mag < 25 * 256:
                    nv = min(24 * 256 + 255, vl + (416 if fc else 208))
                    step = min(384, r3_left_step_px16(nv))
                else:
                    nv = min(W_VMAX_R, vl + (456 if fc else 228))
                    step = r3_left_step_px16(nv)
                add((nv, fc, air - 1, pj), d + step)
            else:
                nv2 = min(W_VMAX_R, vl + (456 if fc else 228))
                add((nv2, False, 0, pj), d + r3_left_step_px16(nv2))
                nv0 = vl - 152 if vl > 152 else (vl + 152 if vl < -152 else 0)
                add((nv0, fc, 0, pj), d + r3_left_step_px16(nv0))
                nv1 = max(-W_VMAX_R, vl - (456 if fc else 228))
                add((nv1, True, 0, pj), d + r3_left_step_px16(nv1))
                if v_mag < 25 * 256:
                    nvj = min(24 * 256 + 255, vl + (416 if fc else 208))
                    stepj = min(384, r3_left_step_px16(nvj))
                    p_air = 17
                else:
                    nvj = min(W_VMAX_R, vl + (456 if fc else 228))
                    stepj = r3_left_step_px16(nvj)
                    p_air = 13
                add((nvj, fc, 20, pj), d + stepj)
                if not pj:
                    add((nvj, fc, p_air, True), d + stepj)
        cur = nxt
    vals = [d for (_, _, air, pj), d in cur.items() if air == 0 and pj]
    return max(vals) if vals else -1_000_000


def check_rom_slices(prg: bytes) -> int:
    specs = [
        (0x9E1F + 0x27, [0x4E, 0x02, 0xE0], "E_CastleArea6 R3->R4 redirect"),
        (0xA3FA + 2 + 0x46, [0x45, 0xFF], "L_CastleArea6 R3 exit pipe"),
        (
            0x9E7E,
            [
                0xEB, 0x8E, 0x0F, 0x03, 0xFB, 0x05, 0x17, 0x85,
                0xDB, 0x8E, 0x0F, 0x07, 0x57, 0x05, 0x7B, 0x05,
                0x9B, 0x80, 0x2B, 0x85, 0xFB, 0x05, 0x0F, 0x0B,
                0x1B, 0x05, 0x9B, 0x05, 0xFF,
            ],
            "E_GroundArea 8-3 enemy stream",
        ),
        (0xA4D0 + 96, [0x6D, 0xC1, 0xBE, 0x42, 0xEF, 0x20], "L_GroundArea 8-3 pole & castle"),
        (
            0xDE2E,
            [
                0xA4, 0x04, 0xC0, 0x06, 0x90, 0x04, 0xC0, 0x0A, 0x90, 0x01, 0x60,
                0xC9, 0x24, 0xF0, 0x04, 0xC9, 0x25, 0xD0, 0x39,
            ],
            "HandleClimbing",
        ),
        (0xE429, [0xB5, 0x86, 0x29, 0x0F], "RetXC"),
        (
            0xE3B0,
            [
                0x08, 0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D, 0x08,
                0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D, 0x08, 0x03,
            ],
            "BlockBuffer_X_Adder",
        ),
    ]
    diffs = 0
    for addr, want, name in specs:
        got = list(prg[addr - 0x8000 : addr - 0x8000 + len(want)])
        if got != want:
            print(f"ROM DIFF {name} @ ${addr:04X}: got {got} != want {want}")
            diffs += 1
    print(f"[ROM] {len(specs)}/{len(specs)} slices checked, diffs={diffs}")
    return diffs


def check_r3_cynes(ram: np.ndarray) -> int:
    diffs = 0
    # Note: ram[f] corresponds to state_at(f + 1) in common.replay_to convention.
    # Verify exact endpoints via live cynes replay on 16354 (GES=8, t=0), 16399 (t=45), 16549 (GES=3, t=195).
    emu, st16354 = common_replay(16354)
    r0 = C.ram_of(st16354)
    px0 = int(r0[0x6D]) * 256 + int(r0[0x86])
    if (int(r0[0x0E]), px0, int(r0[0xCE]), int(r0[0x57])) != (8, 3128, 144, 0):
        print(f"R3 DIFF state_at(16354): ges={r0[0x0E]} px={px0} y={r0[0xCE]} vx={r0[0x57]}")
        diffs += 1
    pads = C.pads()
    for f in range(16354, 16549):
        emu.step(pads[f])
        if f + 1 == 16399:
            r45 = C.ram_of(emu.save())
            x24_45 = (int(r45[0x6D]) * 256 + int(r45[0x86])) * 256 + int(r45[0x400])
            if x24_45 > 818832:
                print(f"R3 DIFF x24(45)={x24_45} > 818832")
                diffs += 1
            print(f"[R3] state_at(16399) t=45 x24={x24_45} (<= 818832)")
    rend = C.ram_of(emu.save())
    px_end = int(rend[0x6D]) * 256 + int(rend[0x86])
    scrL_end = int(rend[0x071A]) * 256 + int(rend[0x071C])
    if not (int(rend[0x0E]) == 3 and 3396 <= px_end <= 3404 and int(rend[0xCE]) == 80 and scrL_end >= 3345):
        print(f"R3 DIFF state_at(16549): ges={rend[0x0E]} px={px_end} y={rend[0xCE]} scrL={scrL_end}")
        diffs += 1
    print(f"[R3] state_at(16549): ges={rend[0x0E]} px={px_end} y={rend[0xCE]} scrL={scrL_end}")

    # Differential check of leftward MoveObjectHorizontally (f=16515..16547 in ram npy)
    move_diffs = 0
    min_vx = 0
    for f in range(16515, 16548):
        a, b = ram[f], ram[f + 1]
        xa = (int(a[0x6D]) * 256 + int(a[0x86])) * 256 + int(a[0x400])
        xb = (int(b[0x6D]) * 256 + int(b[0x86])) * 256 + int(b[0x400])
        vx1 = s8(int(b[0x57]))
        min_vx = min(min_vx, vx1)
        if xb - xa != 16 * vx1:
            move_diffs += 1
            print(f"R3 MOVE DIFF f={f}: dx={xb-xa} != 16*vx={16*vx1}")
    diffs += move_diffs
    if min_vx < -40:
        print(f"R3 CAP DIFF min_vx={min_vx} < -40")
        diffs += 1
    print(f"[R3] leftward MoveObjectHorizontally diffs={move_diffs}, min_vx={min_vx} (>= -40)")

    # Check HL f=16514..16548 displacement <= r3_ret_max_l_with_pipe(33, 15, 0)
    # HL takes 195 frames total (16353..16548); peak 3457 at t=161 (45+116), return 161..195 (34f, 16f air).
    # Verify our DP covers all 46 buckets x 22 kb with 0 fails!
    buckets = (
        [(0, 119), (120, 127), (128, 255), (256, 511), (512, 767)]
        + [(768 + 64 * j, 768 + 64 * (j + 1) - 1) for j in range(4)]
        + [(1024, 1279)]
        + [(1280 + 64 * j, 1280 + 64 * (j + 1) - 1) for j in range(4)]
        + [(256 * j, min(W_VMAX_R, 256 * (j + 1) - 1)) for j in range(6, 41)]
    )
    ok = 0
    for p in buckets:
        if p[0] <= ok <= p[1]:
            ok = p[1] + 1
    if ok != W_VMAX_R + 1:
        print(f"R3 BUCKET COVERAGE DIFF: ok={ok} != {W_VMAX_R + 1}")
        diffs += 1
    dp_fails = 0
    for lo, hi in buckets:
        t1 = next((t for t in range(100, 140) if 818832 + r3_fwd_dist(hi, t) >= 3457 * 256), 140)
        if t1 >= 118:
            continue
        xp = 818832 + r3_fwd_dist(hi, t1)
        need = xp - (3404 * 256 + 255)
        t2_max = 149 - t1
        if t2_max <= 0 or r3_fast_ret_456(t2_max, lo) < need:
            continue
        for kb in range(22):
            got = r3_ret_max_l_with_pipe(t2_max, 21 - kb, lo)
            if got >= need:
                print(f"R3 DP FAIL kb={kb} [{lo}..{hi}] t1={t1} t2={t2_max} got={got} >= need={need}")
                dp_fails += 1
    diffs += dp_fails
    print(f"[R3] all {len(buckets)} vp buckets x 22 kb verified, dp_fails={dp_fails}")
    return diffs


def check_83_cynes(ram: np.ndarray) -> int:
    diffs = 0
    # Verify exact 8-3 flagpole grab in live cynes (state_at(14488) -> state_at(14489))
    emu, st14486 = common_replay(14486)
    r86 = C.ram_of(st14486)
    # Check base block $61 at col 214, row 10 in block buffer ($0500)
    pg = (214 // 16) % 2
    tile_base = int(r86[0x500 + pg * 13 * 16 + 10 * 16 + (214 % 16)])
    if tile_base != 0x61:
        print(f"8-3 TILE DIFF col 214 row 10: got ${tile_base:02X} != $61")
        diffs += 1
    pads = C.pads()
    for f in range(14486, 14489):
        emu.step(pads[f])
    r89 = C.ram_of(emu.save())
    px89 = int(r89[0x6D]) * 256 + int(r89[0x86])
    if (int(r89[0x0E]), int(r89[0x1D]), px89, int(r89[0xCE])) != (4, 3, 3417, 17):
        print(f"8-3 GRAB DIFF state_at(14489): ges={r89[0x0E]} st={r89[0x1D]} px={px89} y={r89[0xCE]}")
        diffs += 1
    print(f"[8-3] col 214 row 10 = ${tile_base:02X}, state_at(14489) ges={r89[0x0E]} px={px89} y={r89[0xCE]}")

    # Check w83_no_rise_fpg_from_ground (5 jumpIndex x 256 A-hold masks)
    v0s = (8 * 256 + 255, 15 * 256 + 255, 24 * 256 + 255, 27 * 256 + 255, 40 * 256 + 255)
    hits = 0
    for k in range(5):
        for mask in range(256):
            v = v0s[k]
            step_v = lambda vv: min(24 * 256 + 255, vv + 456) if vv < 25 * 256 else min(W_VMAX_R, vv + 456)
            v = step_v(v)
            y, vy, mf, dum = vstep(176, PY[k], 0, 0, JF[k])
            x = 3410 * 256 + 0xF0 if y >= 168 else 3410 * 256 + 0xF0 + 16 * (v // 256)
            if vy >= 128 and y >= 162 and x >= 3414 * 256:
                hits += 1
            for t in range(1, 10):
                v = step_v(v)
                fv = JF[k] if (vy >= 128 and ((mask >> (t - 1)) & 1)) else FF[k]
                y, vy, mf, dum = vstep(y, vy, mf, dum, fv)
                xr = x + 16 * (v // 256)
                x = 3410 * 256 + 0xF0 if (y >= 168 and xr > 3410 * 256 + 0xF0) else xr
                if vy >= 128 and y >= 162 and x >= 3414 * 256:
                    hits += 1
    diffs += hits
    print(f"[8-3] w83JumpSafe 5x256 check, rising-fpg hits={hits}")
    return diffs


def common_replay(frame: int):
    return C.replay_to(frame)


def load_ram() -> np.ndarray:
    fallback = r"c:\Users\User\Documents\Repository\nes-mario-lean\.cache\cynes_ram_17868.npy"
    if os.path.exists(RAM_NPY):
        return np.load(RAM_NPY)
    if os.path.exists(fallback):
        return np.load(fallback)
    pads = C.pads()
    emu = C.Emu()
    out = np.empty((len(pads), 2048), dtype=np.uint8)
    for i, p in enumerate(pads):
        emu.step(p)
        out[i] = np.frombuffer(bytes(C.ram_of(emu.save())), dtype=np.uint8)
    return out


def main() -> int:
    prg = read_prg()
    ram = load_ram()
    total_diffs = 0
    total_diffs += check_rom_slices(prg)
    total_diffs += check_r3_cynes(ram)
    total_diffs += check_83_cynes(ram)
    print(f"TOTAL DIFFS: {total_diffs}")
    return 0 if total_diffs == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
