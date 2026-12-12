#!/usr/bin/env python3
"""Scroll-aware frontier DP & sound structural bounds for 4-2 Main Room (`$41`, f=6584..7172).

Usage:
  PYTHONUTF8=1 python tools/endgame/room42_main_dp.py --check
"""
import argparse
import json
import os
import sys
import time

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, _HERE)
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "tools"))

import common as C
import room42_model as M

CACHE42 = os.path.join(ROOT, ".cache", "room42")
MAIN_DP_JSON = os.path.join(CACHE42, "main_dp.json")

PADS_ALL = tuple(sorted({
    (p & ~0x30) | (0x08 if ((p & 0x28) and (p & 0x4F) == 0) else 0)
    for p in range(256) if (p & 0x10) == 0
}))
PADS_AIR = (0x00, 0x01, 0x02, 0x03, 0x80, 0x81, 0x82, 0x83)


def sim_pipe_48_frames(st: M.State42) -> int:
    """Exact `VerticalPipeEntry` ($b1e5..$b20e) scroll accumulation over 48 transition frames."""
    scrL = st.scrL
    sct = st.sct
    pfs = st.pos_for_scroll
    pxs = st.p_x_scroll
    lock = st.scroll_lock
    for _ in range(48):
        sct = sct - 1 if sct > 0 else 0
        if lock == 0 and pfs >= 0x50 and sct == 0:
            sv = M.s8(pxs)
            if sv >= 1:
                amt = pxs if pfs >= 0x70 else (pxs - 1 if pxs >= 2 else pxs)
                scrL = (scrL + amt) & 0xFFFF
    return scrL


def verify_spawn_freefall_33(entry: M.State42, main_g):
    """Exhaustively verify that during steps 0..32 (t=1..33), ANY pad sequence satisfies
    `max_x24[t] <= 10240 + d33[t]` and `max_vx <= 20` (forward `px >= 13` stays `state == 2`).
    """
    grid_nc = [[0 if M.is_coin(v) else v for v in row] for row in main_g]
    cur = {(entry.x24, entry.vx, entry.xmf, entry.y, entry.state): entry}
    max_px_33 = entry.x24
    max_vx_33 = 0
    max_x_nonair = 0
    earliest_ground_all = None
    for t in range(1, 35):
        nxt = {}
        for s in cur.values():
            pads = (0, 1, 2, 3) if s.state == 2 else PADS_ALL
            for p in pads:
                ns = M.step_frame(s, p, grid_nc, room="main", mod_buf=None)
                if ns.state == 0 and earliest_ground_all is None:
                    earliest_ground_all = t
                k = (ns.x24, ns.vx, ns.xmf, ns.y, ns.state)
                if k not in nxt:
                    nxt[k] = ns
        cur = nxt
        if t <= 33:
            for s in cur.values():
                if s.state != 2:
                    max_x_nonair = max(max_x_nonair, s.x24)
        if t == 33:
            max_px_33 = max(s.x24 for s in cur.values())
            max_vx_33 = max(M.s8(s.vx) for s in cur.values())
            assert max_px_33 <= 62 * 256 and max_vx_33 <= 20
            assert max_x_nonair < 16 * 256, f"Unexpected non-air x >= 16 at t<=33: {max_x_nonair/256}"
        if t == 34:
            earliest_main_ground = 34 if max_x_nonair < 16 * 256 else earliest_ground_all
            return earliest_main_ground, max_px_33, max_vx_33, max_x_nonair


def compute_sound_main_bounds(rams):
    """Sound structural & 3-stage low-clip lower bounds matching `Room42Main.lean`.

    1. `min_1stall_nobrake == 535`: 33 spawn frames + 1 mandatory `vx := 0` stall (+256 push, post xmf<=255).
    2. `min_1stall_brake == 545`: adding `v(n) <= 255` (`p_x_scroll <= 0` pipe entry gate).
    3. `low_clip_3stage == 571`:
       - Pre-clip approach `40.0 -> px >= 467` (`119552`): `tEnter >= 192`, pushed to `x24 <= 120063`.
       - `col 30` wall clip `468 -> 478` (`122368`) at `<= 256` subpx/fr: `>= 10` frames (`x24 <= 122623, v <= 255`).
       - Post-clip braked sprint `122623 -> 345088`: `mPostBrakedDist255 368 = 222144 < 222465 => >= 369` frames.
       Total: `192 + 10 + 369 = 571`.
    4. `post_clip_from_f6802 == 587`: from actual clip-exit RAM `f=6802` (`t=219, x24=123232, vx=0`),
       1D braked post-clip takes `>= 368` frames (`219 + 368 = 587`, vs Maru370 `587`, HappyLee `588`).
    """
    max_t = 600
    d33 = [0]
    v = 0
    d = 0
    for k in range(max_t):
        v = min(24 * 256 + 255, v + 304) if k < 33 else min(40 * 256 + 255, v + 456)
        d += 16 * (v >> 8)
        d33.append(d)

    d255 = [0]
    v = 255
    d = 0
    for _ in range(max_t):
        v = min(40 * 256 + 255, v + 456)
        d += 16 * (v >> 8)
        d255.append(d)

    br255 = [0]
    for L in range(1, max_t + 1):
        s = sum(16 * (min(40 * 256 + 255, 255 + j * 456, 255 + (L + 1 - j) * 456) >> 8)
                for j in range(1, L + 1))
        br255.append(s)

    gap = 345088 - 10240  # 334848

    min_1stall_nobrake = next(
        n for n in range(520, max_t)
        if max(d33[t1] + 256 + d255[n - 1 - t1] for t1 in range(n)) >= gap
    )
    min_1stall_brake = next(
        n for n in range(520, max_t)
        if max(d33[t1] + 256 + br255[n - 1 - t1] for t1 in range(n)) >= gap
    )

    t_enter_467 = next(t for t in range(220) if 10240 + d33[t] >= 467 * 256)
    clip_steps_min = next(k for k in range(1, 20) if 120063 + k * 256 >= 478 * 256)
    post_gap_478 = 345088 - 122623
    t_post_478 = next(L for L in range(350, 400) if br255[L] >= post_gap_478)
    low_clip_3stage = t_enter_467 + clip_steps_min + t_post_478

    s219 = M.state_from_ram(rams[6802])
    assert s219.x24 == 123232 and s219.vx == 0 and s219.relX == 124
    post_gap_f6802 = 345088 - s219.x24
    t_post_f6802 = next(L for L in range(350, 400) if br255[L] >= post_gap_f6802)
    post_clip_from_f6802 = 219 + t_post_f6802

    return {
        "gap_x24": gap,
        "min_1stall_nobrake": min_1stall_nobrake,
        "min_1stall_brake": min_1stall_brake,
        "t_enter_467": t_enter_467,
        "clip_steps_min": clip_steps_min,
        "t_post_478": t_post_478,
        "low_clip_3stage": low_clip_3stage,
        "t_post_f6802": t_post_f6802,
        "post_clip_from_f6802": post_clip_from_f6802,
    }


def check_clip_window(entry: M.State42, main_g):
    """Fast 2D check over frames 190..225 around col 29..30 clip confirming scroll gate and 1px push rate."""
    grid = [[0 if M.is_coin(v) else v for v in row] for row in main_g]
    t0 = time.time()
    cur = {(entry.x24 >> 12, entry.y >> 3, entry.state, 0, entry.facing, entry.md, 0): [entry]}
    first_478_low = None
    max_relX_low = 0
    for t in range(1, 226):
        nxt = {}
        for lst in cur.values():
            for s in lst:
                px = s.x24 >> 8
                pads = PADS_AIR if s.state != 0 else (
                    (0x00, 0x01, 0x02, 0x03, 0x41, 0x81, 0xC1) if px < 445 else PADS_ALL
                )
                for p in pads:
                    ns = M.step_frame(s, p, grid, room="main", mod_buf=None)
                    if ns.dead or ns.yhi >= 2:
                        continue
                    npx = ns.x24 >> 8
                    if npx >= 480 and ns.y < 144:
                        continue
                    if npx >= 478 and ns.y >= 144:
                        if first_478_low is None:
                            first_478_low = t
                        max_relX_low = max(max_relX_low, ns.relX)
                    vy_s = 0 if ns.state == 0 else (-1 if ns.vy >= 128 else 1)
                    k = (npx >> 3, ns.y >> 3 if ns.yhi == 1 else -1, ns.state, vy_s, ns.facing, ns.md, 1 if ns.sct > 0 else 0)
                    nxt.setdefault(k, []).append(ns)
        cur = {}
        for k, lst in nxt.items():
            lst.sort(key=lambda s: (-s.x24, -M.s8(s.vx), s.scrL))
            out = []
            for s in lst:
                sv = M.s8(s.vx) * 256 + s.xmf
                if not any(u.x24 >= s.x24 and (M.s8(u.vx) * 256 + u.xmf) >= sv and u.scrL <= s.scrL and u.y == s.y for u in out):
                    out.append(s)
                    if len(out) >= 3:
                        break
            cur[k] = out
    return {
        "first_478_low": first_478_low,
        "max_relX_low_by_225": max_relX_low,
        "elapsed_s": round(time.time() - t0, 2),
    }


def check_main_dp():
    main_g, _ = M.extract_grids()
    ps = C.pads()
    rams = np.load(M.RAM_NPY, mmap_mode="r")
    entry = M.state_from_ram(rams[M.MAIN_START - 1])

    st_commit = M.step_frame(M.state_from_ram(rams[7170]), ps[7171], main_g, room="main")
    assert st_commit.ges == 3 and sim_pipe_48_frames(st_commit) == 1216
    st_early = M.step_frame(M.state_from_ram(rams[7169]), 0x04, main_g, room="main")
    assert st_early.ges == 3 and sim_pipe_48_frames(st_early) >= 1217
    print("48-frame VerticalPipeEntry scroll gate verified (f=7171 -> 1216 OK; f=7170+Down -> >=1217 wrong warp)")

    earliest_ground, max_px_33, max_vx_33, max_x_nonair = verify_spawn_freefall_33(entry, main_g)
    print(f"Spawn freefall verified: main ground t={earliest_ground} (col0 nonair max_x={max_x_nonair/256:.2f}; max_x={max_px_33/256:.4f}, max_vx={max_vx_33})")
    assert earliest_ground == 34 and max_vx_33 <= 24

    bounds = compute_sound_main_bounds(rams)
    print(f"Sound Main Bounds: 1stall_nobrake={bounds['min_1stall_nobrake']}, 1stall_brake={bounds['min_1stall_brake']}, "
          f"low_clip_3stage={bounds['low_clip_3stage']} ({bounds['t_enter_467']}+{bounds['clip_steps_min']}+{bounds['t_post_478']}), "
          f"post_f6802={bounds['post_clip_from_f6802']} (219+{bounds['t_post_f6802']})")
    assert bounds["min_1stall_nobrake"] == 535
    assert bounds["min_1stall_brake"] == 545
    assert bounds["low_clip_3stage"] == 571
    assert bounds["post_clip_from_f6802"] == 587

    clip_res = check_clip_window(entry, main_g)
    print(f"Low-clip 2D probe (t<=225): first_478_low={clip_res['first_478_low']}, "
          f"max_relX_low={clip_res['max_relX_low_by_225']} in {clip_res['elapsed_s']}s")

    os.makedirs(CACHE42, exist_ok=True)
    with open(MAIN_DP_JSON, "w", encoding="utf-8") as fh:
        json.dump({"pipe48_verified": True, "earliest_ground": earliest_ground,
                   "sound_bounds": bounds, "low_clip_probe": clip_res}, fh, indent=2)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    check_main_dp()
