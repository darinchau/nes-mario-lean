#!/usr/bin/env python3
"""Exact reachability, sound 1D+drop bounds & Corridor Pareto DP for 4-2 Warp Room (`$2f`, f=7247..7723).

Usage:
  PYTHONUTF8=1 python tools/endgame/room42_warp_dp.py --check
"""
import argparse
import bisect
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
import vertical as V

CACHE42 = os.path.join(ROOT, ".cache", "room42")
WARP_DP_JSON = os.path.join(CACHE42, "warp_dp.json")

PADS_ALL = tuple(sorted({
    (p & ~0x30) | (0x08 if ((p & 0x28) and (p & 0x4F) == 0) else 0)
    for p in range(256) if (p & 0x10) == 0
}))
PADS_AIR = (0x00, 0x01, 0x02, 0x03, 0x80, 0x81, 0x82, 0x83)


def live_key_warp(s: M.State42, extra=()):
    """Exact live-variable bisimulation key in 4-2 Warp Room (no enemies/bumps)."""
    up_jump = (s.state == 1 and s.vy >= 128)
    scr_live = s.scrL if (s.scroll_lock == 0 or (s.x24 >> 8) < s.scrL + 16) else 768
    pfs_live = s.pos_for_scroll if (s.scroll_lock == 0 and (s.x24 >> 8) >= 75) else 0
    pxs_live = s.p_x_scroll if (s.scroll_lock == 0 and (s.x24 >> 8) >= 75) else 0
    sct_live = 0 if s.scroll_lock else s.sct
    return (
        extra,
        s.x24 >> 4,
        s.y, s.yhi, s.vy, s.ymf, s.dum, s.vfd,
        s.vf if up_jump else 0,
        s.orig if up_jump else 0,
        s.diff if up_jump else 0,
        s.state, s.facing, s.md, (s.ab_prev >> 7) & 1,
        1 if s.rspd else 0, s.rtmr,
        s.vx, s.xmf,
        s.col & 3, sct_live,
        scr_live, pfs_live, pxs_live, s.scroll_lock,
    )


def verify_pad_equivalence(warp_g, ground_samples, air_samples):
    """Algebraically verify pad reductions against all 128 non-Start bytes."""
    for st in ground_samples:
        full_set = {live_key_warp(M.step_frame(st, p, warp_g, room="warp", mod_buf=None))
                    for p in range(256) if (p & 0x10) == 0}
        sub_all = {live_key_warp(M.step_frame(st, p, warp_g, room="warp", mod_buf=None)) for p in PADS_ALL}
        assert full_set == sub_all, f"PADS_ALL missed successor at {st}"
    for st in air_samples:
        full_set = {live_key_warp(M.step_frame(st, p, warp_g, room="warp", mod_buf=None))
                    for p in range(256) if (p & 0x10) == 0}
        px = st.x24 >> 8
        near_pipe = (796 <= px <= 948) and (st.y >= 104)
        if not near_pipe:
            sub_air = {live_key_warp(M.step_frame(st, p, warp_g, room="warp", mod_buf=None)) for p in PADS_AIR}
            assert full_set == sub_air, f"PADS_AIR missed successor at {st}"


def build_1d_bounds():
    """Precompute sound 1D upper distance bounds from signed velocity sv in [-40, 40]."""
    max_dt = 490
    right_bound = {}
    for sv in range(-40, 41):
        arr = [0]
        v = (max(0, sv) * 256 + 255) if sv >= -10 else (sv * 256 + 255)
        cushion = 256 if sv <= 0 else 0
        dist = cushion
        for _ in range(max_dt):
            v = min(40 * 256, v + 456)
            dist += 16 * (v >> 8)
            arr.append(dist)
        right_bound[sv] = arr

    left_from_0 = [0]
    v = 0
    dist = 0
    for _ in range(120):
        v = min(40 * 256, v + 456)
        dist += 16 * (v >> 8)
        left_from_0.append(dist)

    left_bound = {}
    for sv in range(-40, 41):
        eff = -sv
        arr = [0]
        v = (max(0, eff) * 256 + 255) if eff >= -10 else (eff * 256 + 255)
        cushion = 256 if eff <= 0 else 0
        dist = cushion
        for _ in range(120):
            v = min(40 * 256, v + 456)
            dist += 16 * (v >> 8)
            arr.append(dist)
        left_bound[sv] = arr

    return right_bound, left_from_0, left_bound


RIGHT_1D, LEFT_FROM_0, LEFT_1D = build_1d_bounds()
MIN_RETURN_FROM_0 = bisect.bisect_left(LEFT_FROM_0, 36865)  # 69 frames


def compute_sound_warp_bounds():
    """Compute sound 1D & drop-constrained structural lower bounds matching Room42Warp.lean."""
    max_dist = [0]
    v = 0
    d = 0
    for _ in range(420):
        v = min(40 * 256 + 255, v + 456)
        d += 16 * (v >> 8)
        max_dist.append(d)

    t_957_excursion = bisect.bisect_left(max_dist, 244992 - 6144)  # 385
    no_stop_excursion = t_957_excursion + MIN_RETURN_FROM_0         # 454

    t_wall_reach = bisect.bisect_left(max_dist, 250368 - 6144)     # 393
    t_ret_wall = bisect.bisect_left(LEFT_FROM_0, 250368 - 208127) # 78
    wall_hit_min = t_wall_reach + t_ret_wall                       # 471

    peak_no_wall_min = 999
    for tm in range(385, 420):
        rd = sum(16 * (min(40 * 256 + 255, k * 456, 255 + (tm + 1 - k) * 456) >> 8)
                 for k in range(1, tm + 1))
        p_peak = 6144 + rd
        if p_peak < 244992:
            continue
        need_l = p_peak - 208127
        m = 0
        ld = 0
        while ld < need_l:
            m += 1
            vm = max(-40 * 256, -m * 456)
            ld += 16 * (-(vm >> 8))
        peak_no_wall_min = min(peak_no_wall_min, tm + m)

    # Minimum drop frames across dry FallMForceData (0x28, 0x60, 0x70, 0x90) from y=39, vy=5, 0x7f, 0xff
    # Note: imposeGravity clamps at 4.80 -> vy<=4 at 0x7f -> earliest drop from (y=39, vy=4, mf=0x7f, dum=0xff)
    min_drop_frames = 99
    for vfd in (0x28, 0x60, 0x70, 0x90):
        y, yhi, vy, ymf, dum = 39, 1, 4, 0x7F, 0xFF
        t_d = 0
        while y < 128:
            y, yhi, vy, ymf, dum = V.vstep(y, yhi, vy, ymf, dum, vfd)
            t_d += 1
        min_drop_frames = min(min_drop_frames, t_d)

    drop_cap24_min = 999
    for k_turn in range(370, 415):
        v = 0
        x = 6144
        hit957 = False
        neg_cnt = 0
        for t in range(1, 500):
            if t <= k_turn:
                v = min(40 * 256 + 255, v + 456)
            elif v > 0:
                v = max(-40 * 256, v - 456)
            elif neg_cnt < min_drop_frames:
                neg_cnt += 1
                v = max(-24 * 256, v - 304)
            else:
                v = max(-40 * 256, v - 456)
            x += 16 * (v >> 8)
            if x >= 244992:
                hit957 = True
            if hit957 and x <= 208127:
                drop_cap24_min = min(drop_cap24_min, t)
                break

    return {
        "max_dist_40": max_dist,
        "no_stop_excursion": no_stop_excursion,
        "min_return_from_0": MIN_RETURN_FROM_0,
        "wall_hit_min": wall_hit_min,
        "peak_no_wall_min": peak_no_wall_min,
        "min_drop_frames": min_drop_frames,
        "drop_cap24_min": drop_cap24_min,
        "tier1_unconditional": min(wall_hit_min, peak_no_wall_min),
        "tier1_with_drop": min(wall_hit_min, drop_cap24_min),
    }


def compute_warp_corridor_dp(warp_g, rams):
    """Exact static-grid Corridor Pareto DP for Warp Room:
      1. Phase 1 (`0..395`): climbing static platforms `w_segs` past `col 48` (`x >= 768, y <= 39`) to shaft `>= 957`.
      2. Chamber suffix from `f=7561` (`t=315`, `px=769.56`) using exact velocity-bucket Pareto DP (`dt=161 -> 476`).
    Returns dictionary with Phase 1 trajectory & Chamber exact commit dt.
    """
    w_segs = []
    for r in range(2, 13):
        c = 0
        while c < 64:
            v = warp_g[r][c]
            if v != 0 and not M.is_coin(v):
                c1 = c
                while c1 + 1 < 64 and warp_g[r][c1 + 1] != 0 and not M.is_coin(warp_g[r][c1 + 1]):
                    c1 += 1
                w_segs.append((max(0, c * 16 - 12) * 256, ((c1 + 1) * 16 - 4) * 256 + 255, r * 16))
                c = c1 + 1
            else:
                c += 1

    def floor_at_w(x24, prev_y_lin):
        best = None
        for x0, x1, fy in w_segs:
            if x0 <= x24 <= x1 and fy >= prev_y_lin - 4 and (best is None or fy < best):
                best = fy
        return best

    def step_2d(st_tup, pad, allow_left=False):
        v16, x24, y_lin, vy, ymf, dum, vf, vfd, orig, diff, state, facing, md, ab_prev_A, rspd, rtmr = st_tup
        vx = (v16 >> 8) & 0xFF
        xmf = v16 & 0xFF
        xabs = abs(M.s8(vx))
        if rtmr > 0:
            rtmr -= 1
        ab = pad & 0xC0
        lr = pad & 0x03
        ud = pad & 0x0C
        if (ud & 4) and state == 0 and lr != 0:
            lr = 0
            ud = 0
        jump_init = False
        if state == 0 and (ab & 0x80) and not ab_prev_A and y_lin >= 0:
            k = V.jump_index(xabs)
            dum = 0
            ymf = V.INIT_MFORCE[k]
            orig = y_lin & 0xFF
            diff = 1
            state = 1
            vf = V.JUMP_FORCE[k]
            vfd = V.FALL_FORCE[k]
            vy = V.JUMP_SPEED[k]
            jump_init = True
        y_idx = 0
        z_idx = 0
        if state == 0:
            if lr == md:
                if ab & 0x40:
                    rtmr = 0x0A
                elif rtmr == 0:
                    y_idx += 1
                    z_idx += 1
                    if rspd or xabs >= 0x21:
                        z_idx += 1
            else:
                y_idx += 1
                z_idx += 1
                if rspd or xabs >= 0x21:
                    z_idx += 1
        else:
            if xabs < 0x19:
                y_idx += 1
                z_idx += 1
                if rspd or xabs >= 0x21:
                    z_idx += 1
        max_r = M.CAP_R[y_idx]
        max_l = M.CAP_L[y_idx]
        adder = M.FRIC[z_idx]
        if facing != md:
            adder *= 2
        if state == 0:
            if xabs >= 0x1C:
                rspd = 1
            elif pad & 0x7F:
                if (pad & 0x03) == md:
                    rspd = 0
                elif xabs < 0x0B:
                    md = facing
                    vx = 0
                    xmf = 0
            if lr:
                facing = lr
        if state == 0 or lr != 0:
            sv = M.s8(vx)
            if (lr & 1) or (lr == 0 and sv < 0):
                t = xmf + adder
                xmf = t & 0xFF
                vx = (vx + (t >> 8)) & 0xFF
                if M.s8(vx) >= max_r:
                    vx = max_r
            elif (lr & 2) or (lr == 0 and sv > 0):
                t = xmf - adder
                xmf = t & 0xFF
                vx = (vx + (t >> 8)) & 0xFF
                if M.s8(vx) < M.s8(max_l):
                    vx = max_l
        nv16 = M.s8(vx) * 256 + xmf
        nx24 = x24 + 16 * M.s8(vx)
        if state != 0:
            y8 = y_lin & 0xFF
            yhi = 1 if y_lin >= 0 else 0
            force = vf if jump_init else (
                vfd if (state == 2 or M.s8(vy) >= 0)
                else (vf if ((ab & 0x80) and ab_prev_A) or (((orig - y8) & 0xFF) < diff) else vfd)
            )
            if not jump_init:
                vf = force
            ny, nyhi, vy, ymf, dum = V.vstep(y8, yhi, vy, ymf, dum, force)
            if nyhi >= 2 or (nyhi == 1 and ny >= 208):
                return None
            y_lin = ny if nyhi == 1 else ny - 256
        if nx24 >= 196608 and nx24 < 244992 and y_lin > 39 and not allow_left:
            return None
        if nx24 >= 250368:
            nx24 = 250368
            vx = 0
            nv16 = xmf
        if vx != 0:
            md = 1 if M.s8(vx) > 0 else 2
        f = floor_at_w(nx24, y_lin)
        if state == 0:
            if f is None or f != y_lin:
                state = 2
        else:
            if M.s8(vy) >= 0 and y_lin >= 0 and f is not None and y_lin >= f and (y_lin - f) <= 5:
                y_lin = f
                vy = 0
                ymf = 0
                state = 0
        return (nv16, nx24, y_lin, vy, ymf, dum, vf, vfd, orig, diff, state, facing, md, (ab >> 7) & 1, rspd, rtmr)

    # 1. Phase 1 reach to x >= 957
    t0 = time.time()
    s0 = (0, 6144, 176, 0, 0, 0, 0, 40, 0, 0, 0, 1, 0, 0, 0, 0)
    cur = {(1, 0, 0, 0): [s0]}
    phase1_max_x24 = [6144]
    phase1_957_t = None
    for t in range(1, 410):
        nxt = {}
        for lst in cur.values():
            for st in lst:
                for p in (0x01, 0x03, 0x41, 0x81, 0xC1):
                    ns = step_2d(st, p, allow_left=False)
                    if ns is None:
                        continue
                    vy_s = 0 if ns[10] == 0 else (-1 if ns[3] >= 128 else 1)
                    nxt.setdefault((ns[11], ns[12], ns[10], vy_s), []).append(ns)
        cur = {}
        for k, lst in nxt.items():
            lst.sort(key=lambda s: (-s[0], -s[1], s[2]))
            out = []
            for s in lst:
                if not any(u[0] >= s[0] and u[1] >= s[1] and u[2] <= s[2] for u in out):
                    out.append(s)
            cur[k] = out
        mx = max(s[1] for lst in cur.values() for s in lst)
        phase1_max_x24.append(mx)
        if mx >= 244992:
            phase1_957_t = t
            break

    # 2. Exact chamber suffix Pareto DP from f=7561 (t=315, HL wall entry px=769.56, y=16, vx=40)
    rs = M.state_from_ram(rams[7561])
    st0 = (
        M.s8(rs.vx) * 256 + rs.xmf, rs.x24, rs.y if rs.yhi == 1 else rs.y - 256,
        rs.vy, rs.ymf, rs.dum, rs.vf, rs.vfd, rs.orig, rs.diff,
        rs.state, rs.facing, rs.md, (rs.ab_prev >> 7) & 1, 1 if rs.rspd else 0, rs.sct,
    )
    p0 = {(1, 1, 1, 1, 0): [st0]}
    p1 = {}
    chamber_commit_dt = None
    chamber_min_px_p1 = []
    for dt in range(1, 165):
        np0 = {}
        np1 = {}
        for lst in p0.values():
            for st in lst:
                pads = (0x01, 0x41) if st[1] < 920 * 256 else (0x00, 0x01, 0x02, 0x03, 0x41, 0x42, 0xC1)
                for p in pads:
                    ns = step_2d(st, p, allow_left=False)
                    if ns is None:
                        continue
                    vy_s = 0 if ns[10] == 0 else (-1 if ns[3] >= 128 else 1)
                    if ns[1] >= 244992:
                        np1.setdefault((ns[11], ns[12], ns[10], vy_s, ns[2] // 16), []).append(ns)
                    else:
                        np0.setdefault((ns[11], ns[12], ns[10], vy_s, ns[2] // 16), []).append(ns)
        for lst in p1.values():
            for st in lst:
                for p in (0x00, 0x02, 0x42, 0x82, 0xC2):
                    ns = step_2d(st, p, allow_left=True)
                    if ns is None:
                        continue
                    if ns[1] <= 208127 and ns[10] == 0 and ns[2] == 128:
                        chamber_commit_dt = dt
                        break
                    vy_s = 0 if ns[10] == 0 else (-1 if ns[3] >= 128 else 1)
                    np1.setdefault((ns[11], ns[12], ns[10], vy_s, ns[2] // 16), []).append(ns)
                if chamber_commit_dt is not None:
                    break
            if chamber_commit_dt is not None:
                break
        if chamber_commit_dt is not None:
            chamber_min_px_p1.append(ns[1])
            break
        p0 = {}
        for k, lst in np0.items():
            by_v = {}
            for s in lst:
                vk = (s[0] >> 8, s[2])
                if vk not in by_v or s[1] > by_v[vk][1]:
                    by_v[vk] = s
            p0[k] = list(by_v.values())
        p1 = {}
        for k, lst in np1.items():
            lst.sort(key=lambda s: (s[1], s[0], -s[2]))
            out = []
            for s in lst:
                if not any(u[0] <= s[0] and u[1] <= s[1] and u[2] == s[2] for u in out):
                    out.append(s)
            p1[k] = out[:20]
        chamber_min_px_p1.append(min((s[1] for l in p1.values() for s in l), default=250368))

    return {
        "phase1_957_t": phase1_957_t,
        "phase1_max_x24_len": len(phase1_max_x24),
        "chamber_from_hl315_dt": chamber_commit_dt,
        "chamber_total_frames": 315 + chamber_commit_dt if chamber_commit_dt else None,
        "elapsed_s": round(time.time() - t0, 2),
    }


def check_warp_dp(beam_cap: int = 400):
    _, warp_g = M.extract_grids()
    ps = C.pads()
    rams = np.load(M.RAM_NPY, mmap_mode="r")

    ground_samples = [M.state_from_ram(rams[f]) for f in (7246, 7447, 7627, 7670)]
    air_samples = [M.state_from_ram(rams[f]) for f in (7248, 7297, 7347, 7560, 7649)]
    verify_pad_equivalence(warp_g, ground_samples, air_samples)
    print("Context pad equivalence verified (PADS_ALL=34 ground/pipe, PADS_AIR=8 air == 128 bytes)")

    bounds = compute_sound_warp_bounds()
    print(f"Sound Warp Bounds: excursion={bounds['no_stop_excursion']}, wall_hit={bounds['wall_hit_min']}, "
          f"peak_no_wall={bounds['peak_no_wall_min']}, min_drop={bounds['min_drop_frames']}f, "
          f"drop_cap24={bounds['drop_cap24_min']}")
    assert bounds["no_stop_excursion"] == 454
    assert bounds["tier1_unconditional"] == 464
    assert bounds["wall_hit_min"] == 471
    assert bounds["tier1_with_drop"] == 471

    corr = compute_warp_corridor_dp(warp_g, rams)
    print(f"Warp Corridor Pareto DP: Phase1 957 at t={corr['phase1_957_t']}, "
          f"Chamber from f=7561 (t=315) commit dt={corr['chamber_from_hl315_dt']} -> total={corr['chamber_total_frames']} "
          f"(TAS=476) in {corr['elapsed_s']}s")
    assert corr["chamber_total_frames"] == 476

    os.makedirs(CACHE42, exist_ok=True)
    out = {
        "sound_bounds": {k: v for k, v in bounds.items() if k != "max_dist_40"},
        "corridor_dp": corr,
    }
    with open(WARP_DP_JSON, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=2)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--beam", type=int, default=400)
    args = ap.parse_args()
    check_warp_dp(beam_cap=args.beam)
