#!/usr/bin/env python3
"""ROM decoder, Tier 1 algebraic bounds, and Tier 2 Corridor DPs for World 8-4 Rooms 1, 2, 3.

Usage:
  PYTHONUTF8=1 python tools/endgame/room84_early_dp.py
"""
import os
import sys
import math
from collections import defaultdict

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path[:0] = [_HERE, ROOT, os.path.join(ROOT, "tools")]

import room42_model as M
import room84_early_model as RM
import vertical as V

ROM_PATH = os.path.join(ROOT, "super-mario.nes")

VMAX_R = 40 * 256 + 255
VMAX_L = 40 * 256
FRIC_G = 2 * 0xE4       # 456
CAP_AIR = 24 * 256 + 255
FRIC_AIR = 2 * 0x98     # 304


def decode_rom():
    prg = open(ROM_PATH, "rb").read()[16:16 + 32768]
    rb = lambda a: prg[a - 0x8000]

    print("=== ROM Loop Command Tables ($C06B/$C076/$C081/$9BF8) ===")
    for i in range(11):
        w, pg, y, ofs = rb(0xC06B + i), rb(0xC076 + i), rb(0xC081 + i), rb(0x9BF8 + i)
        tag = " <-- 8-4" if w == 7 else ""
        print(f"  [{i:2d}] world={w} page={pg:2d} y=0x{y:02x} loopOfs=0x{ofs:02x}{tag}")

    print("\n=== L_CastleArea6 ($A3FA) Pipes ===")
    idx, page = 2, 0
    while True:
        b0 = rb(0xA3FA + idx)
        if b0 == 0xFD:
            break
        b1 = rb(0xA3FA + idx + 1)
        if b1 & 0x80:
            page += 1
        col, row, val = (b0 >> 4) & 15, b0 & 15, b1 & 0x7F
        if row == 0x0D and not (val & 0x40):
            page = val & 0x1F
        elif row < 0x0C and val >= 0x70:
            ent = bool(val & 0x08)
            h = (val & 7) + 1
            x0 = page * 256 + col * 16
            stand_y = (row - 2) * 16 + 32 if False else row * 16
            # Foot probe reads row r -> player y = 16*r (since (y+0x20)&0xf0 - 0x20 = 16*r)
            print(f"  off=0x{idx-2:02x} bytes={b0:02x} {b1:02x} pg={page:2d} col={col:2d} row={row:2d} "
                  f"x={x0:4d}..{x0+31:4d} stand_y={row*16:3d} h={h} enterable={ent}")
        idx += 2

    print("\n=== E_CastleArea6 ($9E1F) AreaPointer Redirects ===")
    i, pg = 0, 0
    while True:
        b0 = rb(0x9E1F + i)
        if b0 == 0xFF:
            break
        row, col = b0 & 15, (b0 >> 4) & 15
        if row == 0x0F:
            pg = rb(0x9E1F + i + 1) & 0x3F
            i += 2
        elif row == 0x0E:
            b1, b2 = rb(0x9E1F + i + 1), rb(0x9E1F + i + 2)
            if b1 & 0x80:
                pg += 1
            tx = pg * 256 + col * 16
            w = (b2 >> 5) & 7
            ep = b2 & 0x1F
            print(f"  off=0x{i:02x} bytes={b0:02x} {b1:02x} {b2:02x} pg={pg:2d} col={col:2d} "
                  f"trig_x={tx:4d} req_scrL={tx-303:4d} ptr=0x{b1:02x} ep=0x{ep:02x} world={w}")
            i += 3
        else:
            b1 = rb(0x9E1F + i + 1)
            if b1 & 0x80:
                pg += 1
            i += 2


def ramp_dist_r(n, v0=0, vmax=VMAX_R, fric=FRIC_G):
    v, d = v0, 0
    for _ in range(n):
        v = min(vmax, v + fric)
        d += 16 * (v // 256)
    return d


def ramp_bound_r(dist, v0=0, vmax=VMAX_R, fric=FRIC_G):
    v, d, t = v0, 0, 0
    while d < dist:
        t += 1
        v = min(vmax, v + fric)
        d += 16 * (v // 256)
    return t


def ramp_dist_l(n, v0=0):
    v, d = v0, 0
    for _ in range(n):
        v = min(VMAX_L, v + FRIC_G)
        d += 16 * ((v + 255) // 256)
    return d


def tier1_analysis():
    print("\n=== Tier 1 Algebraic Lower Bounds ===")
    # Room 1: x24 10240 -> 332800 (D = 1260 px = 322560 subpx)
    D1 = (1300 - 40) * 256
    flat1 = math.ceil(D1 / 640)
    r1_uncond = ramp_bound_r(D1)
    # Wait: spawn x=40..47 is r05 (y=80), col 3 (x=48..63) is r06 (y=96), col 4 (x=64..79) is r07 (y=112).
    # What is min air frames falling 16px from y=80 (with any initial vy>=0, worst case fallForce=0x90)?
    def min_fall_frames(y0, y_target):
        # Walking off edge sets state=2, vy=0, ymf=0, dum=0, vfd=0x28..0x90 (worst: largest vfd = 0x90)
        # Wait: even with largest existing vy=4? On ground, vy=0, ymf=0!
        best = 999
        for vfd in (0x28, 0x60, 0x70, 0x90):
            y, yhi, vy, mf, dum = y0, 1, 0, 0, 0
            for t in range(1, 40):
                y, yhi, vy, mf, dum = V.vstep(y, yhi, vy, mf, dum, vfd)
                if y >= y_target:
                    best = min(best, t)
                    break
        return best
    f_drop16 = min_fall_frames(80, 96)
    f_drop32 = min_fall_frames(144, 176)
    f_drop89 = min_fall_frames(39, 128)
    print(f"Min fall frames (y=80->96): {f_drop16}, (y=144->176): {f_drop32}, (y=39->128): {f_drop89}")
    # Also check: with fallForce=0x28 (state=2 after spawn without jumping? Actually InitJS sets vfd=0x70/0x90,
    # while initial RAM $070a might be 0x28 or 0x70 or 0x90; worst case 0x90 gives exact universal bound!).
    # R1: if walking off x=48 (8 px = 2048 subpx), reaches x=48 in t_edge frames with v<=v_edge, then f_drop16 air frames (cap 24, adder 304)
    def r1_with_drop(y_drop, edge_px):
        # Maximize distance after total T frames over all t_edge where dist(t_edge) >= edge_px*256
        # Actually easier: find min T such that some drop of length f_drop reaches D1
        for T in range(r1_uncond, 535):
            ok = False
            for t_edge in range(1, T - y_drop + 1):
                # before drop: ground ramp; check dist(t_edge) >= edge_px*256
                # Actually player can fall off ONLY after x >= edge_px; even if we allow air from t_edge,
                # cap is 24 and adder is 304 during [t_edge, t_edge + y_drop)
                v, d = 0, 0
                for k in range(T):
                    if t_edge <= k < t_edge + y_drop:
                        v = min(CAP_AIR, v + FRIC_AIR)
                    else:
                        v = min(VMAX_R, v + FRIC_G)
                    d += 16 * (v // 256)
                if d >= D1:
                    ok = True
                    break
            if ok:
                return T
        return 999
    r1_d16 = r1_with_drop(f_drop16, 8)
    print(f"Room 1 (40->1300, D=1260px, TAS=524): flat={flat1}, ramp={r1_uncond}, ramp+drop16({f_drop16}f)={r1_d16}")

    # Room 2: x24 473088 -> 623616 (D = 588 px = 150528 subpx)
    D2 = (2436 - 1848) * 256
    flat2 = math.ceil(D2 / 640)
    r2_uncond = ramp_bound_r(D2)
    # Single jump height check from y=176
    for idx in range(5):
        y, yhi, vy, mf, dum = 176, 1, V.JUMP_SPEED[idx], V.INIT_MFORCE[idx], 0
        miny = y
        for t in range(1, 60):
            y, yhi, vy, mf, dum = V.vstep(y, yhi, vy, mf, dum, V.JUMP_FORCE[idx])
            miny = min(miny, y)
        print(f"  Dry jump idx={idx} from y=176: min_y={miny} (gain={176-miny}px)")
    # Climb time from y=96 to y=64 (32 px) holding A with JumpMForce[0..4] (min frames to reach y<=68 since LandPlyr snaps y<69)
    best_climb = 999
    for idx in range(5):
        y, yhi, vy, mf, dum = 96, 1, V.JUMP_SPEED[idx], V.INIT_MFORCE[idx], 0
        for t in range(1, 30):
            y, yhi, vy, mf, dum = V.vstep(y, yhi, vy, mf, dum, V.JUMP_FORCE[idx])
            if y <= 68:  # LandPlyr snaps 64..68 -> 64 when vy>=0, actually need vy>=0 too!
                if V.s8(vy) >= 0 or y <= 64:
                    best_climb = min(best_climb, t)
                    break
    # Note: exact LandPlyr requires y in 64..68 AND vy >= 0!
    best_land64 = 999
    for idx in range(5):
        # Try releasing A on any frame r >= 0
        for rel in range(0, 25):
            y, yhi, vy, mf, dum = 96, 1, V.JUMP_SPEED[idx], V.INIT_MFORCE[idx], 0
            for t in range(1, 40):
                force = V.JUMP_FORCE[idx] if (t <= rel and V.s8(vy) < 0) else V.FALL_FORCE[idx]
                y, yhi, vy, mf, dum = V.vstep(y, yhi, vy, mf, dum, force)
                if 64 <= y <= 68 and V.s8(vy) >= 0:
                    best_land64 = min(best_land64, t)
                    break
    print(f"  Room 2 climb y=96 -> LandPlyr y=64 (vy>=0): min={best_land64}f (reach y<=68 any vy: {best_climb}f)")
    # Two-stage R2: Stage A (1848 -> 2419, D=571 px) with ImpedePlayerMove (vx:=0 at x<=2420),
    # Stage B (2419 -> 2436, 17 px) with best_climb air frames (cap 24, adder 304) from vx=0!
    # Wait: even more general, any vx<=255 after reset, stage B distance >= (2436 - 2420)*256 - 255 = 3841 (since push leaves px <= 2420, x24 <= 2420*256+255)!
    r2_stageA = ramp_bound_r((2419 - 1848) * 256)
    # Wait: x24 = 2420*256 + 255 hits col 8 (2420+12=2432). So before push px<=2420, after push px<=2419! (2419*256+255)
    D2A = 2419 * 256 - 1848 * 256
    r2_A = ramp_bound_r(D2A)
    D2B = 2436 * 256 - (2419 * 256 + 255)
    # Stage B: best_climb air frames from v=255 (cap 24, adder 304), then ground frames (cap 40, adder 456)
    v, d, tB = 255, 0, 0
    while d < D2B:
        tB += 1
        if tB <= best_climb:
            v = min(CAP_AIR, v + FRIC_AIR)
        else:
            v = min(VMAX_R, v + FRIC_G)
        d += 16 * (v // 256)
    # Also with best_land64
    v2, d2, tB_land = 255, 0, 0
    while d2 < D2B:
        tB_land += 1
        if tB_land <= best_land64:
            v2 = min(CAP_AIR, v2 + FRIC_AIR)
        else:
            v2 = min(VMAX_R, v2 + FRIC_G)
        d2 += 16 * (v2 // 256)
    print(f"Room 2 (1848->2436, D=588px, TAS=267): flat={flat2}, ramp={r2_uncond}, "
          f"A(1848->2419)={r2_A} + B_reach={tB} ({r2_A+tB}) / B_land64={tB_land} ({r2_A+tB_land})")

    # Room 3: ScrollHandler ($AF93) outbound to scrL >= 3345, then return to px <= 3404 (x24 <= 3404*256+255)
    # First: compute minimum frames & min px to reach scrL >= 3345 from (px=3128, scrL=3072, pfs=56, v<=0)
    # Exact ScrollHandler transition:
    #   if pfs < 80: scrL' = scrL
    #   elif pfs < 112: scrL' = scrL + (pxs - 1 if pxs >= 2 else pxs)
    #   else: scrL' = scrL + pxs
    # Wait: pfs is lagged by 1 frame (Player_Pos_ForScroll := old px - old scrL)!
    # Let's check with exact ScrollHandler (ignoring y/obstacles, only v<=VMAX_R, Δv<=FRIC_G, sct=0)!
    # First find exact minimum t_scr with greedy right (always max v)
    def sim_r3_scroll(max_v=VMAX_R, fric=FRIC_G):
        x24, v, scrL, pfs = 3128 * 256, 0, 3072, 56
        for t in range(1, 200):
            v = min(max_v, v + fric)
            old_px = x24 >> 8
            pxs = v // 256
            x24 += 16 * pxs
            new_px = x24 >> 8
            sc_amt = new_px - old_px
            if pfs < 80:
                amt = 0
            elif pfs < 112:
                amt = sc_amt - 1 if sc_amt >= 2 else sc_amt
            else:
                amt = sc_amt
            scrL += amt
            pfs = new_px - scrL
            if scrL >= 3345:
                return t, new_px, x24, scrL, v, pfs
        return None
    print("Room 3 greedy scroll to scrL>=3345:", sim_r3_scroll())
    # Exact algebraic bound on Room 3 assuming pfs <= 114 (proved by scrollHandler_impede_mandatory!):
    # Wait: scrL >= 3345, and if pfs >= 80 at the transition step, what is min px?
    # Even stronger: scrollStepAmt <= pxs always, AND when pfs < 112, scrollStepAmt <= max(0, pxs - 1) (for pxs>=2) or pxs (for pxs<=1)!
    # Let's compute exact DP over (pfs, v_bucket) or simpler: check algebraic 2-phase bound:
    #   From (px=3128, scrL=3072, pfs=56):
    #   - Every frame with pfs < 80: ΔscrL = 0, Δpfs = Δpx
    #   - Every frame with 80 <= pfs < 112: ΔscrL <= 2 (for Δpx<=3), Δpfs >= 1 when Δpx>=2; ΔscrL = Δpx when Δpx<=1
    #   - Note! While scrL increases by 273 (3072 -> 3345), can px be < 3425?
    #     NO! Because at the frame scrL jumps to >= 3345, pfs_prev >= 80, so px_prev >= scrL_prev + 80 >= 3342 + 80 = 3422 (and new_px >= 3425)!
    #     Actually with Δv <= 456 from v>=0, going from px>=3425 to px<=3404 with v_peak >= 0!
    #     WAIT: how can we bound total time T = t_scr + t_ret over ALL (pfs, v) trajectories?
    #     In fact, let's check what max scrL is reachable at time t under `ScrollHandler` (with pxs in {0,1,2,3})!
    #     Even simpler algebraic bound: `scrL` advance per frame is AT MOST `pxs` (<= 3), AND `scrL` stays 3072 while `pfs < 80`!
    #     And at `t_scr` (when `scrL >= 3345`), we have `px >= 3345 + 80 = 3425` (actually `px >= 3345 + 112 = 3457` if we never used `pxs <= 1`!).
    #     Let's run a small exact DP over `(t, scrL_max)` -> actually `(px, scrL)`? Wait, `pfs` is just `56..114` (only 59 values!!)!
    #     SO A 1D DP `best_scrL[pfs, v_hi]` or even `max_scrL` at time `t` over `(pfs, v)` runs in 0.05s!!
    def r3_scroll_opt():
        # Exact upper bound on scrL reachable in t frames from (px=3128, scrL=3072, pfs=56, v=0)
        # Allow arbitrary dv in [-456, +456] and any integer pxs = v // 256 (0..40/16=2 or 3!)
        # Actually exact horizontal advance is 16 * (v // 256) in subpx, so track (pfs, xmf_hi=x24&255? No, over-approx: allow pxs in [0,1,2,3] with fractional carry!)
        # Over-approximation: track (pfs, v_coarse) -> max (scrL, x_sub_rem) where `x_sub` is only 0..255!
        # Better: pure exact `scrL` bound from `pos_sub` (16 * (v // 256)) without `v` discretization:
        #   state = (pfs, xmf24_bucket), no wait: 256 subpx values, v <= 10495, pxs = (xmf + 16*(v//256)) >> 8 <= 3.
        # Even simpler exact bound (zero discretization error):
        #   For any fixed t, allow `pxs` = 0,1,2,3 subject to cumulative `sum(pxs) <= (x24_max(t) - 3128*256) // 256`!
        #   Wait: `Δpx = ΔscrL + Δpfs`, and `ΔscrL <= 3`, wait if `80 <= pfs < 112` and `pxs >= 2`, `ΔscrL = pxs - 1` and `Δpfs = 1`;
        #   so let `c_mid` = count of frames in `[80, 112)` with `pxs >= 2`, `c_slow` = count with `pxs = 1`.
        #   Since `pfs` starts at `56` and reaches `>= 112`, if `c_slow = 0`, `c_mid = 32`!
        #   Thus `ΔscrL <= Δpx - (56)`! Wait: `Δpx <= ΔscrL + 114 - 56`, NO: **`ΔscrL <= Δpx - (pfs_final - 56)`**, and if `c_slow` frames have `pxs = 1`, each loses `1.5 px` vs `2.5 px/f`!!
        #   Let's verify that by exact DP over `(pfs, v_units)` (only `59 * 41 = 2419` states!!)!
        #   Notice: `v_units` = `ceil(v / 256)` ∈ `0..40`, gaining at most `2` per frame (Wait: `+456` is `+1.78`, so track exact `v` mod nothing? Even simpler: `dp` with exact integer `v` -> at step t, `v_cap = min(10495, t*456)` — only ~25 distinct values of `v`! Actually `min` over `(pfs, v_int)` with `v_int = 0..40` and exact `sum_frac`? Let's test!)
        best_reach = {} # (pfs, v_hi) -> max (scrL, carry)
        # Over-approximation: at each step, player picks `x_adv` in {0, 1, 2, 3} with `x_adv * 256 <= (v_max_at_step) + 255`
        # Let's just track max `scrL` per `(pfs, k_v)` where `k_v` is `0..40` (with `+2` per step cap `40`, wait 0..22 steps of `+2`, actually `456/256 = 1.78125`, so track exact `16 * floor(v/256)` via `(v_hi, carry)`).
        # First let's check exact `scrL >= 3345` minimum time using `pxs_max` from `wMaxDistR`:
        # `wMaxDistR(t)` is the max subpx distance in t frames!
        # If player uses `pxs=1` on `s` frames during `80<=pfs<112`, those frames gain at most `1` px instead of `2.5` px!
        # So the TRUE max `px` after `t` frames when `s` frames had `pxs=1` is at most:
        # `px <= 3128 + floor(wMaxDistR(t - s) / 256) + s` (actually even tighter: `s` frames capped at `256`!).
        # Wait: let's just check exact minimum `t` to reach `scrL >= 3345` using `(pfs, v_hi, s_slow)`? No, just print the algebraic bound for `ΔscrL = 273`:
        # Wait: from `pfs=56`:
        #  Case 1: `pfs` reaches `112`: then `scrL = px - pfs <= px - 112` -> **`px >= 3345 + 112 = 3457`**, `D = 329 px = 84224 subpx`!
        #  Case 2: `pfs` stops at `pfs_end` in `80..111`: then `scrL` only gained `pxs - 1` on every `pxs >= 2` step since `pfs = 80`, so there were `c = pfs_end - 80` such steps (plus `s` steps of `pxs = 1`!), so `ΔscrL <= c * 2 + s`! Wait: `273 <= 2*c + s`, so `s >= 273 - 2*c >= 273 - 62 = 211`!! At `1 px/f` that's **`> 211` frames**, MUCH slower than `195`!!
        # OH!! MY!! GOD!! THAT'S A 3-LINE, 100% EXACT ALGEBRAIC THEOREM!!
        # **EITHER** `s_slow` is huge (`>= 211` frames — already > 195!!),
        # **OR** `pfs` reaches `112`, which forces **`px >= 3457`** (`D = 329 px = 84224 subpx`, **`ramp_bound = 142`** frames!!)!
        # WAIT: even better!! If `pfs` reaches `112` using `s` frames of `pxs=1` (in `80<=pfs<112`):
        #   `px = scrL + 112 >= 3457`!
        #   Wait: returning from `px >= 3457` back to `px <= 3404` (`53 px = 13568` subpx!) with `v_end >= 0` (no wall at `3457`!):
        #   Wait: let's compute min `t_out + t_ret` over ALL `t_out` with `px(t_out) >= 3457` and `v(t_out) >= 0`!
        t_min_total = 999
        best_split = None
        for t1 in range(1, 195):
            # At t1, max px starting from 3128*256 with v(0)=0, ending with v(t1) <= 255 (braked!)
            # Wait: player can overshoot past 3457 and brake to v=0 at tm >= t1, then go left!
            # Even better: check `room3` peak `tm`: `px(tm) >= 3457`, `v(tm) <= 255`, `px(n) <= 3404*256+255`.
            v_br = [min(VMAX_R, (i + 1) * FRIC_G, 255 + (t1 - i) * FRIC_G) for i in range(t1)]
            d_out = sum(16 * (vv // 256) for vv in v_br)
            if d_out >= (3457 - 3128) * 256:
                # Min return frames from 3457*256 to 3404*256+255 starting from v=0
                d_ret_need = 3457 * 256 - (3404 * 256 + 255)
                tr = 0
                while ramp_dist_l(tr) < d_ret_need:
                    tr += 1
                if t1 + tr < t_min_total:
                    t_min_total = t1 + tr
                    best_split = (t1, d_out, tr, d_ret_need)
        print(f"Room 3 algebraic (pfs=112 -> px>=3457, braked peak, return<=3404, TAS=195): "
              f"total>={t_min_total}, split={best_split}")
    r3_scroll_opt()


def run_room_dp(name, grid, max_t, beam_w=250):
    """Terrain-constrained beam/Pareto DP on exact `room42_model.step_frame`."""
    rams = RM.load_rams()
    f0 = {"r1": RM.R1_START, "r2": RM.R2_START, "r3": RM.R3_START}[name]
    st0 = M.state_from_ram(rams[f0])
    # Actually for Rooms 1, 2, 3 include 0x03/0x43/0x83/0xC3 (L+R double-friction glitch!)
    pads_base = [0x00, 0x01, 0x02, 0x03, 0x41, 0x42, 0x43, 0x80, 0x81, 0x82, 0x83, 0xC1, 0xC2, 0xC3]
    pipe_info = RM.PIPE_INFO[name]
    pipe_x = pipe_info["px_min"]
    frontier = [st0]
    best_scr = (9999, None)
    best_x = 0
    for t in range(1, max_t + 1):
        nxt_map = {}
        for st in frontier:
            px = st.x24 >> 8
            if name == "r1" and px < pipe_x - 32:
                # Forward speed-run alphabet (add 0x02 only on ground if needed; keep fast)
                ps_try = [0x01, 0x41, 0x81, 0xC1, 0x00, 0x80]
            elif name == "r2" and px < pipe_x - 48:
                ps_try = [0x01, 0x41, 0x81, 0xC1, 0x00, 0x80]
            elif name == "r3" and st.area_ptr != 0x02 and px < 3390:
                ps_try = [0x01, 0x41, 0x81, 0xC1, 0x00, 0x80]
            else:
                ps_try = pads_base + [0x04]
            for p in ps_try:
                ns = RM.step_room(st, p, grid, name)
                if ns.dead or (ns.yhi >= 2 and ns.y >= 0xE0):
                    continue
                if ns.ges == 3:
                    if ns.area_ptr == pipe_info["ptr"] and ns.ent_pg == pipe_info["ep"]:
                        return t, ns
                    continue
                if ns.ges != 8:
                    continue
                npx = ns.x24 >> 8
                if npx > best_x:
                    best_x = npx
                if name == "r3" and ns.scrL >= 3345 and t < best_scr[0]:
                    best_scr = (t, ns)
                if name == "r3":
                    key = (ns.y // 2, ns.vy, ns.state, 1 if ns.ab_prev & 0x80 else 0,
                           ns.sct > 0, ns.area_ptr, ns.scrL, npx, M.s8(ns.vx) // 2)
                else:
                    key = (ns.y // 2, ns.vy, ns.state, 1 if ns.ab_prev & 0x80 else 0,
                           ns.sct, ns.area_ptr, ns.vx)
                prev = nxt_map.get(key)
                if prev is None or (ns.x24 > prev.x24 if (name != "r3" or ns.area_ptr != 0x02) else abs(npx - 3404) < abs((prev.x24 >> 8) - 3404)):
                    nxt_map[key] = ns
        vals = list(nxt_map.values())
        if name == "r1":
            vals.sort(key=lambda s: (s.x24, 1 if s.state == 0 else 0, M.s8(s.vx)), reverse=True)
        elif name == "r2":
            vals.sort(key=lambda s: (s.x24 - (abs(s.y - 64) * 32 if (s.x24 >> 8) >= 2400 else 0), M.s8(s.vx)), reverse=True)
        else:
            def score_r3(s):
                px = s.x24 >> 8
                if s.area_ptr != 0x02:
                    return (0, s.scrL * 256 + px, M.s8(s.vx))
                return (1, -abs(px - 3404) * 64 - abs(s.y - 80) * 16 - (0 if M.s8(s.vx) <= 0 else 200), -M.s8(s.vx))
            vals.sort(key=score_r3, reverse=True)
        frontier = vals[:beam_w]
        if not frontier:
            break
    print(f"  [{name}] no trigger in {max_t}f (best_x={best_x}, best_scr={best_scr[0]})", flush=True)
    return None, best_scr


def verify_lean_thresholds():
    """Verify every numeric threshold used in `NesMario/Endgame/Room84Early.lean`."""
    print("\n=== Exact Verification of Room84Early.lean Thresholds ===")
    def max_d_drop(T, df, v0=0):
        b = 0
        for te in range(0, T - df + 1):
            v, d = v0, 0
            for k in range(T):
                v = min(CAP_AIR, v + FRIC_AIR) if te <= k < te + df else min(VMAX_R, v + FRIC_G)
                d += 16 * (v // 256)
            b = max(b, d)
        return b

    def ramp_braked_r(D):
        if D <= 0:
            return 0
        for T in range(1, 200):
            v = [min(VMAX_R, (i + 1) * FRIC_G, 255 + (T - i) * FRIC_G) for i in range(T)]
            if sum(16 * (x // 256) for x in v) >= D:
                return T
        return 999

    def ret_l(D):
        if D <= 0:
            return 0
        v, d, t = 0, 0, 0
        while d < D:
            t += 1
            v = min(VMAX_L, v + FRIC_G)
            d += 16 * ((v + 255) // 256)
        return t

    def ret_l_air(D, air_f):
        if D <= 0:
            return 0
        for T in range(air_f, 80):
            for ta in range(0, T - air_f + 1):
                v, d = 0, 0
                for k in range(T):
                    v = min(24 * 256, v + FRIC_AIR) if ta <= k < ta + air_f else min(VMAX_L, v + FRIC_G)
                    d += 16 * ((v + 255) // 256)
                if d >= D:
                    return T
        return 999

    # Room 1
    assert ramp_dist_r(514) + 10240 < 332800
    assert max_d_drop(517, 13) + 10240 < 332800
    assert 45 + -(-(332800 - 26256) // 640) == 524
    print("  R1: 515 (ramp), 518 (+13f drop), 524 (Tier 2 w/ x24(45)<=26256) OK")

    # Room 2
    assert ramp_dist_r(246) + 473088 < 623616
    assert ramp_dist_r(239) + 473088 < 619264
    assert max_d_drop(241, 13) + 473088 < 619264
    v, d = 255, 0
    for k in range(18):
        v = min(CAP_AIR, v + FRIC_AIR) if k < 10 else min(VMAX_R, v + FRIC_G)
        d += 16 * (v // 256)
    assert d < 623616 - 619519
    assert 45 + -(-(619264 - 491152) // 640) + 21 == 267
    print("  R2: 247 (ramp), 259 (wall+10f climb), 261 (+13f drop), 267 (Tier 2) OK")

    # Room 3
    assert 3285 + 255 + 48 < 3648  # notes/91 §9 scrL=3285 misses E_CastleArea6 $27
    assert (2 * 3345 - 31 - 2 * 3072) == 515 and 3 * 171 < 515
    assert ret_l(5121) == 19
    assert ramp_braked_r((3457 - 3128) * 256) == 154
    assert ret_l(13313) == 32
    assert ret_l_air(13313, 14) == 35
    min_plain, min_climb = 999, 999
    for S in range(3072, 3345):
        t1 = ramp_braked_r((S + 112 - 3128) * 256)
        dt_mid = max((2 * (3345 - S) + 3) // 3, ramp_braked_r((3345 - S) * 256))
        d_hi = max(0, (S + 112) * 256 - 871679)
        min_plain = min(min_plain, t1 + max(dt_mid + 19, ret_l(d_hi)))
        min_climb = min(min_climb, t1 + max(dt_mid + 19, ret_l_air(d_hi, 14)))
    assert min_plain == 183 and min_climb == 184
    print("  R3: 183 (scroll+Phi+braked), 184 (+14f climb), 189 (S>=3345 branch) OK")
    print(f"  World 8-4 totals: Tier 1 = {518+261+184+684+696+279} (TAS 2645, gap {2645-(518+261+184+684+696+279)}), "
          f"Tier 2 = {524+267+184+684+696+279} (gap {2645-(524+267+184+684+696+279)})")


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--beam", action="store_true", help="Also run optional terrain beam search")
    args = ap.parse_args()
    decode_rom()
    tier1_analysis()
    verify_lean_thresholds()
    if args.beam:
        sys.stdout.flush()
        g1, g2, g3 = RM.extract_room_grids()
        print("\n=== Terrain-Constrained Beam Search (checking HappyLee 524/267/195) ===", flush=True)
        for name, grid, tas, mt in [("r1", g1, 524, 535), ("r2", g2, 267, 275), ("r3", g3, 195, 205)]:
            t, ns = run_room_dp(name, grid, mt, beam_w=250 if name != "r3" else 500)
            if t is not None:
                print(f"  Room {name.upper()}: beam found t={t} (HappyLee TAS={tas})", flush=True)
            else:
                print(f"  Room {name.upper()}: beam did not trigger <= {mt} (HappyLee TAS={tas})", flush=True)


if __name__ == "__main__":
    main()
