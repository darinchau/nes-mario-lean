#!/usr/bin/env python3
"""Independent ROM + cynes checker for NesMario/Bounds/VineAndPathBridge.lean.

Verifies:
1. All vine PRG byte slices ($B09B, $B1C7, $B3C7, $B44A, $B949, $9116, $9197, $B999).
2. Vine growth model (1 px per 2 frames via FrameCounter bit 1: >=190 for any fc0, =192 for fc0=0).
3. Forced climb model (Climb_Y_Speed=-1, MForce=0x20: 7/8 px/fr, >=100 frames for y 240->152).
4. ClimbSlideTimer wait (24 frames at $B3F8) and x=71->75>=72 ($48) exit trigger, plus
   accounting for the 51-px ($2F x=75 vs x=24) head start when comparing pipe vs vine.
5. Exact cynes reproduction of both 4-2 pipe entry (f=7220..7246) and synthetic 4-2 vine
   AltEntranceControl=2 entry (f=7240..7580), confirming 0 diffs against the ROM models.
6. Upgraded V3 bounds using Room84EarlyCert (2,639 alg / 2,643 cert) across all 4,717 paths.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(HERE))

import bounds_level as L  # noqa: E402
import census as C  # noqa: E402
import all_paths_bounds as apb  # noqa: E402
import skeleton_paths_check as spc  # noqa: E402
import replay  # noqa: E402
from fm2 import parse_fm2  # noqa: E402

TAS_FRAMES = 17671
R84_V3_ALG = 2639
R84_V3_CERT = 2643
R84_V3_CONSERV = 2640
ROOM42_TIER1 = 1626


def vine_grow_frames(fc0: int, target: int) -> int:
    vh = 0
    fc = fc0
    for k in range(1, 4 * target + 10):
        if (fc >> 1) & 1:
            vh += 1
        fc = (fc + 1) & 0xFF
        if vh >= target:
            return k
    raise AssertionError("did not reach target")


def vine_climb_frames(dum0: int, y0: int, stop_lt: int) -> int:
    dum = dum0 & 0xFF
    y = y0
    for k in range(1, 4 * (y0 - stop_lt) + 20):
        s = dum + 0x20
        carry = s >> 8
        dum = s & 0xFF
        y = y - 1 + carry
        if y < stop_lt:
            return k
    raise AssertionError("did not climb to target")


def check_rom_bytes() -> None:
    assert L.bs(0xB09B, 74) == [
        0xAD, 0x58, 0x07, 0xD0, 0x0C, 0xA9, 0xFF, 0x20, 0x00, 0xB2, 0xA5, 0xCE,
        0xC9, 0x91, 0x90, 0x28, 0x60, 0xAD, 0x99, 0x03, 0xC9, 0x60, 0xD0, 0x32,
        0xA5, 0xCE, 0xC9, 0x99, 0xA0, 0x00, 0xA9, 0x01, 0x90, 0x0A, 0xA9, 0x03,
        0x85, 0x1D, 0xC8, 0xA9, 0x08, 0x8D, 0xB4, 0x05, 0x8C, 0x16, 0x07, 0x20,
        0xE6, 0xB0, 0xA5, 0x86, 0xC9, 0x48, 0x90, 0x12, 0xA9, 0x08, 0x85, 0x0E,
        0xA9, 0x01, 0x85, 0x33, 0x4A, 0x8D, 0x52, 0x07, 0x8D, 0x16, 0x07, 0x8D,
        0x58, 0x07,
    ]
    assert L.bs(0xB1C7, 30) == [
        0xA5, 0xB5, 0xD0, 0x06, 0xA5, 0xCE, 0xC9, 0xE4, 0x90, 0x0C, 0xA9, 0x08,
        0x8D, 0x58, 0x07, 0xA0, 0x03, 0x84, 0x1D, 0x4C, 0xE6, 0xB0, 0xA9, 0x02,
        0x8D, 0x52, 0x07, 0x4C, 0x13, 0xB2,
    ]
    assert L.bs(0xB3C7, 94) == [
        0x0E, 0x04, 0xFC, 0xF2, 0x00, 0x00, 0xFF, 0xFF, 0xAD, 0x16, 0x04, 0x18,
        0x6D, 0x33, 0x04, 0x8D, 0x16, 0x04, 0xA0, 0x00, 0xA5, 0x9F, 0x10, 0x01,
        0x88, 0x84, 0x00, 0x65, 0xCE, 0x85, 0xCE, 0xA5, 0xB5, 0x65, 0x00, 0x85,
        0xB5, 0xA5, 0x0C, 0x2D, 0x90, 0x04, 0xF0, 0x2D, 0xAC, 0x89, 0x07, 0xD0,
        0x27, 0xA0, 0x18, 0x8C, 0x89, 0x07, 0xA2, 0x00, 0xA4, 0x33, 0x4A, 0xB0,
        0x02, 0xE8, 0xE8, 0x88, 0xF0, 0x01, 0xE8, 0xA5, 0x86, 0x18, 0x7D, 0xC7,
        0xB3, 0x85, 0x86, 0xA5, 0x6D, 0x7D, 0xCB, 0xB3, 0x85, 0x6D, 0xA5, 0x0C,
        0x49, 0x03, 0x85, 0x33, 0x60, 0x8D, 0x89, 0x07, 0x60, 0x20,
    ]
    assert L.bs(0xB44A, 6) == [0x00, 0xFF, 0x01, 0x00, 0x20, 0xFF]
    assert L.bs(0xB949, 33) == [
        0x30, 0x60, 0xE0, 0x05, 0xD0, 0x68, 0xAC, 0x98, 0x03, 0x88, 0xAD, 0x99,
        0x03, 0xD9, 0x49, 0xB9, 0xF0, 0x0F, 0xA5, 0x09, 0x4A, 0x4A, 0x90, 0x09,
        0xA5, 0xD4, 0xE9, 0x01, 0x85, 0xD4, 0xEE, 0x99, 0x03,
    ]
    assert L.bs(0x9116, 15) == [
        0x28, 0x18, 0x38, 0x28, 0x08, 0x00, 0x00, 0x20,
        0xB0, 0x50, 0x00, 0x00, 0xB0, 0xB0, 0xF0,
    ]
    assert L.bs(0x9197, 25) == [
        0xAC, 0x58, 0x07, 0xF0, 0x14, 0xA9, 0x03, 0x85, 0x1D, 0xA2, 0x00, 0x20,
        0x84, 0xBD, 0xA9, 0xF0, 0x85, 0xD7, 0xA2, 0x05, 0xA0, 0x00, 0x20, 0x1E,
        0xB9,
    ]
    assert L.bs(0xB999, 7) == [0xAD, 0x99, 0x03, 0xC9, 0x20, 0x90, 0x17]
    print("Vine ROM byte slices ($B09B/$B1C7/$B3C7/$B44A/$B949/$9116/$9197/$B999): OK")


def check_models() -> None:
    grow_vals = [vine_grow_frames(fc0, 0x60) for fc0 in range(4)]
    assert grow_vals == [192, 191, 190, 192], grow_vals
    assert min(grow_vals) == 190
    grow_tip = [vine_grow_frames(fc0, 0x20) for fc0 in range(4)]
    assert grow_tip == [64, 63, 62, 64], grow_tip

    climb_vals = [vine_climb_frames(dum0, 240, 0x99) for dum0 in range(256)]
    assert min(climb_vals) == 100 and climb_vals[0] == 100, (min(climb_vals), climb_vals[0])

    # Pipe vs vine including the 51-px head start (x=75 vs x=24 in $2F)
    pipe_base = apb.travel_cost(0x41, 1328 - 40) + 26 + apb.travel_cost(0x2F, 784 - 24) + 48
    vine_x75 = apb.travel_cost(0x41, 1008 - 40) + 26 + apb.travel_cost(0x2F, 784 - 75) + 48
    assert pipe_base == 913
    assert vine_x75 == 765  # 397 + 26 + 294 + 48
    # Even with arbitrary fc0/dum0 and NO ClimbSlideTimer wait (190+100+1=291), minus 1 pipe GES=7 -> 290
    # Including ClimbSlideTimer (24 frames): 190 + 100 + 24 = 314 (exact fc0=0: 192+100+24=316), minus 1 -> 313..315
    assert vine_x75 + (314 - 1) == 1078 > pipe_base
    assert vine_x75 + (316 - 1) == 1080 > pipe_base
    assert 785 + 290 == 1075 > pipe_base
    print(
        f"Vine models: grow={grow_vals}, tip={grow_tip}, climb_min={min(climb_vals)}, "
        f"vine_x75={vine_x75}, vine_x75+313={vine_x75 + 313} > pipe={pipe_base}: OK"
    )


def check_cynes_vine() -> None:
    fr = parse_fm2(str(ROOT / "happylee_4m54_032_official.fm2"))
    nes = replay.boot()
    for f in range(7024):
        nes.controller = fr[f][1]
        nes.step()
    # Record pipe GES=7 duration on HappyLee
    st7023 = nes.save()
    pipe_ges7 = []
    for f in range(7024, 7250):
        nes.controller = fr[f][1]
        nes.step()
        if nes[0x750] == 0x2F and nes[0x0E] == 7:
            pipe_ges7.append(f)
    assert len(pipe_ges7) == 1, pipe_ges7

    # Synthetic vine run from f=7023 (same recipe as notes/75 §7)
    nes.load(st7023)
    script = [0x81] * 14 + [0x01] * 30 + [0x00] * 100 + [0x08] * 130
    f_cur = 7023
    ges7_frames = []
    details = []
    for i in range(600):
        if f_cur == 7140:
            nes[0x6D] = 4
            nes[0x86] = 8
            nes[0xCE] = 32
            nes[0x1D] = 3
            nes[0x0E] = 8
        pad = script[i] if i < len(script) else 0
        nes.controller = pad
        nes.step()
        f_cur += 1
        if nes[0x750] == 0x2F and nes[0x752] == 2 and nes[0x0E] == 7:
            ges7_frames.append(f_cur)
            if len(ges7_frames) in (1, 2, 192, 193, 291, 292, 293, 315, 316):
                details.append((
                    len(ges7_frames), f_cur, nes[0x09], nes[0x398], nes[0x399],
                    nes[0x86], nes[0xCE], nes[0x416], nes[0x789], nes[0x33], nes[0x1D],
                ))
        if ges7_frames and nes[0x0E] == 8:
            exit_state = (f_cur, nes[0x86], nes[0xCE], nes[0x752], nes[0x789], nes[0x399])
            break
    else:
        raise AssertionError("Synthetic vine run did not reach GES=8")

    # Verify exact 316-frame GES=7 duration (192 grow + 100 climb + 24 slide)
    print(f"Pipe GES=7 count: {len(pipe_ges7)} (f={pipe_ges7})")
    print(f"Vine GES=7 count: {len(ges7_frames)} (f={ges7_frames[0]}..{ges7_frames[-1]}), exit={exit_state}")
    for d in details:
        print(f"  k={d[0]:3d} f={d[1]} fc={d[2]:3d} vfo={d[3]} vh={d[4]:2d} x={d[5]:2d} y={d[6]:3d} yd={d[7]:3d} cst={d[8]:2d} dir={d[9]} st={d[10]}")
    assert len(ges7_frames) == 316, len(ges7_frames)
    assert exit_state[1] == 75 and exit_state[2] == 152 and exit_state[3] == 0
    print("cynes vine Alt2 trace: 316 GES=7 frames vs 1 pipe GES=7 frame (delta=+315): OK")


def check_v3_bounds() -> None:
    paths, truncated = C.enumerate_paths(max_depth=40, max_paths=1_000_000)
    assert not truncated and len(paths) == 4717
    ref = C.reference_path()
    cache_v2 = spc.build_cache()
    mg = json.loads((ROOT / ".cache" / "route" / "movie_graph.json").read_text(encoding="utf-8"))
    hl_84 = 17867 - mg["transitions"][-1]["frame"]
    assert hl_84 == 2811

    for lbl, r84, exp_all, exp_other, exp_r42 in [
        ("V3 alg (R84=2639)", R84_V3_ALG, 15636, 21708, 16200),
        ("V3 conserv (R84=2640)", R84_V3_CONSERV, 15637, 21709, 16201),
        ("V3 cert (R84=2643)", R84_V3_CERT, 15640, 21712, 16204),
    ]:
        fin = apb.LEVEL_LOAD + r84
        assert fin <= hl_84, (lbl, fin, hl_84)
        da, do = spc.solve_dp(cache_v2, fin)
        assert (da, do) == (exp_all, exp_other), (lbl, da, do, exp_all, exp_other)
        ref_cost = fin + sum(cache_v2[(u, v)] for u, v in zip(ref, ref[1:]))
        assert ref_cost == exp_all
        assert ref_cost - (277 + 785) + ROOM42_TIER1 == exp_r42 <= 17867
        print(f"  {lbl:22s}: fin={fin} ref={ref_cost} (w/R42={exp_r42}) non_skel={do} (+{do - TAS_FRAMES})")

    # Verify zeroPipe V3 cert
    cache_zp = spc.build_cache(pipe_strict=False)
    da_zp, do_zp = spc.solve_dp(cache_zp, apb.LEVEL_LOAD + R84_V3_CERT)
    assert (da_zp, do_zp) == (12401, 18219), (da_zp, do_zp)
    print(f"  V3 zeroPipe (R84=2643): all={da_zp} non_skel={do_zp} (+{do_zp - TAS_FRAMES})")


def main() -> int:
    check_rom_bytes()
    check_models()
    check_cynes_vine()
    check_v3_bounds()
    print("\nALL CHECKS PASSED (0 diffs).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
