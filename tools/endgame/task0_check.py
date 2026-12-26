"""Independent verification for Task0CastleWalk.lean and HeadlineV3.lean.

Checks every ROM byte slice cited in Task0CastleWalk.lean, the ClimbSlideTimer 48f vs
FlagpoleSlide 86f arithmetic, the exact castle-stop distance D=88 (22,273 subpx),
AutoControlPlayer walk bounds (all456=65 / 3x456=74), World 8-2's upgraded two-branch
split (1485 / 1825, no 21f save), all five HappyLee flagpoles in `cynes` (including the
y=161 -> y=162 cliff on 1-1), and the exact disjoint 17,671-frame HeadlineV3 partition.

Usage:
  $env:PYTHONUTF8="1"; python tools/endgame/task0_check.py
"""
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _HERE)

import common
from search.nes import Emu, RAM_OFF


def prg_bytes(prg: bytes, addr: int, n: int) -> list[int]:
    off = addr - 0x8000
    return list(prg[off:off + n])


def check_rom(prg: bytes) -> None:
    checks = {
        "PlayerMovementSubs cst init ($B343)": (0xB343, [0xA5, 0x1D, 0xC9, 0x03, 0xF0, 0x05, 0xA0, 0x18, 0x8C, 0x89, 0x07]),
        "ClimbAdderLow ($B3C7)": (0xB3C7, [0x0E, 0x04, 0xFC, 0xF2]),
        "ClimbAdderHigh ($B3CB)": (0xB3CB, [0x00, 0x00, 0xFF, 0xFF]),
        "ClimbingSub cst reload ($B3F3)": (0xB3F3, [0xAC, 0x89, 0x07, 0xD0, 0x27, 0xA0, 0x18, 0x8C, 0x89, 0x07]),
        "ClimbingSub fac flip ($B419)": (0xB419, [0xA5, 0x0C, 0x49, 0x03, 0x85, 0x33, 0x60]),
        "InitCSTimer ($B420)": (0xB420, [0x8D, 0x89, 0x07, 0x60]),
        "MaxRightXSpdData ($B443)": (0xB443, [0x28, 0x18, 0x10, 0x0C]),
        "FrictionData ($B447)": (0xB447, [0xE4, 0x98, 0xD0]),
        "Climb_Y_SpeedData ($B44A)": (0xB44A, [0x00, 0xFF, 0x01]),
        "Climb_Y_MForceData ($B44D)": (0xB44D, [0x00, 0x20, 0xFF]),
        "FlagpoleSlide ($B2B4)": (0xB2B4, [0xA4, 0xCE, 0xC0, 0x9E, 0xB0, 0x02, 0xA9, 0x04, 0x4C]),
        "PlayerEndLevel ($B2CA)": (0xB2CA, [0xA9, 0x01, 0x20, 0xE6, 0xB0]),
        "FlagpoleRoutine ($B86B)": (0xB86B, [0xB5, 0xCF, 0xC9, 0xAA, 0xB0, 0x28, 0xA5, 0xCE, 0xC9, 0xA2, 0xB0, 0x22]),
        "FlagpoleObject ey5 init ($99C0)": (0x99C0, [0xA9, 0x30, 0x85, 0xD4]),
        "FlagpoleCollision fac=1 ($DE47)": (0xDE47, [0xA9, 0x01, 0x85, 0x33]),
        "ClimbXPosAdder ($DE25)": (0xDE25, [0xF9, 0x07]),
        "CastleObject PlayerStop ($9869)": (0x9869, [0xA0, 0x52, 0x8C, 0xAB, 0x06]),
    }
    for name, (addr, exp) in checks.items():
        got = prg_bytes(prg, addr, len(exp))
        assert got == exp, f"ROM mismatch {name}: {got} != {exp}"
    print("[PASS] 17/17 Task 0 ROM byte slices verified (0 diffs)")


def dist_walk(add_fn, n: int, cap: int = 24 * 256 + 255) -> int:
    v = 0
    d = 0
    for k in range(n):
        v = min(cap, v + add_fn(k))
        d += 16 * (v // 256)
    return d


def seg_refund(L: int, n: int) -> int:
    return n + (L - (n + 23) // 24 + 1)


def check_math() -> None:
    # FlagpoleSlide trap invariant
    for y in range(162):
        y_max = y + 2 if y < 158 else y
        assert y_max < 162, f"FlagpoleSlide trap violated at y={y}: {y_max}"
    assert (170 - 48 + 1) // 2 == 61

    # Castle stop distance: D = 88 on 1-1/4-1/8-1/8-2, D = 120 on 8-3
    poles = [3168, 3600, 6016, 3456, 3424]
    castles = [3232, 3664, 6080, 3520, 3520]
    dists = [(c + 48 - 13) - ((p - 7) + 18) for p, c in zip(poles, castles)]
    assert dists == [88, 88, 88, 88, 120], f"Unexpected castle distances: {dists}"

    d88_min = 256 * 88 - 255
    d120_min = 256 * 120 - 255
    assert d88_min == 22273 and d120_min == 30465
    assert dist_walk(lambda k: 456, 64) < d88_min <= dist_walk(lambda k: 456, 65)
    assert dist_walk(lambda k: 456 if k < 3 else 152, 73) < d88_min <= dist_walk(lambda k: 456 if k < 3 else 152, 74)
    assert dist_walk(lambda k: 456, 85) < d120_min <= dist_walk(lambda k: 456, 86)
    assert dist_walk(lambda k: 456 if k < 3 else 152, 94) < d120_min <= dist_walk(lambda k: 456 if k < 3 else 152, 95)
    assert min(48 + 65, 86 + 65) == 113
    assert min(48 + 74, 86 + 65) == 122
    assert min(48 + 86, 86 + 86) == 134
    assert min(48 + 95, 86 + 86) == 143
    assert 86 + 86 == 172 <= 173

    # World 8-2 upgraded two-branch split + impossibility
    assert seg_refund(401, 1380) == 1724
    assert seg_refund(401, 1484) == 1824
    assert 1380 + 113 == 1493 > 1485
    assert 1724 + 113 == 1837 > 1836 > 1825
    assert 1497 - 1485 == 12 < 21
    assert 1836 - 1825 == 11 < 21

    # 1-1 coin room + T0 + A2 check
    assert 1049 + 91 + 282 + 122 == 1544 and 1589 - 1544 == 45

    # HeadlineV3 exact disjoint 17,671 partition
    lb11b, lb12t1, lb12c = 1560, 1791, 1823
    lb41b, lb42t1, lb42lc, lb42t2 = 2068, 1677, 1703, 1727
    lb81b, lb82v3, lb83b = 2894, 151 + 1825 + 32 + 106, 1901
    lb84_alg, lb84_cert = 151 + 2636, 151 + 2640
    assert lb82v3 == 2114 and lb84_alg == 2787 and lb84_cert == 2791

    v3_cons = (lb11b + 113) + lb12t1 + (lb41b + 113) + lb42t1 + (lb81b + 113) + lb82v3 + (lb83b + 134) + lb84_alg
    v3_t1a = (lb11b + 122) + lb12t1 + (lb41b + 122) + lb42t1 + (lb81b + 122) + lb82v3 + (lb83b + 143) + lb84_alg
    v3_t1b = (lb11b + 122) + lb12c + (lb41b + 122) + lb42lc + (lb81b + 122) + lb82v3 + (lb83b + 143) + lb84_alg
    v3_t2 = (lb11b + 122) + lb12c + (lb41b + 122) + lb42t2 + (lb81b + 122) + lb82v3 + (lb83b + 143) + lb84_cert
    assert (v3_cons, v3_t1a, v3_t1b, v3_t2) == (17265, 17301, 17359, 17387)
    assert (17671 - v3_cons, 17671 - v3_t1a, 17671 - v3_t1b, 17671 - v3_t2) == (406, 370, 312, 284)
    assert (v3_cons - 17080, v3_t1a - 17080, v3_t1b - 17138, v3_t2 - 17174) == (185, 221, 221, 213)
    print(f"[PASS] Task 0 & HeadlineV3 arithmetic verified: cons={v3_cons}, T1A={v3_t1a}, T1B={v3_t1b}, T2={v3_t2} (0 diffs)")


def check_cynes() -> None:
    ps = common.pads()
    emu = Emu()
    # Expected (grab_frame, drop_frame, castle_frame, ges_at_grab, px_grab, px_drop, px_stop_or_bbg)
    expected = {
        "1-1": (1288, 1336, 1414, 5, 3161, 3179, 3266),
        "4-1": (5424, 5472, 5550, 5, 3593, 3611, 3698),
        "8-1": (10344, 10392, 10470, 5, 6009, 6027, 6115),
        "8-2": (12475, 12476, 12476, 5, 3449, 3448, 3448),
        "8-3": (14489, 14575, 14662, 4, 3417, 3435, 3554),
    }
    watch = {v[0]: k for k, v in expected.items()}
    watch_drop = {v[1]: k for k, v in expected.items()}
    watch_end = {v[2]: k for k, v in expected.items()}
    save_11_1287 = None

    for f in range(14665):
        r = emu.ram()
        if f == 1287:
            save_11_1287 = emu.save()
        px = int(r[0x6D]) * 256 + int(r[0x86])
        if f in watch:
            nm = watch[f]
            _, _, _, eg, epx, _, _ = expected[nm]
            assert int(r[0x0E]) == eg and px == epx, f"{nm} grab mismatch at {f}: ges={r[0x0E]} px={px}"
            assert int(r[0x0789]) == 24 and int(r[0x33]) == 1, f"{nm} grab cst/fac mismatch at {f}"
            rel = px - (int(r[0x071A]) * 256 + int(r[0x071C]))
            assert rel >= 16, f"{nm} grab px-scrL={rel} < 16"
        if f in watch_drop:
            nm = watch_drop[f]
            _, _, _, _, _, epx_d, _ = expected[nm]
            assert px == epx_d and int(r[0x1D]) != 3, f"{nm} drop mismatch at {f}: px={px} st={r[0x1D]}"
            if nm in ("1-1", "4-1", "8-1"):
                assert int(r[0x1D]) == 0 and f - expected[nm][0] == 48
            elif nm == "8-3":
                assert int(r[0x0789]) == 24 and f - expected[nm][0] == 86
        if f in watch_end:
            nm = watch_end[f]
            _, _, _, _, _, _, epx_e = expected[nm]
            assert px == epx_e and int(r[0x0746]) == 2 and int(r[0x0490]) == 0xFE, (
                f"{nm} castle stop mismatch at {f}: px={px} stf={r[0x0746]} col={r[0x0490]:02x}"
            )
            dur = f - expected[nm][0]
            if nm in ("1-1", "4-1", "8-1"):
                assert dur == 126
            elif nm == "8-2":
                assert dur == 1
            elif nm == "8-3":
                assert dur == 173
        if f == 14550:
            assert int(r[0x0E]) == 5 and int(r[0x0789]) == 0 and int(r[0xCF + 5]) == 170, (
                f"8-3 FlagpoleSlide exit mismatch at 14550"
            )
        if f < 14664:
            emu.step(ps[f])

    # Confirm exact y_enter=161 -> y_enter=162 cliff on 1-1
    for y_test, exp_ges, exp_pre in [(165, 4, 87), (166, 5, 48)]:
        st = save_11_1287.copy()
        st[RAM_OFF + 0xCE] = y_test
        emu.load(st)
        enter_f = None
        drop_f = None
        for f in range(1287, 1380):
            rr = emu.ram()
            if enter_f is None and int(rr[0x0E]) in (4, 5):
                enter_f = f
                assert int(rr[0x0E]) == exp_ges, f"y_test={y_test}: ges={rr[0x0E]} != {exp_ges}"
            if enter_f is not None and drop_f is None and int(rr[0x1D]) != 3:
                drop_f = f
                break
            emu.step(ps[f] if f < 1288 else 0)
        assert drop_f - enter_f == exp_pre, f"y_test={y_test}: pre={drop_f - enter_f} != {exp_pre}"

    print("[PASS] cynes replay checks (5/5 flagpoles exact, 8-3 ey5=170@14550, 1-1 y=161/162 cliff exact, 0 diffs)")


def main() -> None:
    rom = open(common.ROM, "rb").read()
    prg = rom[16:16 + 0x8000]
    check_rom(prg)
    check_math()
    check_cynes()
    print("ALL CHECKS PASSED (0 diffs)")


if __name__ == "__main__":
    main()
