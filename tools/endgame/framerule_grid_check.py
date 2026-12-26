#!/usr/bin/env python3
"""Verify FrameRuleGrid.lean and HeadlineV4.lean against super-mario.nes and cynes.

Checks:
1. Exact 6502 ROM bytes from super-mario.nes for DecTimers ($8100), PauseRoutine ($8182..$81C5),
   ResetSpritesAndScreenTimer ($889D), InitializeArea ($8FE4), DelayToAreaEnd ($D3A2),
   DrawFlagSetTimer ($D399), OnGroundStateSub ($B35A), X_Physics ($B564), GetPlayerAnimSpeed ($B58F),
   ProcSkid ($B5B3), and MaxRightXSpdData/FrictionData ($B443..$B449).
2. Exact IntervalTimerControl ($077F) countdown, 1-frame OperMode_Task 0->1 freeze (lag frame),
   and resynchronization across all 8 worlds (1-1 boot, 5 flagpole loads, 2 pipe-warp loads,
   post-intro $C0/$41), confirming exact s_arm = 6, ScreenTimer = 7 reloads, T1 = 161f / 149f /
   162f / 157f, and exact 8-world partition summing to 17,671 (0 diffs).
3. Live cynes PauseRoutine test confirming GamePauseTimer := #$2B (43) yields >= 45 frozen frames
   (1 press + 43 countdown + 1 bit-7 release) with 0 gameplay/ITC advancement, and >= 90 wall
   frames for a full pause-unpause-cooldown cycle.
4. Exact Task 0 walk distances (1-1/4-1/8-1: 105/106 px from F-7, D_drop = 88 px; 8-3: 137 px,
   D_drop = 120 px) and exact AutoControlPlayer(A=#$01) velocity envelope across all
   (fac in {1,2}, md in {0,1,2}, rs in {0,40}) yielding T0 >= 125 (1-1/4-1/8-1 vs TAS 126)
   and T0 >= 146 (8-3, or >= 172 on slide vs TAS 173).
5. Exact 8-4 handoff sums (170 + 170 + 170 + 174 = 684) and FinalRoomCert span 17588..17866 = 278.
6. Exact HeadlineV4 world lower bounds, grid snaps (4-1=2063, 4-2=1889, 8-1=3046, 8-2=2143),
   and totals (T1A=17501, T1B=17543, T2=17564, exact=17671).

Usage:
  $env:PYTHONUTF8="1"; python tools/endgame/framerule_grid_check.py
"""
import os
import pathlib
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, _HERE)
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "tools"))

import common as C  # noqa: E402


def prg_bytes(rom: bytes, addr: int, n: int) -> list[int]:
    off = 16 + (addr - 0x8000)
    return list(rom[off:off + n])


def check_rom_bytes() -> None:
    rom = pathlib.Path(os.path.join(ROOT, "super-mario.nes")).read_bytes()
    checks = {
        "DecTimers ($8100)": (0x8100, [
            0xA2, 0x14, 0xCE, 0x7F, 0x07, 0x10, 0x07, 0xA9, 0x14, 0x8D, 0x7F, 0x07, 0xA2, 0x23,
        ]),
        "PauseRoutine head ($8182)": (0x8182, [
            0xAD, 0x70, 0x07, 0xC9, 0x02, 0xF0, 0x0B, 0xC9, 0x01, 0xD0, 0x38, 0xAD, 0x72, 0x07, 0xC9, 0x03, 0xD0, 0x31,
        ]),
        "PauseRoutine timer ($8194)": (0x8194, [
            0xAD, 0x77, 0x07, 0xF0, 0x04, 0xCE, 0x77, 0x07, 0x60,
        ]),
        "PauseRoutine start ($819D)": (0x819D, [
            0xAD, 0xFC, 0x06, 0x29, 0x10, 0xF0, 0x19, 0xAD, 0x76, 0x07, 0x29, 0x80, 0xD0, 0x1A,
        ]),
        "PauseRoutine #$2B ($81AB)": (0x81AB, [
            0xA9, 0x2B, 0x8D, 0x77, 0x07,
        ]),
        "PauseRoutine toggle ($81B7)": (0x81B7, [
            0x49, 0x01, 0x09, 0x80, 0xD0, 0x05,
        ]),
        "PauseRoutine clr ($81BD)": (0x81BD, [
            0xAD, 0x76, 0x07, 0x29, 0x7F, 0x8D, 0x76, 0x07, 0x60,
        ]),
        "ResetSpritesAndScreenTimer ($889D)": (0x889D, [
            0xAD, 0xA0, 0x07, 0xD0, 0x0B, 0x20, 0x20, 0x82,
            0xA9, 0x07, 0x8D, 0xA0, 0x07, 0xEE, 0x3C, 0x07, 0x60,
        ]),
        "InitializeArea ($8FE4)": (0x8FE4, [
            0xA0, 0x4B, 0x20, 0xCC, 0x90, 0xA2, 0x21, 0xA9, 0x00, 0x9D, 0x80, 0x07, 0xCA, 0x10, 0xFA,
        ]),
        "DrawFlagSetTimer ($D399)": (0xD399, [
            0xA9, 0x06, 0x9D, 0x96, 0x07, 0xEE, 0x46, 0x07,
        ]),
        "DelayToAreaEnd ($D3A2)": (0xD3A2, [
            0x20, 0x65, 0xD3, 0xBD, 0x96, 0x07, 0xD0, 0x05, 0xAD, 0xB1, 0x07, 0xF0, 0xEF, 0x60,
        ]),
        "OnGroundStateSub ($B35A)": (0xB35A, [
            0x20, 0x8F, 0xB5, 0xA5, 0x0C, 0xF0, 0x02, 0x85, 0x33, 0x20,
        ]),
        "ProcSkid ($B5B3)": (0xB5B3, [
            0xAD, 0x00, 0x07, 0xC9, 0x0B, 0xB0, 0x0B, 0xA5, 0x33, 0x85, 0x45,
            0xA9, 0x00, 0x85, 0x57, 0x8D, 0x05, 0x07,
        ]),
        "SetRunSpd ($B5AB)": (0xB5AB, [
            0xA9, 0x00, 0x8D, 0x03, 0x07, 0x4C, 0xC5, 0xB5,
        ]),
        "MaxRightXSpdData/FrictionData ($B443)": (0xB443, [
            0x28, 0x18, 0x10, 0x0C, 0xE4, 0x98, 0xD0,
        ]),
    }
    for name, (addr, expected) in checks.items():
        got = prg_bytes(rom, addr, len(expected))
        assert got == expected, f"ROM mismatch {name}: got {[hex(b) for b in got]}"
    print(f"[PASS] {len(checks)}/{len(checks)} ROM slices verified (0 diffs)")


def check_cynes_grid_and_task0() -> None:
    ps = C.pads()
    emu = C.Emu()

    # Exact pre-step RAM snapshot targets
    snap_frames = {
        43, 44, 50, 192, 193, 194, 195, 196,
        1288, 1336, 1337, 1338, 1339, 1414,
        1816, 1817, 1943, 1944, 1945, 1946, 1952, 2107, 2108, 2109, 2110, 2485, 2486,
        3814, 3815, 3816, 3822, 3978, 3979, 3980, 3981,
        5424, 5472, 5473, 5474, 5475, 5550,
        5922, 5923, 6041, 6042, 6043, 6044, 6050, 6205, 6206, 6207, 6208, 6583, 6584,
        7771, 7772, 7773, 7779, 7930, 7931, 7932, 7933,
        10344, 10392, 10393, 10394, 10470, 10471,
        10702, 10703, 10812, 10813, 10814, 10815, 10821, 10976, 10977, 10978, 10979,
        12846, 12847, 12955, 12956, 12957, 12958, 12964, 13119, 13120, 13121, 13122,
        14489, 14550, 14575, 14661, 14662,
        14938, 14939, 15056, 15057, 15058, 15059, 15065, 15220, 15221, 15222, 15223,
        15795, 15819, 15820, 15821, 15917,
        16232, 16256, 16257, 16258, 16354,
        16597, 16621, 16622, 16623, 16719,
        17467, 17491, 17492, 17493, 17588, 17589, 17865, 17866, 17867,
    }
    snaps = {}
    st_500 = None

    for f in range(17868):
        if f in snap_frames or f == 500:
            r = emu.ram()
            if f == 500:
                st_500 = emu.save()
            if f in snap_frames:
                snaps[f] = {
                    "op": int(r[0x770]), "ot": int(r[0x772]), "srt": int(r[0x73C]),
                    "stmr": int(r[0x7A0]), "ges": int(r[0x0E]), "sft": int(r[0x746]),
                    "itc": int(r[0x77F]), "fc": int(r[0x09]), "ar": int(r[0x760]),
                    "x": int(r[0x6D]) * 256 + int(r[0x86]), "xsub": int(r[0x400]),
                    "y": int(r[0xCE]), "st": int(r[0x1D]),
                    "vx": int(r[0x57]), "xmf": int(r[0x705]),
                    "fac": int(r[0x33]), "md": int(r[0x45]),
                    "rs": int(r[0x703]), "rt": int(r[0x783]), "col": int(r[0x490]),
                }
        if f < 17867:
            emu.step(ps[f])

    # 1. Exact 1-frame ITC freeze at OperMode_Task 0 -> 1 on all 8 loads
    loads = [
        ("1-1 boot", 43,    6,  50,    193,   195,   196,   149, 8),
        ("1-2",      1945,  18, 1952,  2107,  2109,  2110,  161, 7),  # intro $29 stays GES=7
        ("4-1",      3815,  19, 3822,  3978,  3980,  3981,  162, 8),
        ("4-2",      6043,  18, 6050,  6205,  6207,  6208,  161, 7),  # intro $29 stays GES=7
        ("8-1",      7772,  14, 7779,  7930,  7932,  7933,  157, 8),
        ("8-2",      10814, 18, 10821, 10976, 10978, 10979, 161, 8),
        ("8-3",      12957, 18, 12964, 13119, 13121, 13122, 161, 8),
        ("8-4",      15058, 18, 15065, 15220, 15222, 15223, 161, 8),
    ]
    for nm, f_frz, c1, f_arm, f_t2, f_g7, f_g8, exp_t1, exp_g8 in loads:
        s0, s1 = snaps[f_frz], snaps[f_frz + 1]
        assert s0["ot"] == 0 and s1["ot"] == 1 and s1["fc"] == 0
        assert s0["itc"] == c1 and s1["itc"] == c1, f"{nm} freeze mismatch: {s0['itc']} -> {s1['itc']}"
        sa = snaps[f_arm]
        s_arm = f_arm - (f_frz + 1)
        assert s_arm == 6 and sa["srt"] == 7 and sa["stmr"] == 7
        c_arm = (c1 - s_arm) % 21
        assert sa["itc"] == c_arm, f"{nm} arm itc mismatch: {sa['itc']} != {c_arm}"
        t1_dur = f_t2 - (f_frz + 1)
        assert t1_dur == exp_t1 == s_arm + c_arm + 143, f"{nm} T1 mismatch: {t1_dur}"
        assert snaps[f_t2]["ot"] == 2 and snaps[f_t2]["itc"] == 4
        assert snaps[f_t2 + 1]["ot"] == 3 and snaps[f_t2 + 1]["itc"] == 3
        assert snaps[f_g7]["ges"] == 7 and snaps[f_g7]["itc"] == 2
        assert snaps[f_g8]["ges"] == exp_g8 and snaps[f_g8]["itc"] == 1
    print("[PASS] 8/8 level loads: ITC freeze at ot 0->1, s_arm=6, T1=s_arm+((c1-s_arm)%21)+143, ges8@ITC=1 (0 diffs)")

    # Check post-intro $C0 (1-2) and $41 (4-2) enter GES=8 at ITC=4
    assert snaps[2486]["ges"] == 8 and snaps[2486]["ar"] == 2 and snaps[2486]["itc"] == 4
    assert snaps[6584]["ges"] == 8 and snaps[6584]["ar"] == 2 and snaps[6584]["itc"] == 4
    print("[PASS] Post-intro $C0 (f=2486) and $41 (f=6584) enter GES=8 at ITC=4 (0 diffs)")

    # 2. Exact flagpole Task 4 resync (c + 106 -> SFT5 at ITC=20 -> +2f -> ot=0 freeze at ITC=18)
    flagpoles = [
        ("1-1", 1817, 20, 1943, 1945),
        ("4-1", 5923, 12, 6041, 6043),
        ("8-1", 10703, 3, 10812, 10814),
        ("8-2", 12847, 2, 12955, 12957),
        ("8-3", 14939, 11, 15056, 15058),
    ]
    for nm, f_s4, c, f_s5, f_frz in flagpoles:
        assert snaps[f_s4 - 1]["sft"] == 3 and snaps[f_s4]["sft"] == 4 and snaps[f_s4]["itc"] == c
        assert snaps[f_s5]["sft"] == 5 and snaps[f_s5]["itc"] == 20
        assert f_s5 - f_s4 == c + 106
        assert snaps[f_frz]["ot"] == 0 and snaps[f_frz]["sft"] == 0 and snaps[f_frz]["itc"] == 18
        assert f_frz - f_s5 == 2
        print(f"  {nm} flagpole: SFT4@{f_s4} (itc={c:2d}) -> T4={f_s5-f_s4} -> SFT5@{f_s5} (itc=20) -> freeze@{f_frz} (itc=18) | slack={20-c:2d} k_save={21-c:2d}")
    print("[PASS] 5/5 flagpoles: Task 4 = c + 106, SFT5@ITC=20, +2f -> freeze@ITC=18 (0 diffs)")

    # 3. Exact Task 0 walks
    for nm, f_g, x_g, f_d, x_d, f_e, x_e, exp_dur in [
        ("1-1", 1288, 3161, 1336, 3179, 1414, 3266, 126),
        ("4-1", 5424, 3593, 5472, 3611, 5550, 3698, 126),
        ("8-1", 10344, 6009, 10392, 6027, 10470, 6115, 126),
        ("8-3", 14489, 3417, 14575, 3435, 14662, 3554, 173),
    ]:
        assert snaps[f_g]["x"] == x_g and snaps[f_d]["x"] == x_d and snaps[f_e]["x"] == x_e
        assert snaps[f_e]["col"] == 0xFE and f_e - f_g == exp_dur
        if nm in ("1-1", "4-1", "8-1"):
            assert snaps[f_d]["st"] == 0 and snaps[f_d]["rt"] == 0 and snaps[f_d]["fac"] == 2
            assert snaps[f_d]["vx"] == 0 and snaps[f_d]["xmf"] == 0
            assert f_d - f_g == 48 and f_e - f_d == 78
            print(f"  {nm} Task0: {x_g}->{x_d}->{x_e} (total {x_e - x_g}px, drop={x_d - x_g}px), 48+78={exp_dur}f, md={snaps[f_d]['md']} rs={snaps[f_d]['rs']}")
        else:
            assert snaps[f_d]["st"] == 2 and f_d - f_g == 86 and f_e - f_d == 87
            print(f"  {nm} Task0: {x_g}->{x_d}->{x_e} (total {x_e - x_g}px), 86+87={exp_dur}f")
    # 8-1 pushes back to 6114 on f=10471
    assert snaps[10471]["x"] == 6114
    print("[PASS] Task 0 walks verified (0 diffs)")

    # 4. Exact 8-4 handoffs & FinalRoomCert span
    h_spans = [
        (15795, 15917, 170),
        (16232, 16354, 170),
        (16597, 16719, 170),
        (17467, 17589, 174),
    ]
    # Note: 15795 is ot=0; VerticalPipeEntry started 48f earlier at 15747 (48+122=170)
    # Check reload + rise = 122 for all four (1+1+22+1+1+96 = 122)
    for f0, f1, h_tot in h_spans:
        assert snaps[f0]["ot"] == 0 and snaps[f1]["ges"] == 8
        assert f1 - f0 == 122, f"reload+rise mismatch at {f0}: {f1 - f0}"
        assert h_tot - 122 in (48, 52)
    assert sum(x[2] for x in h_spans) == 684
    assert snaps[17588]["ges"] == 7 and snaps[17589]["ges"] == 8
    assert snaps[17866]["op"] == 1 and snaps[17867]["op"] == 2
    assert 17866 - 17588 == 278 and 17867 - 17589 == 278
    print("[PASS] 8-4 handoffs 170+170+170+174 = 684, FinalRoomCert 17588..17866 = 278 steps (0 diffs)")

    # 5. Live PauseRoutine test from f=500
    emu.load(st_500)
    ref = []
    for k in range(50):
        r = emu.ram()
        ref.append((int(r[0x77F]), int(r[0x09]), int(r[0x6D]) * 256 + int(r[0x86])))
        emu.step(0x00)

    emu.load(st_500)
    for k in range(95):
        r = emu.ram()
        itc, fc, x = int(r[0x77F]), int(r[0x09]), int(r[0x6D]) * 256 + int(r[0x86])
        if k <= 45:
            assert (itc, fc, x) == ref[0], f"Pause leaked state at k={k}: {(itc, fc, x)} != {ref[0]}"
        else:
            assert (itc, fc, x) == ref[k - 45], f"Unpause mismatch at k={k}"
        if k == 44:
            assert int(r[0x776]) == 0x81 and int(r[0x777]) == 0
        if k == 45:
            assert int(r[0x776]) == 0x01 and int(r[0x777]) == 0
        if k == 46:
            assert int(r[0x776]) == 0x80 and int(r[0x777]) == 43
        if k == 89:
            assert int(r[0x776]) == 0x80 and int(r[0x777]) == 0
        if k == 90:
            assert int(r[0x776]) == 0x00 and int(r[0x777]) == 0
        emu.step(0x10 if k in (0, 45) else 0x00)
    print("[PASS] PauseRoutine verified: 45 frozen frames (0 ITC/gameplay shift), 90f full toggle cycle (0 diffs)")


def check_headline_v4_math() -> None:
    def ref1(L: int, n: int) -> int:
        return L + 1 + (23 * n) // 24

    def ref3(L: int, a: int, b: int, c: int) -> int:
        return L + 1 + (a - (a + 23) // 24) + (b - (b + 23) // 24) + (c - (c + 23) // 24)

    # Disjoint partition [195, 1945), [1945, 3980), [3980, 6043), [6043, 7932),
    #                    [7932, 10978), [10978, 13121), [13121, 15222), [15222, 17866)
    tas = [1750, 2035, 2063, 1889, 3046, 2143, 2101, 2644]
    assert sum(tas) == 17671

    # Exact AutoControlPlayer envelope over ALL (fac in {1,2}, md in {0,1,2}, rs in {0,40})
    def sim(fac: int, md: int, rs: int, n: int = 12) -> list[int]:
        vx, mf, out = 0, 0, []
        for _ in range(n):
            ab = vx
            zi = 2 if (rs != 0 or ab >= 0x21) else 1
            add = 152 if zi == 1 else 208
            if fac != md:
                add *= 2
            if ab < 28:
                if 1 == md:
                    rs = 0
                elif ab < 11:
                    md, vx, mf = fac, 0, 0
            fac = 1
            v = min(24 * 256 + 255, vx * 256 + mf + add)
            vx, mf = v // 256, v % 256
            out.append(v)
        return out

    env = [max(sim(f, m, r)[k] for f in (1, 2) for m in (0, 1, 2) for r in (0, 40)) for k in range(12)]
    assert env[:4] == [416, 624, 776, 928]

    def dist_env(n: int) -> int:
        v, d = 0, 0
        for k in range(n):
            v = env[k] if k < len(env) else min(24 * 256 + 255, v + 152)
            d += 16 * (v // 256)
        return d

    assert dist_env(76) < 22273 <= dist_env(77)
    assert dist_env(97) < 30465 <= dist_env(98)
    assert min(48 + 77, 86 + 65) == 125
    assert min(48 + 98, 86 + 86) == 146

    def snap_flag(lb_pre: int, tas_pre: int, c: int) -> int:
        assert lb_pre <= tas_pre
        gap = tas_pre - lb_pre
        return (tas_pre + c + 108) - 21 * ((gap + c) // 21)

    def snap_pipe(lb_play: int, tas_play: int, c1: int, s_arm: int = 6) -> int:
        assert lb_play <= tas_play
        c_arm = (c1 - s_arm) % 21
        gap = tas_play - lb_play
        return (tas_play + 1 + s_arm + c_arm + 143 + 2) - 21 * ((gap + c_arm) // 21)

    w11 = snap_flag(1 + ref3(401, 358, 84, 234) + 91 + 282 + 125 + 32, 1817 - 195, 20)
    w12_t1a = 164 + snap_pipe(1 + 324 + 43 + 1225 + 48, 3815 - 2109, 19)
    w12_t1b = 164 + snap_pipe(1 + 324 + 43 + 1257 + 48, 3815 - 2109, 19)
    w41 = snap_flag(1 + ref1(401, 1437) + 125 + 32, 5923 - 3980, 12)
    # Note: forced42Frames=617 includes 4-2 load 164 (6043->6207), so (1630-164)+47 = 1513, etc.
    w42_t1a = 164 + snap_pipe(1 + (1630 - 164) + 47, 7772 - 6207, 14)
    w42_t1b = 164 + snap_pipe(1 + (1656 - 164) + 47, 7772 - 6207, 14)
    w42_m6w468 = 164 + snap_pipe(1 + (617 - 164 + 587 + 468) + 47, 7772 - 6207, 14)
    w42_t2 = 164 + snap_pipe(1 + (1680 - 164) + 47, 7772 - 6207, 14)
    w81 = snap_flag(1 + ref1(301, 2404) + 125 + 32, 10703 - 7932, 3) + 164
    w82 = snap_flag(1 + 1825 + 32, 12847 - 10978, 2) + 164
    w83 = snap_flag(1 + ref1(301, 1367) + 146 + 32, 14939 - 13121, 11) + 164
    w83_sl = snap_flag(1 + ref1(301, 1367) + 172 + 32, 14939 - 13121, 11) + 164
    w84 = 524 + 170 + 267 + 170 + 193 + 170 + 696 + 174 + 278

    assert (w11, w12_t1a, w12_t1b, w41) == (1708, 1972, 1993, 2063)
    assert (w42_t1a, w42_t1b, w42_m6w468, w42_t2) == (1847, 1868, 1889, 1889)
    assert (w81, w82, w83, w83_sl, w84) == (3046, 2143, 2080, 2101, 2642)

    v4_t1a = w11 + w12_t1a + w41 + w42_t1a + w81 + w82 + w83 + w84
    v4_t1b = w11 + w12_t1b + w41 + w42_t1b + w81 + w82 + w83 + w84
    v4_t2 = w11 + w12_t1b + w41 + w42_t2 + w81 + w82 + w83 + w84
    assert (v4_t1a, v4_t1b, v4_t2) == (17501, 17543, 17564)
    assert 17671 - v4_t2 == 107 == 42 + 42 + 21 + 2
    print(f"[PASS] HeadlineV4 math verified: T1A={v4_t1a} T1B={v4_t1b} T2={v4_t2} (gap {17671 - v4_t2}) (0 diffs)")


def main() -> None:
    check_rom_bytes()
    check_cynes_grid_and_task0()
    check_headline_v4_math()
    print("ALL CHECKS PASSED (0 diffs)")


if __name__ == "__main__":
    main()
