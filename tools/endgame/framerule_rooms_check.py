#!/usr/bin/env python3
"""Verify EndLevelCoupling.lean (Task 3, Rung A2) and FrameRuleRooms.lean (F-7 flagpole
trigger, vPot cold-start bound, frame-rule impossibility) against super-mario.nes and cynes.

Usage:
  $env:PYTHONUTF8="1"; python tools/endgame/framerule_rooms_check.py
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


def check_rom_constants() -> None:
    rom = pathlib.Path(os.path.join(ROOT, "super-mario.nes")).read_bytes()
    checks = {
        "GameTimerData ($912D)": (0x912D, [0x20, 0x04, 0x03, 0x02]),
        "ResGTCtrl ($B786)": (0xB786, [0xA9, 0x18, 0x8D, 0x87, 0x07]),
        "AwardGameTimerPoints ($D312)": (0xD312, [0xAD, 0xF8, 0x07, 0x0D, 0xF9, 0x07, 0x0D, 0xFA, 0x07, 0xF0, 0xF1]),
        "CastleObj flag init ($9860)": (0x9860, [0xA9, 0x90, 0x95, 0xCF, 0xA9, 0x31, 0x95, 0x16]),
        "RaiseFlagSetoffFworks ($D34E)": (0xD34E, [0xB5, 0xCF, 0xC9, 0x72, 0x90, 0x05, 0xD6, 0xCF]),
        "DrawFlagSetTimer ($D399)": (0xD399, [0xA9, 0x06, 0x9D, 0x96, 0x07, 0xEE, 0x46, 0x07]),
        "HandleClimbing ($DE2E)": (0xDE2E, [0xA4, 0x04, 0xC0, 0x06, 0x90, 0x04, 0xC0, 0x0A, 0x90, 0x01, 0x60, 0xC9, 0x24]),
        "BlockBuffer_X_Adder ($E3B0)": (0xE3B0, [0x08, 0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D, 0x08,
                                                 0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D, 0x08, 0x03]),
    }
    for name, (addr, expected) in checks.items():
        got = prg_bytes(rom, addr, len(expected))
        assert got == expected, f"ROM mismatch {name}: got {got}, expected {expected}"

    hdr_addrs = [
        ("1-1", 0xA68E, 0x50, 401),
        ("4-1", 0xA537, 0x52, 401),
        ("8-1", 0xA9FF, 0x92, 301),
        ("8-2", 0xAB05, 0x50, 401),
        ("8-3", 0xA4CE, 0x90, 301),
    ]
    gtd = prg_bytes(rom, 0x912D, 4)
    for lvl, addr, exp_b0, exp_lim in hdr_addrs:
        b0 = prg_bytes(rom, addr, 1)[0]
        assert b0 == exp_b0, f"Header mismatch {lvl}: 0x{b0:02x} != 0x{exp_b0:02x}"
        gts = (b0 >> 6) & 3
        lim = gtd[gts] * 100 + 1
        assert lim == exp_lim, f"Timer limit mismatch {lvl}: {lim} != {exp_lim}"

    # Verify max BlockBuffer_X_Adder == 13
    assert max(prg_bytes(rom, 0xE3B0, 16)) == 13
    print("[PASS] ROM constants & 5 flagpole area headers verified (0 diffs)")


def compute_vpot_table(max_k: int = 2500):
    v = 152
    vs = [v]
    dp = [0]
    d = 0
    for _ in range(1, max_k + 1):
        v = min(40 * 256 + 255, v + (304 if v < 25 * 256 else 456))
        d += 16 * (v >> 8)
        vs.append(v)
        dp.append(d)
    assert vs[21] == 6536 and vs[30] == 10495 and dp[30] == 9296
    return vs, dp


def exact_dp_bound(D: int) -> int:
    """Exact 2-state X_Physics DP (no terrain, free state in {0,1}, starting v=0, diff=True)."""
    front = {(0, True): 0}
    target = D * 256
    t = 0
    while True:
        t += 1
        nxt = {}

        def push(nv: int, ndiff: bool, nd: int) -> None:
            nv = min(40 * 256 + 255, nv)
            k = (nv, ndiff)
            if nd > nxt.get(k, -1):
                nxt[k] = nd

        for (v, diff), d in front.items():
            if (v >> 8) >= 25:
                nv = min(40 * 256 + 255, v + 456)
                push(nv, True, d + 16 * (nv >> 8))
            elif diff:
                nv1 = min(24 * 256 + 255, v + 304)
                push(nv1, True, d + 16 * (nv1 >> 8))
                nv2 = min(40 * 256 + 255, v + 456)
                push(nv2, False, d + 16 * (nv2 >> 8))
            else:
                nv1 = min(40 * 256 + 255, v + 228)
                push(nv1, False, d + 16 * (nv1 >> 8))
                nv2 = min(24 * 256 + 255, v + 152)
                push(nv2, True, d + 16 * (nv2 >> 8))

        front = {}
        for ndiff in (True, False):
            pts = sorted([(v, d) for (v, df), d in nxt.items() if df == ndiff], reverse=True)
            best_d = -1
            for v, d in pts:
                if d > best_d:
                    front[(v, ndiff)] = d
                    best_d = d
        if any(d >= target for d in front.values()):
            return t


def check_vpot_and_dp() -> None:
    _, dp = compute_vpot_table()
    legs = [
        ("1-1(1)", 856, 358, 368),
        ("1-1c", 168, 83, 111),
        ("1-1(2)", 545, 234, 240),
        ("1-2ug", 2792, 1133, 1280),
        ("4-1", 3553, 1437, 1443),
        ("8-1", 5969, 2404, 2411),
        ("8-2", 3409, 1380, 1496),
        ("8-3", 3377, 1367, 1367),
    ]
    for name, D, exp_b, tas in legs:
        b_pot = next(k for k in range(len(dp)) if dp[k] >= 256 * D)
        b_dp = exact_dp_bound(D)
        assert b_pot == exp_b, f"vPot mismatch {name}: {b_pot} != {exp_b}"
        assert b_dp == exp_b, f"2-state DP mismatch {name}: {b_dp} != {exp_b}"
        assert b_pot <= tas, f"Bound exceeds TAS on {name}: {b_pot} > {tas}"
        print(f"  {name:7s}: D={D:4d}  vPot={b_pot:4d}  DP={b_dp:4d}  TAS={tas:4d}  gap={tas - b_pot:3d}")

    # Headline arithmetic checks matching EndLevelCoupling.lean & FrameRuleRooms.lean
    def ref1(L: int, n: int) -> int:
        return L + 1 + (23 * n) // 24

    def ref3(L: int, a: int, b: int, c: int) -> int:
        return L + 1 + (a - (a + 23) // 24) + (b - (b + 23) // 24) + (c - (c + 23) // 24)

    f16_a2 = (ref3(401, 352, 77, 224) - 653) + (ref1(401, 1428) - 1428) + (ref1(301, 2394) - 2394) + (ref1(401, 1370) - 1370) + (ref1(301, 1357) - 1357)
    assert f16_a2 == 1506
    assert 13322 + 160 + f16_a2 == 14988

    f7_a2 = (ref3(401, 352, 77, 228) - 657) + (ref1(401, 1431) - 1431) + (ref1(301, 2398) - 2398) + (ref1(401, 1374) - 1374) + (ref1(301, 1361) - 1361)
    assert f7_a2 == 1506
    assert 13322 + 19 + 160 + f7_a2 == 15007

    k_other = (11735 - (352 + 77 + 224 + 1428 + 2394 + 1370 + 1357)) + 6
    f_sum = ref3(401, 358, 83, 234) + ref1(401, 1437) + ref1(301, 2404) + ref1(401, 1380) + ref1(301, 1367)
    assert (k_other, f_sum) == (4539, 8768)
    assert k_other + f_sum + 530 + 1057 + 160 == 15054
    print("[PASS] vPot == 2-state X_Physics DP on 8/8 legs; totals 14988 / 15007 / 15054 verified")


def check_cynes_tas() -> None:
    ps = C.pads()
    emu = C.Emu()

    _, dp = compute_vpot_table()
    flag_cols = {"1-1": 3168, "4-1": 3600, "8-1": 6016, "8-2": 3456, "8-3": 3424}
    limits = {"1-1": 401, "4-1": 401, "8-1": 301, "8-2": 401, "8-3": 301}

    grabs = {}
    t2_start = {}
    t3_start = {}
    t4_start = {}
    t5_start = {}
    prev_ges = None
    prev_sft = None
    segs = []
    cur = None

    for f in range(15250):
        r = C.ram_of(emu.save())
        op = int(r[0x0770])
        ot = int(r[0x0772])
        ges = int(r[0x000E])
        sft = int(r[0x0746])
        w = int(r[0x075F]) + 1
        lv = int(r[0x075C]) + 1
        ar = int(r[0x0760])
        key = f"{w}-{lv}"
        x = int(r[0x006D]) * 256 + int(r[0x0086])
        xsub = int(r[0x0400])
        yhi = int(r[0x00B5])
        y = int(r[0x00CE])
        vx = int(r[0x0057])
        vx_s = vx if vx < 128 else vx - 256
        fac = int(r[0x0033])
        md = int(r[0x0045])
        rspd = int(r[0x0703])
        itc = int(r[0x077F])
        gtc = int(r[0x0787])
        gt = int(r[0x07F8]) * 100 + int(r[0x07F9]) * 10 + int(r[0x07FA])
        eids = [int(r[0x0016 + i]) for i in range(6)]
        sf_y = int(r[0x00CF + eids.index(0x31)]) if 0x31 in eids else None

        active = (f >= 195 and op == 1 and ot == 3 and ges == 8 and yhi < 2)
        if active and (cur is None or cur["key"] != (key, ar)):
            if cur is not None:
                segs.append(cur)
            cur = {
                "key": (key, ar), "f0": f, "f1": f, "n": 1,
                "x0": x, "x0_sub": x * 256 + xsub,
                "gt0": gt, "gtc0": gtc, "gt1": gt, "gtc1": gtc,
                "vx0": vx_s, "fac0": fac, "md0": md, "rspd0": rspd,
                "max_excess": 0,
            }
        elif active:
            cur["f1"] = f
            cur["n"] += 1
            cur["gt1"] = gt
            cur["gtc1"] = gtc
            k = f - cur["f0"]
            adv = (x * 256 + xsub) - cur["x0_sub"]
            if adv > dp[k]:
                cur["max_excess"] = max(cur["max_excess"], adv - dp[k])
        elif cur is not None:
            segs.append(cur)
            cur = None

        if key in flag_cols and ges in (4, 5) and prev_ges not in (4, 5):
            grabs[key] = (f, x, y, ges, gt, gtc, sf_y, itc)
        if key in flag_cols and ges == 5 and prev_sft != sft:
            if sft == 2 and key not in t2_start:
                t2_start[key] = (f, gt, sf_y, itc)
            elif sft == 3 and key not in t3_start:
                t3_start[key] = (f, sf_y, itc)
            elif sft == 4 and key not in t4_start:
                t4_start[key] = (f, sf_y, itc)
            elif sft == 5 and key not in t5_start:
                t5_start[key] = (f, itc)

        prev_ges = ges
        prev_sft = sft
        emu.step(ps[f])
    if cur is not None:
        segs.append(cur)

    # Check all 8 dry-land legs entry state & pointwise x <= x0 + dPot(k)
    expected_segs = [
        ("1-1", 0, 196, 368, 40),
        ("1-1", 0, 655, 111, 24),
        ("1-1", 0, 1048, 240, 2616),
        ("1-2", 2, 2486, 1280, 40),
        ("4-1", 0, 3981, 1443, 40),
        ("8-1", 0, 7933, 2411, 40),
        ("8-2", 1, 10979, 1496, 40),
        ("8-3", 2, 13122, 1367, 40),
    ]
    for exp_k, exp_ar, exp_f0, exp_n, exp_x0 in expected_segs:
        s = next(ss for ss in segs if ss["key"] == (exp_k, exp_ar) and ss["f0"] == exp_f0)
        assert s["n"] == exp_n, f"Seg length mismatch {exp_k}: {s['n']} != {exp_n}"
        assert s["x0"] == exp_x0, f"Seg x0 mismatch {exp_k}: {s['x0']} != {exp_x0}"
        assert (s["vx0"], s["fac0"], s["md0"], s["rspd0"]) == (0, 1, 0, 0), f"Entry state mismatch {exp_k}: {s}"
        assert s["max_excess"] == 0, f"vPot violated on {exp_k}@{exp_f0}: excess={s['max_excess']}"
        # Verify exact RunGameTimer tick count & GameTimerCtrlTimer remainder!
        ticks = s["gt0"] + 1 - s["gt1"]
        exp_ticks = (s["n"] + 23) // 24
        exp_gtc1 = 24 - ((s["n"] - 1) % 24)
        assert ticks == exp_ticks, f"Tick mismatch {exp_k}@{exp_f0}: {ticks} != {exp_ticks}"
        assert s["gtc1"] == exp_gtc1, f"GTC mismatch {exp_k}@{exp_f0}: {s['gtc1']} != {exp_gtc1}"
    print("[PASS] 8/8 dry-land segments: entry state, pointwise x <= x0 + dPot(k), tick count, and gtc remainder exact (0 diffs)")

    # Check all 5 flagpoles: grab x = F - 7, task 2 = gt + 1, task 3 = 32 ($90 -> $71), task 4 = itc + 106
    for key, F in flag_cols.items():
        gf, gx, gy, gges, ggt, ggtc, gsfy, gitc = grabs[key]
        assert gx == F - 7, f"Flagpole grab x mismatch {key}: {gx} != {F - 7}"
        assert gsfy == 0x90, f"StarFlag init Y mismatch {key}: {gsfy} != 0x90"
        t2f, t2gt, t2sfy, _ = t2_start[key]
        t3f, t3sfy, _ = t3_start[key]
        t4f, t4sfy, t4itc = t4_start[key]
        t5f, _ = t5_start[key]
        assert t2gt == ggt and t2sfy == 0x90
        assert t3f - t2f == ggt + 1, f"Task 2 mismatch {key}: {t3f - t2f} != {ggt + 1}"
        assert t3sfy == 0x90 and t4sfy == 0x71 and t4f - t3f == 32, f"Task 3 mismatch {key}: {t4f - t3f}"
        assert t5f - t4f == t4itc + 106, f"Task 4 mismatch {key}: {t5f - t4f} != {t4itc + 106}"
        assert 106 <= t5f - t4f <= 126
        print(f"  {key}: grab f={gf} x={gx} (F-7) y={gy:3d} ges={gges} gt={ggt} | T2={t3f-t2f} T3={t4f-t3f} (0x{t3sfy:02x}->0x{t4sfy:02x}) T4={t5f-t4f} (itc={t4itc}+106)")

    print("[PASS] 5/5 flagpoles verified: F-7 trigger, T2=gt+1, T3=32 (0x90->0x71), T4=itc+106 (0 diffs)")


def main() -> None:
    check_rom_constants()
    check_vpot_and_dp()
    check_cynes_tas()
    print("ALL CHECKS PASSED (0 diffs)")


if __name__ == "__main__":
    main()
