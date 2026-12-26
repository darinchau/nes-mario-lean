"""Independent verification for RemainingRooms.lean and HeadlineV2.lean.

Checks every ROM byte slice, PlayerEntrance gravity drop, 1-1 coin vs direct comparison,
1-2 intro/handoff/warp-zone excursion, 8-2 Branch A vs Branch B Bullet Bill glitch,
all five flagpole castle-walk distances, and the exact disjoint 17,671-frame HappyLee
world partition against `super-mario.nes` and `cynes`.
"""
import sys
import os

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _HERE)

import common
from search.nes import Emu


def prg_bytes(prg, addr, n):
    off = addr - 0x8000
    return list(prg[off:off + n])


def entr_step(s):
    y, ysub, vy, mf = s
    ns = ysub + mf
    y1 = y + vy + ns // 256
    ysub1 = ns % 256
    nm = mf + 0x28
    mf0 = nm % 256
    vy0 = vy + nm // 256
    if vy0 >= 5:
        return (y1, ysub1, 4, 0)
    return (y1, ysub1, vy0, mf0)


def vpot_table(nmax):
    vp = [152]
    for _ in range(nmax):
        v = vp[-1]
        vp.append(min(10495, v + (304 if v < 6400 else 456)))
    dp = [0]
    for i in range(nmax):
        dp.append(dp[-1] + 16 * (vp[i + 1] // 256))
    return vp, dp


def vpot_air(air_len, n, brake=False):
    vp = [152]
    for k in range(n):
        v = vp[-1]
        if k < air_len:
            nv = min(6399, v + 304)
        elif k == air_len:
            nv = min(10495, v + 456)
        else:
            nv = min(10495, v + (304 if v < 6400 else 456))
        vp.append(nv)
    if brake:
        for d in range(n + 1):
            vp[n - d] = min(vp[n - d], 255 + (d + 1) * 456)
    return sum(16 * (vp[i + 1] // 256) for i in range(n))


def wmax_left0(m):
    v = 0
    tot = 0
    for _ in range(m):
        v = min(10240, v + 456)
        tot += 16 * ((v + 255) // 256)
    return tot


def dist_cap(vmax, add, n):
    v = 0
    tot = 0
    for _ in range(n):
        v = min(vmax, v + add)
        tot += 16 * (v // 256)
    return tot


def seg_refund(L, n):
    return L + 1 + (23 * n) // 24


def seg_refund3(L, n1, n2, n3):
    return (L + 1 + (n1 - (n1 + 23) // 24)
            + (n2 - (n2 + 23) // 24)
            + (n3 - (n3 + 23) // 24))


def check_rom(prg):
    checks = [
        (0xDE03, [0xA0, 0x34], "AreaChangeTimerData"),
        (0x87F2, [4, 3, 2, 0, 36, 5, 36, 0, 8, 7, 6, 0], "WarpZoneNumbers"),
        (0xBA31, [0x18, 0xE8], "BulletBillXSpdData"),
        (0xBA55, [0xA5, 0x00, 0x69, 0x28, 0xC9, 0x50, 0x90, 0x28], "BulletBillHandler min dist"),
        (0xB443, [0x28, 0x18, 0x10, 0x0C], "MaxRightXSpdData"),
        (0xB072, [0xA4, 0xCE, 0xC0, 0x30, 0x90, 0x6E], "PlayerEntrance y < $30"),
        (0xDDE2, [0xA0, 0x00, 0xAD, 0x1A, 0x07, 0xF0, 0x01, 0xC8], "SideExitPipeEntry page check"),
        (0xA832, [0x38, 0x11, 0x0F, 0x26, 0xAD, 0x40, 0x3D, 0xC7, 0xFD], "Intro $29 stream"),
        (0xAC35 + 150, [0x28, 0x7A], "1-2 ug 4-1 warp pipe"),
        (0xAB05 + 100, [0xF8, 0x11, 0xFA, 0x10], "8-2 cannons at x=3056"),
        (0xAB05 + 116, [0x8D, 0xC1, 0xCF, 0x26], "8-2 pole & castle"),
        (0xA68E + 96, [0x6D, 0xC1, 0xAF, 0x26], "1-1 pole & castle"),
        (0xA537 + 78, [0x1D, 0xC1, 0x5F, 0x26], "4-1 pole & castle"),
        (0xA9FF + 142, [0x8D, 0xC1, 0xCF, 0x26], "8-1 pole & castle"),
        (0xA4CE + 98, [0x6D, 0xC1], "8-3 pole"),
        (0xA4CE + 102, [0xEF, 0x20], "8-3 castle"),
    ]
    for addr, want, name in checks:
        got = prg_bytes(prg, addr, len(want))
        assert got == want, f"ROM mismatch for {name} @ ${addr:04x}: {got} != {want}"

    # Verify no cannon within 2,000 px of flagpole in 1-1, 4-1, 8-1, 8-3
    # (1-1/4-1/8-1 have 0 cannons; 8-3 has 3 cannons, rightmost at x=1376 = 2048 px left of pole 3424!)
    for nm, addr, pole in [("1-1", 0xA68E, 3168), ("4-1", 0xA537, 3600), ("8-1", 0xA9FF, 6016), ("8-3", 0xA4CE, 3424)]:
        i = 2
        pg = 0
        cans = []
        while prg[addr - 0x8000 + i] != 0xFD:
            b0, b1 = prg[addr - 0x8000 + i], prg[addr - 0x8000 + i + 1]
            row = b0 & 0x0F
            col = b0 >> 4
            if b1 & 0x80:
                pg += 1
            if row == 0x0D and not (b1 & 0x40):
                pg = pg if (b1 & 0x80) else (b1 & 0x1F)
            elif row < 0x0C and (b1 & 0x70) == 0x10:
                cans.append(pg * 256 + col * 16)
            i += 2
        if nm in ("1-1", "4-1", "8-1"):
            assert cans == [], f"Unexpected cannon in {nm}: {cans}"
        else:
            assert cans == [288, 544, 1376] and pole - max(cans) == 2048, f"8-3 cannons: {cans}"
    print("[PASS] ROM bytes + cannon distance check (1-1/4-1/8-1: 0 cannons; 8-3: rightmost 1376 = 2048 px away; 0 diffs)")


def check_math():
    _, dp = vpot_table(1400)
    assert dp[1263] < 256 * 3121 <= dp[1264]
    assert seg_refund(401, 1264) == 1613
    assert seg_refund3(401, 358, 84, 234) == 1049
    assert 1049 + 91 + 282 == 1422

    # 1-1 coin air22
    s = (48, 104, 2, 88)
    for k in range(22):
        assert s[0] < 128, f"coin fall hit 128 early at k={k}: {s}"
        s = entr_step(s)
    assert vpot_air(22, 83) < 256 * 168 <= vpot_air(22, 84)

    # 1-2 intro + ug
    assert dist_cap(12 * 256 + 255, 456, 163) < 256 * 120 <= dist_cap(12 * 256 + 255, 456, 164)
    assert vpot_air(33, 1186, brake=True) < (2928 - 40) * 256 <= vpot_air(33, 1187, brake=True)
    assert wmax_left0(37) < 2928 * 256 - (2860 * 256 + 255) <= wmax_left0(38)
    assert vpot_air(33, 1074) < (2676 - 40) * 256
    assert wmax_left0(43) < 2944 * 256 - (2860 * 256 + 255)

    # T0 walks
    assert dist_cap(24 * 256 + 255, 456, 76) < 256 * 105 <= dist_cap(24 * 256 + 255, 456, 77)
    assert dist_cap(24 * 256 + 255, 456, 97) < 256 * 137 <= dist_cap(24 * 256 + 255, 456, 98)

    # 8-2 Branch B
    assert dp[1237] < 256 * 3056 <= dp[1238]
    assert (3425 - 3056) * 256 == 246 * (16 * 24)
    assert seg_refund(401, 1380) == 1724
    assert seg_refund(401, 1484) == 1824

    # HeadlineV2 sums
    lb11b = 1049 + 91 + 282 + 32 + 106
    lb11 = lb11b + 77
    lb12t1 = 151 + 324 + 43 + 1225 + 48
    lb12c = 151 + 324 + 43 + 1257 + 48
    lb41b = 151 + 1779 + 32 + 106
    lb41 = lb41b + 77
    lb42t1, lb42lc, lb42t2 = 1630 + 47, 1656 + 47, 1680 + 47
    lb81b = 151 + 2605 + 32 + 106
    lb81 = lb81b + 77
    lb82b = 151 + 1724 + 32 + 106
    lb82 = 151 + 1801 + 32 + 106
    lb83b = 151 + 1612 + 32 + 106
    lb83 = lb83b + 98
    lb84t1, lb84t2 = 151 + 2619, 151 + 2631
    assert lb11b + lb12t1 + lb41b + lb42t1 + lb81b + lb82b + lb83b + lb84t1 == 16674
    assert lb11 + lb12t1 + lb41 + lb42t1 + lb81 + lb82 + lb83 + lb84t1 == 17080
    assert lb11 + lb12c + lb41 + lb42lc + lb81 + lb82 + lb83 + lb84t1 == 17138
    assert lb11 + lb12c + lb41 + lb42t2 + lb81 + lb82 + lb83 + lb84t2 == 17174
    print("[PASS] RemainingRooms + HeadlineV2 arithmetic checks (0 diffs)")


def check_cynes():
    ps = common.pads()
    emu = Emu()
    entr_checks = {639: "1-1", 2470: "1-2", 6568: "4-2"}
    entr_state = {}
    world_bounds = [
        ("1-1", 195, 1943, 1749, 1637),
        ("1-2", 1944, 3813, 1870, 1823),
        ("4-1", 3814, 6041, 2228, 2145),
        ("4-2", 6042, 7770, 1729, 1727),
        ("8-1", 7771, 10812, 3042, 2971),
        ("8-2", 10813, 12955, 2143, 2090),
        ("8-3", 12956, 15056, 2101, 1999),
        ("8-4", 15057, 17865, 2809, 2782),
    ]
    w_seen = {}
    bb_spawn = None
    wz_lock = None
    coin_cat = None

    for f in range(common.AXE_FRAME + 1):
        r = emu.ram()
        if f in entr_checks:
            entr_state[f] = (32, 0, 0, 0)
            s = entr_state[f]
            assert (int(r[0x00CE]), int(r[0x0416]), int(r[0x009F]), int(r[0x0433])) == s, (
                f"entr init mismatch at f={f}: {(int(r[0x00CE]), int(r[0x0416]), int(r[0x009F]), int(r[0x0433]))} != {s}"
            )
        for base in list(entr_state):
            if base < f <= base + 15:
                entr_state[base] = entr_step(entr_state[base])
                got = (int(r[0x00CE]), int(r[0x0416]), int(r[0x009F]), int(r[0x0433]))
                assert got == entr_state[base], f"entr step mismatch f={f}: {got} != {entr_state[base]}"
        if f == 766:
            coin_cat = int(r[0x06DE])
            assert coin_cat == 160, f"1-1 coin pipe cat={coin_cat} != 160"
            assert int(r[0x071A]) == 0, "1-1 coin pipe ScreenLeft_PageLoc != 0"
        if f == 3720:
            wz_lock = (int(r[0x071A]) * 256 + int(r[0x071C]), int(r[0x0723]), int(r[0x06D6]),
                       int(r[0x006D]) * 256 + int(r[0x0086]))
            assert wz_lock == (2816, 1, 4, 2944), f"1-2 warp lock mismatch: {wz_lock}"
        if f == 3765:
            px = int(r[0x006D]) * 256 + int(r[0x0086])
            assert 2852 <= px <= 2863, f"1-2 exit pipe px={px}"
        if f == 12224:
            e0id = int(r[0x0016])
            e0x = int(r[0x006E]) * 256 + int(r[0x0087])
            px = int(r[0x006D]) * 256 + int(r[0x0086])
            bb_spawn = (e0id, e0x, px)
            assert e0id == 0x33 and e0x == 3056 and px >= 3096, f"8-2 BB spawn mismatch: {bb_spawn}"
        if f == 12474:
            e0x = int(r[0x006E]) * 256 + int(r[0x0087])
            assert e0x == 3426, f"8-2 BB hit x={e0x} != 3426"
        if f == 12476:
            assert int(r[0x0746]) == 2 and int(r[0x0490]) == 0xFE, (
                f"8-2 T0 glitch mismatch: stf={int(r[0x0746])}, col={int(r[0x0490]):02x}"
            )
        if f in (195, 1944, 3814, 6042, 7771, 10813, 12956, 15057):
            w_seen[f] = (int(r[0x075F]) + 1, int(r[0x075C]) + 1)
        if f == common.AXE_FRAME:
            emu.step(ps[f])
            r_end = emu.ram()
            assert int(r_end[0x0770]) == 2 and int(r_end[0x075F]) == 7, (
                f"axe end mismatch: op={int(r_end[0x0770])} w={int(r_end[0x075F])}"
            )
            break
        emu.step(ps[f])

    assert sum(w[3] for w in world_bounds) == 17671
    for nm, a, b, tas, lb in world_bounds:
        assert b - a + 1 == tas
        assert lb <= tas, f"{nm}: lb={lb} > tas={tas}"
    assert w_seen[195] == (1, 1) and w_seen[1944] == (1, 2) and w_seen[3814] == (4, 1)
    assert w_seen[6042] == (4, 2) and w_seen[7771] == (8, 1) and w_seen[10813] == (8, 2)
    assert w_seen[12956] == (8, 3) and w_seen[15057] == (8, 4)
    print(f"[PASS] cynes replay checks (entr 3/3 byte-exact, 1-1 coin cat={coin_cat}, 1-2 wz={wz_lock}, 8-2 BB={bb_spawn}, 8/8 worlds exact = 17671, 0 diffs)")


def main():
    rom = open(common.ROM, "rb").read()
    prg = rom[16:16 + 0x8000]
    check_rom(prg)
    check_math()
    check_cynes()
    print("ALL CHECKS PASSED (0 diffs)")


if __name__ == "__main__":
    main()
