"""PASS/FAIL for every measured claim in notes/57-obstruction.md.

Usage: python tools/route/recheck57.py
Exit code 0 iff all claims hold.  Replays the TAS to frame ~6940 once (~12 s).
"""
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

import bounds_level as BL            # noqa: E402
from replay import boot              # noqa: E402
from fm2 import parse_fm2            # noqa: E402
import rommap                        # noqa: E402

ROOT = os.path.dirname(os.path.dirname(_HERE))
FM2 = os.path.join(ROOT, 'happylee_4m54_032_official.fm2')
PTR = 0x41

XPG, XPOS, YPOS, YHIGH, VX, CB, TMR, TC, AREA = (0x006D, 0x0086, 0x00CE, 0x00B5, 0x0057,
                                                 0x0490, 0x0785, 0x0727, 0x074E)
PCF = 0x03A2          # PlatformCollisionFlag, 6 slots
FAILED = []


def check(name, got, want):
    ok = got == want
    if not ok:
        FAILED.append(name)
    print(f'  {"ok  " if ok else "FAIL"} {name:<52} {got!r}' + ('' if ok else f'  (want {want!r})'))


def rows(buf, base, r, n=16):
    return [buf[base + r * 16 + c] for c in range(n)]


def main():
    at, runs = rommap.terrain_runs(PTR)
    print(f'ROM terrain decode (ptr 0x{PTR:02x}, area_type {at})')
    check('area type 2 (underground)', at, 2)
    band = [r for r in runs if r[0] == 480]
    check('a TerrainControl run starts at x=480', bool(band), True)
    check('that run spans x 480..768', (band[0][0], band[0][1]), (480, 768))
    check('its TerrainControl is $0b', band[0][2], 0x0B)
    col = rommap.terrain_column(0x0B, 2)
    check('$0b fills rows 0-3 and 7-12',
          [r for r, m in enumerate(col) if m is not None], [0, 1, 2, 3, 7, 8, 9, 10, 11, 12])
    check('$0b free rows are 4,5,6 = y 96..143',
          [r for r, m in enumerate(col) if m is None], [4, 5, 6])
    check('band metatiles: rock $52 / ground $54',
          [col[7], col[10], col[11], col[12]], [0x52, 0x52, 0x54, 0x54])
    check('$02 (after the band) fills only 0,11,12',
          [r for r, m in enumerate(rommap.terrain_column(0x02, 2)) if m is not None], [0, 11, 12])

    print('emulator replay (frames 6550..6940)')
    fr = parse_fm2(FM2)
    nes = boot()
    trans, pcf_bad, cb_fd_missing, tc_wrong, grid = [], [], [], [], {}
    stall = []
    for i, (_, m) in enumerate(fr):
        nes.controller = m
        nes.step()
        f = i + 1
        if f < 6550:
            continue
        if f > 6940:
            break
        if f > 6550 and nes[TC] != prev_tc:
            trans.append((f, nes[TC], nes[0x0725], nes[0x0726]))
        prev_tc = nes[TC]
        if 6560 <= f <= 6683 and nes[TC] != 0x04:
            tc_wrong.append(f)
        if 6566 <= f <= 6932 and any(nes[PCF + s] for s in range(6)):
            pcf_bad.append(f)
        if 6806 <= f <= 6935 and nes[CB] != 0xFD:
            cb_fd_missing.append(f)
        if 6785 <= f <= 6842 and nes[VX] == 40:
            stall.append(f)
        if f == 6860:
            snap = [nes[b + o] for b in (0x0500, 0x05D0) for o in range(0xD0)]
            grid = snap
            y, x = nes[YHIGH] * 256 + nes[YPOS], nes[XPG] * 256 + nes[XPOS]
        if f in (6785, 6843, 6935, 6936):
            stall.append((f, nes[XPG] * 256 + nes[XPOS], nes[VX], nes[CB]))

    got = {t[0]: t[1] for t in trans}
    check('TerrainControl stays $04 from 6560 to 6683', tc_wrong, [])
    check('TerrainControl $04 -> $0b at frame 6684', (6684 in got and got[6684]), 0x0B)
    check('TerrainControl $0b -> $02 at frame 6839', (6839 in got and got[6839]), 0x02)
    check('PlatformCollisionFlag == 0 on every frame 6566..6932', pcf_bad, [])
    check('CollisionBits == $fd on every frame 6806..6935 (inside the band)', cb_fd_missing, [])
    check('VX never reaches 40 inside 6785..6842 (the stall)',
          [f for f in stall if isinstance(f, int)], [])

    b1 = grid[:0xD0]
    check('f=6860 buffer $0500 rows r07..r10 all $52',
          [set(rows(b1, 0, r)) for r in range(7, 11)], [{0x52}] * 4)
    check('f=6860 buffer $0500 rows r04..r06 all $00',
          [set(rows(b1, 0, r)) for r in range(4, 7)], [{0x00}] * 3)
    check('f=6860 buffer $0500 rows r11,r12 all $54',
          [set(rows(b1, 0, r)) for r in (11, 12)], [{0x54}, {0x54}])
    check('f=6860 player y is 176, i.e. inside rows 9/10', y & 0xFF, 176)

    tail = [t for t in stall if isinstance(t, tuple)]
    d = {t[0]: t for t in tail}
    check('f=6785 x=468 v=0 CollisionBits=$fe', (d[6785][1], d[6785][2], d[6785][3]), (468, 0, 0xFE))
    check('f=6843 x=534 v=40 (back at cap)', (d[6843][1], d[6843][2]), (534, 40))
    check('f=6935 CollisionBits=$fd (still inside the band)', d[6935][3], 0xFD)
    check('f=6936 x=767 CollisionBits=$ff (band ends)', (d[6936][1], d[6936][3]), (767, 0xFF))

    print('bound arithmetic')
    check('underground: 525 + 45-frame stall floor', 525 + 45, 570)
    check('controlled leg: 570 + 442', 570 + 442, 1012)
    check('controlled slack vs TAS 1064', 1064 - 1012, 52)
    check('underground slack vs TAS 588', 588 - 570, 18)

    print()
    if FAILED:
        print(f'FAILED: {len(FAILED)} claim(s): {FAILED}')
        return 1
    print('ALL CLAIMS OK')
    return 0


if __name__ == '__main__':
    sys.exit(main())
