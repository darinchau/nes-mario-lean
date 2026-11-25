"""Differential test 3/3: does the ROM rise by no more than `jump_apex_le` allows?

`sweep.py` validates the per-frame vertical law; this script validates its *integral*, the apex bound
proved in `NesMario/Bounds/Jump.lean`.  Units: the harness tracks

    y24 = Player_Y_HighPos($00b5) * 65536 + Player_Y_Position($00ce) * 256 + Player_YMF_Dummy($0416)

i.e. 1 pixel = 256 units and 1 subpixel (1/16 px) = 16 units.  `lemmodel.mv` gives the same units.

    rise A d n = SUM_{k<n} (A - k*d)      A = 256*|Y_Speed| at takeoff, d = the $0709 force byte
    rise 1024 32 32 = 16896  ( 66.0 px)   slow jump, A held              (JumpMForceData $b424[0..1] = 20)
    rise 1024 30 35 = 17990  ( 70.3 px)   slow jump, weak force row      (JumpMForceData[2] = 1e)
    rise 1280 40 32 = 21120  ( 82.5 px)   running jump, A held           (JumpMForceData[3..4] = 28)
    jump_apex_le : rise A d n <= 21120     (A <= 1024 & d >= 30, or A <= 1280 & d >= 40)
    jumpspring   : rise 3072 32 96 = 148992   ($b8ef writes Y_Speed := $f4 = -12)

The airborne frames are split at every *impulse*: a frame on which `Y_Speed` was rewritten more
negative than the previous frame's value (gravity can only ever add +1 per frame, so such a rewrite
is `InitJS`, a stomp bounce `SBnce $d9f1`, or a jumpspring).  Within one impulse the rise is
monotone up then down, so `y24(start) - min y24` over the segment is the rise the bound talks about.

Usage: python tools/lemtest/apex.py [movie.fm2]
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))

from fm2 import parse_fm2
from replay import boot
import lemmodel as M

ROOT = os.path.join(HERE, '..', '..')
DEFAULT_MOVIE = os.path.join(ROOT, 'happylee_4m54_032_official.fm2')
A = M.ADDR


def s8(b):
    return b - 256 if b >= 128 else b


def bound(a, d):
    """`rise a d n` maximised over n; the Lean recursion stops at 0 by itself."""
    n = total = 0
    while a - n * d > 0:
        total += a - n * d
        n += 1
    return total


def main():
    movie = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_MOVIE
    fr = parse_fm2(movie)
    nes = boot()

    def y24():
        return nes[A['yhigh']] * 65536 + nes[A['ypos']] * 256 + nes[A['dummy']]

    segs, cur, prev_v = [], None, 0
    for i in range(len(fr)):
        _, pad = fr[i]
        pre_oper, pre_area = nes[A['oper_mode']], nes[A['area_type']]
        nes.controller = pad
        pre_y = y24()
        nes.step()
        st = nes[A['state']]
        v = s8(nes[A['yspd']])
        airborne = pre_oper == 1 and pre_area != 0 and nes[A['jsanim']] == 0 and st in (1, 2)
        if not airborne:
            if cur is not None:
                segs.append(cur)
                cur = None
        else:
            if cur is None or v < prev_v:
                if cur is not None:
                    segs.append(cur)
                cur = {'frame': i, 'v0': v, 'y0': pre_y, 'lo': pre_y,
                       'fmin': nes[A['vforce']]}
            cur['lo'] = min(cur['lo'], pre_y, y24())
            cur['fmin'] = min(cur['fmin'], nes[A['vforce']])
        prev_v = v
    if cur is not None:
        segs.append(cur)

    worst, rows, drops = 0, [], 0
    for s in segs:
        rise = s['y0'] - s['lo']
        a = 256 * abs(s['v0'])
        d = max(s['fmin'], 30)                    # weakest deceleration => largest bound
        b = bound(a, d)
        if a == 0:
            # a drop / ledge segment: no impulse at its start (the rise belongs to whatever
            # happened before it), so it is not a jump window -- counted, not checked.
            drops += 1
            continue
        worst = max(worst, rise)
        rows.append((rise, b, a, d, s['frame']))
    rows.sort(reverse=True)
    overr = [r for r in rows if r[0] > r[1] + 1280]   # + warm-up frame at the old speed (<= 5 px)
    over = len(overr)
    for rise, b, a, d, f in overr[:6]:
        print('  OVER rise %6d > %6d + 1280 (A=%4d d=%3d) first frame %5d'
              % (rise, b, a, d, f))
    print('lemtest/apex: %d/%d impulses within bound (max rise %d <= %d = 21120 + 1280, %.1f px;'
          ' %d drop segments)' % (len(rows) - over, len(rows), worst, 22400, worst / 256.0, drops))
    for rise, b, a, d, f in rows[:8]:
        print('  rise %6d vs bound %6d + 1280 (A=%4d d=%3d, %.1f px) first frame %5d'
              % (rise, b, a, d, rise / 256.0, f))
    return 0 if over == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
