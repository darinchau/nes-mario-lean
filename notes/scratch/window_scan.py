"""How much foot-160 floor does it take to buy the 278th frame?

On top of the real surface map, add a standable surface at `Player_Y = 128` (foot 160, the height
of the room's raised middle platform) over a window and find the window that flips 279 -> 278.
Reports the smallest window (in px past `roomEntryX24`) that buys a frame, separately for windows
anchored at the entry and at the axe end, plus a bisection of the critical length.

Units: `floor_real.json` holds `(d0, d1, y)` in x24 units, `d = x24 - roomEntryX24`.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'tools', 'endgame'))
sys.path.insert(0, os.path.join(ROOT, 'tools'))

import accel_abs as A      # noqa: E402
import floor_lab as FL     # noqa: E402
import ramp                # noqa: E402

ENTRY = A.ENTRY_X24
COL13 = 1229568
X = 256                      # x24 units per px
RAW = json.load(open(os.path.join(ROOT, '.cache', 'endgame', 'floor_real.json')))
BASE = [(ENTRY + a, ENTRY + b, y) for a, b, y in RAW]
_orig = FL.heights_of


def run(d0, d1, rows):
    segs = BASE + [(ENTRY + d0, ENTRY + d1, 128)]

    def hof(model, entry):
        def f(x, segs=segs):
            return {y for x0, x1, y in segs if x0 <= x <= x1}
        return f, segs
    FL.heights_of = hof
    try:
        traj, _ = FL.dp(rows, 'dummy')
        return ramp.first_cross(traj, COL13), traj[-1]
    finally:
        FL.heights_of = _orig


def main():
    rows = FL.rows_cached()
    print('128-window anchored at the entry, [0, w] px:')
    for w in range(0, 361, 24):
        c, f = run(0, w * X, rows)
        print(f'  w={w:4d} px  col13={c}  final={f}')
    print('128-window ending at the last floor, [w, 700] px:')
    for w in range(300, 701, 25):
        c, f = run(w * X, 700 * X, rows)
        print(f'  w={w:4d} px  col13={c}  final={f}')
    print('bisect: smallest [0, w] that buys 278')
    lo, hi = 0, 360
    while hi - lo > 1:
        mid = (lo + hi) // 2
        c, _ = run(0, mid * X, rows)
        if c == 278:
            hi = mid
        else:
            lo = mid
    print(f'  w*={hi} px   (278 at {hi}, 279 at {lo})')
    print('bisect: smallest [w, 700] that buys 278')
    lo, hi = 300, 700
    while hi - lo > 1:
        mid = (lo + hi) // 2
        c, _ = run(mid * X, 700 * X, rows)
        if c == 278:
            lo = mid
        else:
            hi = mid
    print(f'  w*={lo} px   (278 at {lo}, 279 at {hi})')


if __name__ == '__main__':
    main()
