"""Third derivation of the room's surface map, with the column offset *not* wrapped.

Buffer column `c` is screen column `c`, and the player's screen column is
`myc = ((x + X_ADDER) >> 4) & 15`, so a cell's offset from the player is `c - myc` in
[-15, 15] -- no modulo.  Earlier variants: `floor_real.py` kept only |off| <= 8 (drops cells
9..15 columns away, up to 240 px), `floor_vs_attested.py` wrapped `((c - myc + 8) % 16) - 8`
(moves those cells 256 px).  This one keeps them where they are.

Checks: (1) one world px never reported at two heights, (2) every TAS grounded frame sits on a
reported surface, (3) the y-aware DP under the map.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'tools', 'endgame'))
sys.path.insert(0, os.path.join(ROOT, 'tools'))

import accel_abs as A          # noqa: E402
import floor_lab as FL         # noqa: E402
import ramp                    # noqa: E402
import terrain2 as T           # noqa: E402
from common import Emu, pads   # noqa: E402

ROWS, COLS = T.ROWS, T.COLS
ENTRY = A.ENTRY_X24
OUT = os.path.join(ROOT, '.cache', 'endgame', 'floor_true.json')


def build2(maxoff=15, wrap=False):
    """world px -> set of standable Player_Y values."""
    ps = pads()
    emu = Emu()
    surf = {}
    for f in range(A.ROOM_HI):
        if f >= A.ROOM_LO:
            n = emu.nes
            page, x = int(n[0x6D]), int(n[0x86])
            buf = [int(n[(T.BUF1 if (page & 1) == 0 else T.BUF2) + i])
                   for i in range(ROWS * COLS)]
            myc = ((x + T.X_ADDER) >> 4) & 15
            off0 = x - 16 * myc          # player's dx inside its own column, -3..12
            for r in range(2, ROWS):
                for c in range(COLS):
                    if buf[r * COLS + c] == 0:
                        continue
                    if buf[(r - 1) * COLS + c] or buf[(r - 2) * COLS + c]:
                        continue
                    off = (((c - myc + 8) % 16) - 8) if wrap else (c - myc)
                    if abs(off) > maxoff:
                        continue
                    surf.setdefault(page * 256 + 16 * c + off0, set()).add(16 * r)
        emu.step(ps[f])
    return surf


def segments(surf):
    out = []
    byy = {}
    for world, hs in surf.items():
        for y in hs:
            byy.setdefault(y, []).append(world - ENTRY // 256)
    for y in sorted(byy):
        xs = sorted(byy[y])
        runs = []
        for v in xs:
            if runs and 0 <= v - runs[-1][1] <= 16:
                runs[-1][1] = v
            else:
                runs.append([v, v])
        for a, b in runs:
            out.append((a, b, y))
    return sorted(out, key=lambda s: (s[2], s[0]))


def main():
    rows = FL.rows_cached()
    for label, kw in (('no wrap, |off|<=15', dict(maxoff=15, wrap=False)),
                      ('no wrap, |off|<=8', dict(maxoff=8, wrap=False)),
                      ('wrapped,   |off|<=8', dict(maxoff=8, wrap=True))):
        surf = build2(**kw)
        conflict = {w: hs for w, hs in surf.items() if len(hs) > 1}
        segs = segments(surf)
        miss = []
        for r in rows:
            if r['state'] != 0:
                continue
            p = r['x24'] >> 8
            hs = {h for w, s in surf.items() if abs(w - p) <= 16 for h in s}
            if r['ypos'] not in hs:
                miss.append((r['frame'], r['x24'], r['ypos'], sorted(hs)))
        print(f'\n== {label}: {len(segs)} segments, {len(conflict)} conflicting px, '
              f'{len(miss)}/{sum(1 for r in rows if r["state"] == 0)} uncovered grounded frames')
        for m in miss[:5]:
            print('   uncovered (frame, x24, y, heights found):', m)
        for a, b, y in segs:
            if -70 <= a <= 700:
                print(f'   Player_Y {y:3d} (foot {y + 32:3d}):  {a}..{b}')
        if not kw['wrap'] and kw['maxoff'] == 15:
            json.dump([[a, b, y] for a, b, y in segs], open(OUT, 'w'))
            segs_abs = [(ENTRY + a * 256, ENTRY + b * 256, y) for a, b, y in segs]

            def hof(model, entry, segs_abs=segs_abs):
                def f(x, segs=segs_abs):
                    return {y for x0, x1, y in segs if x0 <= x <= x1}
                return f, segs_abs
            orig = FL.heights_of
            FL.heights_of = hof
            try:
                traj, _ = FL.dp(rows, 'true')
            finally:
                FL.heights_of = orig
            print(f'   DP: col12={ramp.first_cross(traj, A.THRESH_X24)} '
                  f'col13={ramp.first_cross(traj, 1229568)} final={traj[-1]} '
                  f'(TAS {rows[-1]["x24"]})')


if __name__ == '__main__':
    main()
