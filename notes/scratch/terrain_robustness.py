"""Is the 279 bound robust to *adding* floor to the real map?

Sound direction for an upper bound: granting extra standable surfaces can only increase
reachability, so `279` under a superset floor says the answer does not lean on that surface.

Also reports `max lead over the TAS` -- how much the envelope's best line beats the TAS line at
any single frame (0 = the DP's optimum *is* the TAS line).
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
EVERY = 1 << 40   # x24 units: far beyond the room, i.e. "everywhere"
RAW = json.load(open(os.path.join(ROOT, '.cache', 'endgame', 'floor_real.json')))
BASE = [(ENTRY + a, ENTRY + b, y) for a, b, y in RAW]
_orig = FL.heights_of


def run(extra, label, rows=None):
    segs = BASE + [(ENTRY + a, ENTRY + b, y) for a, b, y in extra]

    def hof(model, entry):
        def f(x, segs=segs):
            return {y for x0, x1, y in segs if x0 <= x <= x1}
        return f, segs
    FL.heights_of = hof
    try:
        rows = rows or FL.rows_cached()
        traj, _ = FL.dp(rows, 'dummy')
        lead = max(traj[t] - rows[t]['x24'] for t in range(len(rows)))
        print(f'{label:30s} col13={str(ramp.first_cross(traj, COL13)):5s} final={traj[-1]} lead={lead}')
    finally:
        FL.heights_of = _orig


def main():
    rows = FL.rows_cached()
    run([], 'real', rows)
    for h in range(64, 256, 16):
        run([(0, EVERY, h)], f'real + h={h} (all x)', rows)
    run([(0, EVERY, h) for h in range(64, 256, 16)], 'real + every height', rows)
    run([(0, EVERY, h) for h in range(16, 256, 16)], 'real + every height 16..', rows)


if __name__ == '__main__':
    main()
