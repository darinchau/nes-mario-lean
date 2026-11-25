"""L1 -- which relaxation gives which bound for the 8-4 final room?

Reproduces the note's 258 / 271 / 277 / 278 ladder from one DP, so the handoff's
"proven 271 vs envelope 277 vs TAS 278" can be attributed to specific
assumptions.  Conventions: the TAS room is 279 *played* frames (state_at(17588)
.. the frame that sets OperMode=2 at 17866); the note's "room length" is the
difference, 17866 - 17588 = 278.
"""
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, _HERE)

import accel_abs  # noqa: E402
import ramp  # noqa: E402
from accel_abs import AIR, GROUND, THRESH_X24, load_csv  # noqa: E402

ORIG_LATCH = accel_abs.latch


def latch_cap40_in_air(mode, lr, b, down, xabs, rtmr, facing, md, ges, area):
    """Relaxation: grant the cap-40 index in the air even below xabs 25."""
    return ORIG_LATCH(mode, lr, b, down, 40 if mode == AIR else xabs, rtmr,
                      facing, md, ges, area)


def report(tag, traj, tas=None):
    t = ramp.first_cross(traj)
    s = f'{tag:38s} first x24 >= {THRESH_X24}: played frames {t}'
    if t is not None:
        s += f'  (room length {t - 1}, x = {traj[t]})'
    print(s)
    return t


def main():
    rows = load_csv()
    modes = ramp.sched_eff(rows)
    tas = [r['x24'] for r in rows] + [rows[-1]['p_x24']]
    print(f'room: {len(rows)} played frames, entry x24 {ramp.ENTRY_X24}, '
          f'threshold {THRESH_X24}')
    print(f'TAS: {ramp.first_cross(tas)} played frames, '
          f'x at crossing {tas[ramp.first_cross(tas)]}\n')
    print('--- exact map (this note) ---')
    report('TAS schedule (forced)', ramp.dp(rows))
    report('free schedule (any modes)', ramp.dp(rows, free=True))
    report('free after entry jump (frames 3+)', ramp.dp(rows, free=3))
    print('\n--- relaxed map: cap-40 granted in the air below xabs 25 ---')
    accel_abs.latch = latch_cap40_in_air
    report('TAS schedule', ramp.dp(rows))
    report('free schedule', ramp.dp(rows, free=True))
    report('free after entry jump (frames 3+)', ramp.dp(rows, free=3))
    accel_abs.latch = ORIG_LATCH


if __name__ == '__main__':
    main()
