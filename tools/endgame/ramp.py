"""L1 -- the horizontal reachability DP for the 8-4 final room.

`accel_abs.py` gives the frame-exact physics map (validated on all 278 movement
frames of the TAS's final room).  This file runs it as a *search*: given the
frame-by-frame ground/air schedule, what is the largest x24 any controller
sequence can reach at each frame, and therefore how few frames can the room take?

Three relaxations are layered on top of the exact map, each sound (it can only
enlarge the reachable set):

  R1  `FrictionAdderLow` index 2 ($d0) is offered even when `RunningSpeed` is 0.
  R2  `RunningTimer` is ignored: pressing B on the ground with L/R == moving dir
      is always allowed to latch the cap-40 index, so B is a free choice.
  R3  `Player_CollisionBits` is taken as 1 (every L/R press takes effect).

`PRUNE`: states are bucketed by (facing, moving dir) and Pareto-pruned on
(V, x24), using monotonicity: a larger V reaches everything a smaller V reaches,
and reaches it at least as far.  The DP is therefore exact for the relaxation.
"""
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, _HERE)

from accel_abs import (AIR, CLIMB, GROUND, ENTRY_X24, THRESH_X24, A, B, D, L, R,  # noqa: E402
                       load_csv, sign8)

# controller alphabet (A is irrelevant while the schedule is fixed: a jump would
# change the schedule, and the schedule is an input to this DP)
ALPHA = [0x00, 0x01, 0x02, 0x03, 0x40, 0x41, 0x42, 0x43]


def sched_eff(rows):
    """The mode each frame actually ran (a ground jump frame runs the air rules)."""
    out = []
    for r in rows:
        jump = (r['pad'] & A) and r['state'] == 0
        out.append(GROUND if (r['state'] == 0 and not jump) else AIR)
    return out


def step_map(pre, mode, pad, ges=8, area=3):
    """`accel_abs.frame` with the mode given (R1/R2 applied), V only."""
    from accel_abs import apply, latch
    V, facing, md = pre
    xabs = abs(sign8(V >> 8))
    lr = pad & 0x03
    maxR, maxL, add, _ = latch(mode, lr, pad & B, 0, xabs, 0, facing, md, ges, area)
    if mode == GROUND:
        if (pad & D) and lr:
            lr = 0
        if xabs >= 0x1C:
            pass
        elif (pad & 0x7F) == 0:
            pass
        elif lr == md:
            pass
        elif xabs < 0x0B:
            md = facing
            V = 0
        if lr:
            facing = lr
        V = apply(V, lr, add, maxR, maxL)
    else:
        if lr:
            V = apply(V, lr, add, maxR, maxL)
    s = sign8(V >> 8)
    if s > 0:
        md = 1
    elif s < 0:
        md = 2
    return V, facing, md, s


def prune(front):
    """Pareto: keep (V, x) pairs not dominated by another pair."""
    best = {}
    for V, x in front:
        if V not in best or x > best[V]:
            best[V] = x
    out = []
    top = -1 << 62
    for V in sorted(best, reverse=True):
        x = best[V]
        if x > top:
            out.append((V, x))
            top = x
    return out


def dp(rows, modes=None, alpha=ALPHA, x0=ENTRY_X24, verbose=False, free=False):
    """Return xs[t] = max reachable x24 after t frames (t = 0 is the entry).

    `free=True` drops the schedule: every frame may run either mode, so the
    result is an upper bound over *all* schedules (this is the 271/277 envelope).
    """
    modes = modes or sched_eff(rows)
    # (facing, md) -> list of (V, x)
    cur = {(rows[0]['facing'], rows[0]['movingdir']): [(0, x0)]}
    traj = [max(x for fr in cur.values() for _, x in fr)]
    for i, r in enumerate(rows):
        if free is True or (isinstance(free, int) and not isinstance(free, bool)
                            and i >= free):
            opts = (GROUND, AIR)
        else:
            opts = (modes[i],)
        nxt = {}
        for (facing, md), front in cur.items():
            for V, x in front:
                for mode in opts:
                    for pad in alpha:
                        V2, f2, m2, s2 = step_map((V, facing, md), mode, pad,
                                                  r['ges'], r['area'])
                        x2 = x + 16 * s2
                        nxt.setdefault((f2, m2), []).append((V2, x2))
        cur = {k: prune(v) for k, v in nxt.items()}
        traj.append(max(x for fr in cur.values() for _, x in fr))
        if verbose:
            print(f'  t={i + 1} mode={modes[i]} x={traj[-1]} states='
                  f'{sum(len(f) for f in cur.values())}')
    return traj


def first_cross(traj, thresh=THRESH_X24):
    for t, x in enumerate(traj):
        if x >= thresh:
            return t
    return None


def main():
    rows = load_csv()
    modes = sched_eff(rows)
    n_air = modes.count(AIR)
    traj = dp(rows)
    tas = [r['x24'] for r in rows] + [rows[-1]['p_x24']]
    free = dp(rows, free=True)
    t_dp, t_tas = first_cross(traj), first_cross(tas)

    lines = [f'effective schedule: {"".join(modes)}',
             f'{len(rows)} frames: {n_air} air, {modes.count(GROUND)} ground',
             f'entry x24 {ENTRY_X24}, threshold {THRESH_X24}, '
             f'gap {THRESH_X24 - ENTRY_X24}',
             f'DP over the TAS schedule : first cross t={t_dp} x={traj[t_dp]}',
             f'TAS                      : first cross t={t_tas} x={tas[t_tas]} '
             f'(margin {tas[t_tas] - THRESH_X24})',
             f'free schedule (all modes): first cross t={first_cross(free)} '
             f'x={free[first_cross(free)]}',
             f'  free x at t=277: {free[277]} '
             f'(short by {THRESH_X24 - free[277]})',
             f'  free x at t=278: {free[278]}']
    for k in range(len(rows)):
        fk = dp(rows, free=k)
        lines.append(f'  free from frame index {k} (movie {17588 + k}): '
                     f'cross t={first_cross(fk)}')
        if k >= 2 and first_cross(fk) != first_cross(free):
            break
    lines += [f'slack at TAS crossing frame: {traj[t_tas] - tas[t_tas]} units'
              f' = {(traj[t_tas] - tas[t_tas]) / 640:.3f} frames at 2.5 px/frame',
              '', '       t  frame      TAS x24    DP max x24   slack   free x24']
    for t in range(max(0, t_tas - 30), min(len(traj), t_tas + 3)):
        lines.append(f'{t:8d} {17588 + t:6d} {tas[t]:11d} {traj[t]:13d} '
                     f'{traj[t] - tas[t]:7d} {free[t]:10d}')
    text = '\n'.join(lines)
    print(text)
    with open(os.path.join(ROOT, '.cache', 'endgame', 'ramp_dp.txt'), 'w') as fh:
        fh.write(text + '\n')


if __name__ == '__main__':
    main()
