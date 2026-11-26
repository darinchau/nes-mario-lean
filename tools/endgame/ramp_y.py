"""y-aware DP for the 8-4 axe room: does the horizontal schedule slack survive a floor?

`ramp.py` ignores y and lets the player pick ground or air rules at will.  `vertical.py`
(validated 278/278 frames) shows y is not free: a grounded frame cannot move y, an airborne
frame moves it by at most 5 px, and a landing snaps y to the block's top edge.  A schedule is
realisable only if the player can be *on the floor* at the frames it calls grounded, with the
y it claims.

Floor model is **attested-only**: the TAS's ground frames give horizontal segments with a
known floor height (`floors`), and standing is allowed only where the TAS stood at that
height.  That is conservative -- it cannot invent a 278 by standing somewhere unattested --
so a 279 here is a 279 for this floor model, and a 278 would be a witness to verify by hand.

The DP tracks the player's own `(PlayerFacingDir, Player_MovingDir)`.  Leaking the TAS's
values from the trace instead is an oracle for `ImposeFriction`'s doubling and inflates the
reach by two frames (276 -> 275); that bug was caught by comparing with `ramp.py`.
"""

import accel_abs as A
import ramp
from accel_abs import sign8
import vertical as V

EDGE = 640          # one frame of top speed; widens a segment backwards
ALPHA = [0x00, 0x01, 0x02, 0x03, 0x40, 0x41, 0x42, 0x43,
         0x80, 0x81, 0x82, 0x83]


def floors(rows):
    """Attested floor segments (x0, x1, y): consecutive grounded frames at one height."""
    segs, run = [], None
    for r in rows:
        if r['state'] == 0:
            x, y = r['x24'], r['ypos']
            if run is not None and run[2] == y and 0 <= x - run[1] <= EDGE:
                run = [run[0], x, y]
            else:
                if run is not None:
                    segs.append(tuple(run))
                run = [x, x, y]
    if run is not None:
        segs.append(tuple(run))
    return [s for s in segs if s[2] % 16 == 0 and s[1] > s[0]]


def floor_at(segs, x):
    best = None
    for x0, x1, y in segs:
        if x0 - EDGE <= x <= x1 and (best is None or y > best):
            best = y
    return best


def vy_after(y, vy, mf, dum, force, x2, segs):
    """One airborne frame (`ImposeGravity`), then the foot test against the floor."""
    y2, _, vy2, mf2, dum2 = V.vstep(y, 0, vy, mf, dum, force)
    f = floor_at(segs, x2)
    if f is not None and vy >= 0 and y2 >= f:
        return f, 0, 0, dum2, True
    return y2, vy2, mf2, dum2, False


def prune_y(front):
    """Pareto on (V, x, y): no state may be beaten in speed, position and height at once."""
    front = sorted(set(front), key=lambda s: (-s[0], -s[1], -s[2]))
    out = []
    for s in front:
        if any(t[0] >= s[0] and t[1] >= s[1] and t[2] >= s[2] for t in out):
            continue
        out.append(s)
    return out


def dp_y(rows, segs=None, alpha=ALPHA):
    """Return xs[t] = max reachable x24 after t frames (t = 0 is the room entry).

    Jump frames run the horizontal model under **air** rules: `ProcJumping` (`$b4b7`) sets
    `Player_State = 1` before `X_Physics` (`$b51c`), so the same frame already uses the air
    index.  The load frame (`17588`, GES 7) is forced to the TAS's pad: the game substitutes
    its own input there (`AutoControlPlayer`, `$b0e6`).
    """
    segs = segs if segs is not None else floors(rows)
    v0 = 0
    cur = {(rows[0]['facing'], rows[0]['movingdir']):
           [(v0, A.ENTRY_X24, 144, 0, 0, 0, V.jump_index(abs(sign8(rows[0]['xabs']))))]}
    traj = [A.ENTRY_X24]
    for i, r in enumerate(rows):
        al = [rows[0]['pad']] if i == 0 else alpha
        nxt = {}
        for (facing, md), front in cur.items():
            for (v, x, y, vy, mf, dum, k) in front:
                grounded = floor_at(segs, x) == y
                for pad in al:
                    jump = bool(grounded and (pad & 0x80))
                    mode = ramp.AIR if jump else (ramp.GROUND if grounded else ramp.AIR)
                    v2, f2, m2, s2 = ramp.step_map((v, facing, md), mode, pad,
                                                   r['ges'], r['area'])
                    x2 = x + 16 * s2
                    if jump:
                        kk = V.jump_index(abs(sign8(v >> 8)))
                        y2, _, vy2, mf2, dum2 = V.vstep(
                            y, 0, V.JUMP_SPEED[kk], V.INIT_MFORCE[kk], dum,
                            V.JUMP_FORCE[kk])
                        rec = (v2, x2, y2, vy2, mf2, dum2, kk)
                    elif grounded:
                        rec = (v2, x2, y, 0, 0, dum, k)
                    else:
                        y2, vy2, mf2, dum2, g = vy_after(y, vy, mf, dum,
                                                         V.FALL_FORCE[k], x2, segs)
                        rec = (v2, x2, y2, vy2, mf2, dum2,
                               V.jump_index(abs(sign8(v2 >> 8))) if g else k)
                    nxt.setdefault((f2, m2), []).append(rec)
        cur = {kk: prune_y(v) for kk, v in nxt.items()}
        traj.append(max(s[1] for fr in cur.values() for s in fr))
    return traj, segs


def main():
    rows = A.load_csv()
    traj, segs = dp_y(rows)
    print(f'attested floor segments: {len(segs)}')
    for x0, x1, y in segs:
        print(f'   x24 {x0:8d} .. {x1:8d}   y={y}')
    print(f'first cross (thresh {A.THRESH_X24}):', ramp.first_cross(traj, A.THRESH_X24))
    print(f'final: {traj[-1]}   (TAS {rows[-1]["p_x24"]})')


if __name__ == '__main__':
    main()
