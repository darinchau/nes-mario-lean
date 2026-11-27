"""Which floor cells are load-bearing for 279?  Scan the two edges.

The `floor_lab` runs showed that granting a 128-high floor *everywhere* buys a frame
(279 -> 278), while both the attested floor model and `{144,176} everywhere` keep 279.
So the bound is carried by the *absence* of a standable surface at 128 over the early and
middle room.  These scans find the exact edges that matter:

  * the left edge of the 128 platform (the axe ledge the TAS lands on at 17841);
  * the right edge of the 144 entry ledge (the pipe's lip);
  * the left edge of the 176 main floor.

Each scan prints the crossing frame (column 13) as the edge moves.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'tools', 'endgame'))
sys.path.insert(0, os.path.join(ROOT, 'tools'))

import accel_abs as A      # noqa: E402
import ramp                # noqa: E402
import floor_lab as FL     # noqa: E402

ENTRY = A.ENTRY_X24
COL13 = 1229568            # axeTouchCol13: x >= 195 in page 18
PLAT_R = 1215000           # right end of the 128 platform (past the axe)


def cross(segs):
    rows = FL.rows_cached()
    hf = lambda x: {y for x0, x1, y in segs if x0 <= x <= x1}   # noqa: E731
    cur = {(rows[0]['facing'], rows[0]['movingdir']):
           [(0, ENTRY, 144, 0, 0, 0, 0)]}
    traj = [ENTRY]
    import vertical as V
    for i, r in enumerate(rows):
        al = [rows[0]['pad']] if i == 0 else FL.ALPHA
        nxt = {}
        for (facing, md), front in cur.items():
            for (v, x, y, vy, mf, dum, k) in front:
                grounded = y in hf(x)
                for pad in al:
                    jump = bool(grounded and (pad & 0x80))
                    mode = ramp.AIR if jump else (ramp.GROUND if grounded else ramp.AIR)
                    v2, f2, m2, s2 = ramp.step_map((v, facing, md), mode, pad,
                                                   r['ges'], r['area'])
                    x2 = x + 16 * s2
                    if jump:
                        kk = V.jump_index(abs(A.sign8(v >> 8)))
                        y2, _, vy2, mf2, dum2 = V.vstep(
                            y, 0, V.JUMP_SPEED[kk], V.INIT_MFORCE[kk], dum,
                            V.JUMP_FORCE[kk])
                        rec = (v2, x2, y2, vy2, mf2, dum2, kk)
                    elif grounded:
                        rec = (v2, x2, y, 0, 0, dum, k)
                    else:
                        y2, _, vy2, mf2, dum2 = V.vstep(y, 0, vy, mf, dum,
                                                        V.FALL_FORCE[k])
                        f = FL.land_on(hf(x2), y, y2)
                        if f is not None and vy >= 0:
                            rec = (v2, x2, f, 0, 0, dum2, k)
                        else:
                            rec = (v2, x2, y2, vy2, mf2, dum2, k)
                    nxt.setdefault((f2, m2), []).append(rec)
        cur = {kk: FL.ramp_y.prune_y(v) for kk, v in nxt.items()}
        traj.append(max(s[1] for fr in cur.values() for s in fr))
    return ramp.first_cross(traj, COL13), traj[-1]


def base(plat_left=None, ledge_right=ENTRY + 5600, floor_left=0):
    segs = [(floor_left, 1 << 40, 176)] if floor_left is not None else []
    segs += [(ENTRY - 640, ledge_right, 144)]
    if plat_left is not None:
        segs += [(plat_left, PLAT_R, 128)]
    return segs


def scan(label, f, grid):
    print(f'--- {label}')
    prev = None
    for v in grid:
        c, final = cross(f(v))
        mark = '' if prev is None or c == prev else '   <== changes'
        print(f'  {v:9d}  col13={c}  final={final}{mark}')
        prev = c


def main():
    scan('128 platform left edge (176 everywhere + 144 ledge)',
         lambda v: base(plat_left=v),
         [ENTRY, ENTRY + 40000, ENTRY + 80000, 1170000, 1190000, 1200000, 1210000,
          1212000, 1213000, 1213456, 1214000])
    scan('144 ledge right edge (176 everywhere + 128 platform)',
         lambda v: base(plat_left=1213000, ledge_right=v),
         [ENTRY, ENTRY + 1600, ENTRY + 2400, ENTRY + 3200, ENTRY + 4800, ENTRY + 5600,
          ENTRY + 8000, ENTRY + 20000])
    scan('no 128 platform at all, 176 everywhere + 144 ledge only',
         lambda v: base(plat_left=None), [0])


if __name__ == '__main__':
    main()
