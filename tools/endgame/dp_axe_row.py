"""Close the 279 bound by constraining the *finish cell*, not the schedule.

The axe is a single block.  From a dump of the game's own `Block_Buffer_1` ($0500), the `$c5`
metatile sits at **row 6, col 13** (present from frame 17774, i.e. once the column is rendered).
`DoFootCheck` reads the cell at the player's box bottom, `y + $20`, and one column to the right,
`x + $10`, so touching it means

    row 6  <=>  y + $20 in [128, 143]  <=>  y in [96, 111]
    col 13 <=>  x + $10 in [208, 223]  <=>  x in [192, 207]

Both are *necessary* for the touch, so a line that reaches the axe's column while at any other
height is not a finish.  This DP keeps the free mode sequence (so the schedule is not assumed)
but demands the band at the crossing frame.
"""

import sys

sys.path.insert(0, 'tools/endgame')
import accel_abs as A
import ramp_y as R
import vertical as V

BAND = (96, 111)          # y values whose box bottom lands in buffer row 6
XMIN = 192                # leftmost x whose `x + $10` reaches column 13


def prune_yx(front):
    """Pareto on (V, x) *within each y*, so height is never traded away.

    `ramp_y.prune_y` maximises y as well, which silently drops the high (small-y) states that an
    airborne finish needs; that pruning is fine for a distant-only bound but not for a banded one.
    """
    out = []
    for y in {s[2] for s in front}:
        grp = sorted([s for s in front if s[2] == y], key=lambda s: (-s[0], -s[1]))
        keep = []
        for s in grp:
            if any(t[0] >= s[0] and t[1] >= s[1] for t in keep):
                continue
            keep.append(s)
        out.extend(keep)
    return out


def dp_band(rows, alpha=R.ALPHA, band=BAND, verbose=False):
    """Free-schedule DP; returns (best x24 per t within the band, trajectory ignoring band)."""
    segs = R.floors(rows)
    v0 = 0
    cur = {(rows[0]['facing'], rows[0]['movingdir']):
           [(v0, A.ENTRY_X24, 144, 0, 0, 0, V.jump_index(0))]}
    inband, anyx = [0], [A.ENTRY_X24]
    for i, r in enumerate(rows):
        al = [rows[0]['pad']] if i == 0 else alpha
        nxt = {}
        for (facing, md), front in cur.items():
            for (v, x, y, vy, mf, dum, k) in front:
                grounded = R.floor_at(segs, x) == y
                for pad in al:
                    jump = bool(grounded and (pad & 0x80))
                    mode = R.ramp.AIR if jump else (R.ramp.GROUND if grounded else R.ramp.AIR)
                    v2, f2, m2, s2 = R.ramp.step_map((v, facing, md), mode, pad,
                                                     r['ges'], r['area'])
                    x2 = x + 16 * s2
                    if jump:
                        kk = V.jump_index(abs(V.s8(v >> 8)))
                        y2, _, vy2, mf2, dum2 = V.vstep(y, 0, V.JUMP_SPEED[kk],
                                                        V.INIT_MFORCE[kk], dum,
                                                        V.JUMP_FORCE[kk])
                        rec = (v2, x2, y2, vy2, mf2, dum2, kk)
                    elif grounded:
                        rec = (v2, x2, y, 0, 0, dum, k)
                    else:
                        y2, vy2, mf2, dum2, g = R.vy_after(y, vy, mf, dum,
                                                          V.FALL_FORCE[k], x2, segs)
                        rec = (v2, x2, y2, vy2, mf2, dum2,
                               V.jump_index(abs(V.s8(v2 >> 8))) if g else k)
                    nxt.setdefault((f2, m2), []).append(rec)
        cur = {kk: prune_yx(v) for kk, v in nxt.items()}
        best_in = max([s[1] for fr in cur.values() for s in fr if band[0] <= s[2] <= band[1]],
                      default=0)
        inband.append(best_in)
        anyx.append(max(s[1] for fr in cur.values() for s in fr))
        if verbose and i % 20 == 0:
            print(f'  t={i + 1} n={sum(len(f) for f in cur.values())} any={anyx[-1]} band={best_in}')
    return inband, anyx


def thresh(x=18, xoff=XMIN):
    return x * 65536 + xoff * 256


def main():
    rows = A.load_csv()
    th = thresh()
    print(f'threshold: x24 >= {th} (page 18, x >= {XMIN}) and y in {BAND}')
    inband, anyx = dp_band(rows)
    ti = next((t for t, v in enumerate(inband) if v >= th), None)
    ta = next((t for t, v in enumerate(anyx) if v >= th), None)
    print(f'band-constrained crossing: t={ti}  (x24={inband[ti] if ti else None})')
    print(f'band-free crossing:        t={ta}  (x24={anyx[ta] if ta else None})')
    for t in range(272, len(inband)):
        print(f'  t={t:3d} band={inband[t]:8d} any={anyx[t]:8d}')


if __name__ == '__main__':
    main()
