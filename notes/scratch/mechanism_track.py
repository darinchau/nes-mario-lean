"""Instrumented DP: which state carries the max-x frontier at each frame?

Same transitions as `floor_lab.dp` but it also records, per frame, the `(v, y, vy, grounded)` of
the frontier entry that attains the maximum x. Run on the real map and on the map with a foot-160
surface (`Player_Y = 128`) added over d in [0, 19) px -- the minimal window that buys a frame.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'tools', 'endgame'))
sys.path.insert(0, os.path.join(ROOT, 'tools'))

import accel_abs as A            # noqa: E402
import floor_lab as FL           # noqa: E402
import ramp                      # noqa: E402
import vertical as V             # noqa: E402
from accel_abs import sign8      # noqa: E402

ENTRY = A.ENTRY_X24
X = 256
ALPHA = FL.ramp_y.ALPHA
RAW = json.load(open(os.path.join(ROOT, '.cache', 'endgame', 'floor_real.json')))
BASE = [(ENTRY + a, ENTRY + b, y) for a, b, y in RAW]


def dp_track(rows, win):
    segs = BASE + [(ENTRY + a * X, ENTRY + b * X, 128) for a, b in win]

    def hf(x, segs=segs):
        return {y for x0, x1, y in segs if x0 <= x <= x1}

    cur = {(rows[0]['facing'], rows[0]['movingdir']):
           [(0, ENTRY, 144, 0, 0, 0, V.jump_index(abs(sign8(rows[0]['xabs']))))]}
    traj, arg = [ENTRY], [None]
    for i, r in enumerate(rows):
        al = [rows[0]['pad']] if i == 0 else ALPHA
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
                        kk = V.jump_index(abs(sign8(v >> 8)))
                        y2, _, vy2, mf2, dum2 = V.vstep(y, 0, V.JUMP_SPEED[kk],
                                                        V.INIT_MFORCE[kk], dum,
                                                        V.JUMP_FORCE[kk])
                        rec = (v2, x2, y2, vy2, mf2, dum2, kk)
                    elif grounded:
                        rec = (v2, x2, y, 0, 0, dum, k)
                    else:
                        y2, _, vy2, mf2, dum2 = V.vstep(y, 0, vy, mf, dum, V.FALL_FORCE[k])
                        f = FL.land_on(hf(x2), y, y2)
                        if f is not None and vy >= 0:
                            rec = (v2, x2, f, 0, 0, dum2, k)
                        else:
                            rec = (v2, x2, y2, vy2, mf2, dum2, k)
                    nxt.setdefault((f2, m2), []).append(rec)
        cur = {kk: FL.ramp_y.prune_y(v) for kk, v in nxt.items()}
        best = max((s for fr in cur.values() for s in fr), key=lambda s: s[1])
        traj.append(best[1])
        arg.append(best)
    return traj, arg, segs


def main():
    rows = FL.rows_cached()
    for win, label in (([], 'real'), ([(0, 19)], 'real + 128 on d 0..19'),
                       ([(0, 357)], 'real + 128 on d 0..357')):
        traj, arg, _ = dp_track(rows, win)
        c = ramp.first_cross(traj, 1229568)
        print(f'\n{label}: col13={c} final={traj[-1]}')
        for t in range(0, 40):
            if arg[t] is None:
                print(f'  t={t:2d} start x={ENTRY} y=144 v=0')
                continue
            v, x, y, vy, mf, dum, k = arg[t]
            r = rows[t]
            flag = '' if traj[t] <= r['x24'] else f'  DP+{traj[t]-r["x24"]}'
            print(f'  t={t:2d} dp x={x:8d} y={y:3d} v={v:3d} vy={vy:4d} k={k} | '
                  f'TAS x={r["x24"]:8d} y={r["ypos"]:3d} st={r["state"]} v={r["speed"]:3d}{flag}')


if __name__ == '__main__':
    main()
