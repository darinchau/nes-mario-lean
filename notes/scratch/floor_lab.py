"""How much of the room's floor is load-bearing for the 279 bound?

`ramp_y.py` builds its floor model from the TAS's own ground frames (attested-only), which is
circular: the DP is only allowed to stand where the TAS stood.  This lab replaces that with
*over*-approximating floor models (ground granted in places the TAS never stood) and asks what
crossing frame comes out.  An over-permissive floor can only make the DP reach *further* (fewer
frames), so:

  * if a model still crosses at 279, the bound survives granting that much floor for free,
    i.e. the TAS-attestation of those cells is not load-bearing;
  * if a model drops to 277/278, the cells it invented are load-bearing -- the room really has
    to be missing floor there, and that fact has to come from the room data.

Models
  attested     TAS ground frames only (ramp_y.floors)                -- the status quo
  flat144      ground at y=144 for every x                            -- most permissive entry
  flat176      ground at y=176 for every x
  both         ground at y in {144,176} for every x                   -- safest over-approx
  ledge176     y=176 everywhere + y=144 on the entry ledge only       -- 'real' room guess
  ledge144     y=144 everywhere + no 176 (entry ledge extended)
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'tools', 'endgame'))
sys.path.insert(0, os.path.join(ROOT, 'tools'))

import accel_abs as A            # noqa: E402
import ramp                      # noqa: E402
import ramp_y                    # noqa: E402
import vertical as V             # noqa: E402
from accel_abs import sign8      # noqa: E402

ALPHA = ramp_y.ALPHA
EDGE = ramp_y.EDGE


NEED = ['frame', 'pad', 'ges', 'state', 'area', 'lr', 'ab', 'rtmr', 'rspeed',
        'facing', 'movingdir', 'xabs', 'speed', 'mforce', 'x24', 'collide',
        'crouch', 'ud', 'saved', 'ypos', 'vy', 'ymf', 'vf', 'yhi']
POST = ['speed', 'mforce', 'facing', 'movingdir', 'x24', 'lr', 'state', 'saved',
        'ud', 'collide', 'ypos', 'vy', 'ymf', 'vf', 'yhi']


def rows_cached():
    """`accel_abs.save_csv` wants foot columns `read()` never fills; write our own."""
    path = A.CSV
    if not os.path.exists(path):
        rows = A.trace()
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, 'w') as fh:
            fh.write(','.join(NEED + ['p_' + c for c in POST]) + '\n')
            for r in rows:
                vals = [r.get(c, 0) for c in NEED]
                vals += [r['post'][c] for c in POST]
                fh.write(','.join(str(v) for v in vals) + '\n')
    return A.load_csv(path)


def heights_of(model, entry):
    """Return f(x) -> set of standable y values."""
    if model == 'attested':
        segs = ramp_y.floors(rows_cached())
        def f(x, segs=segs):
            out = set()
            for x0, x1, y in segs:
                if x0 - EDGE <= x <= x1:
                    out.add(y)
            return out
        return f, segs
    if model == 'flat144':
        return (lambda x: {144}), [(0, 1 << 40, 144)]
    if model == 'flat176':
        return (lambda x: {176}), [(0, 1 << 40, 176)]
    if model == 'both':
        return (lambda x: {144, 176}), [(0, 1 << 40, 144), (0, 1 << 40, 176)]
    if model == 'ledge176':
        segs = [(0, 1 << 40, 176), (entry - EDGE, entry + 5600, 144)]
        def f(x, segs=segs):
            return {y for x0, x1, y in segs if x0 <= x <= x1}
        return f, segs
    if model == 'h3':
        ys = (128, 144, 176)
        return (lambda x: set(ys)), [(0, 1 << 40, y) for y in ys]
    if model == 'ledge128':
        # 176 everywhere, 144 on the entry ledge, 128 only on the axe platform
        segs = [(0, 1 << 40, 176), (entry - EDGE, entry + 5600, 144),
                (1213000, 1215000, 128)]
        def f(x, segs=segs):
            return {y for x0, x1, y in segs if x0 <= x <= x1}
        return f, segs
    if model == 'any16':
        # every 16-aligned y is standable everywhere: the maximal floor model, since
        # `LandPlyr` snaps y to a multiple of 16, so a real grounded y is always 16-aligned.
        return (lambda x: set(range(16, 241, 16))), [(0, 1 << 40, y) for y in range(16, 241, 16)]
    if model in ('real', 'real_plus'):
        import json
        path = os.path.join(ROOT, '.cache', 'endgame', 'floor_real.json')
        raw = json.load(open(path))
        segs = [(entry + a, entry + b, y) for a, b, y in raw]
        extra = {144, 176} if model == 'real_plus' else set()
        def f(x, segs=segs, extra=extra):
            return {y for x0, x1, y in segs if x0 <= x <= x1} | extra
        return f, segs
    if model == 'ledge144':
        return (lambda x: {144}), [(0, 1 << 40, 144)]
    raise SystemExit(model)


def land_on(hs, y, y2):
    """Highest standable surface at or below the feet that the move crosses."""
    cand = [f for f in hs if f >= y and y2 >= f]
    return min(cand) if cand else None


def dp(rows, model):
    entry = A.ENTRY_X24
    hf, segs = heights_of(model, entry)
    cur = {(rows[0]['facing'], rows[0]['movingdir']):
           [(0, entry, 144, 0, 0, 0, V.jump_index(abs(sign8(rows[0]['xabs']))))]}
    traj = [entry]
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
                        y2, _, vy2, mf2, dum2 = V.vstep(
                            y, 0, V.JUMP_SPEED[kk], V.INIT_MFORCE[kk], dum,
                            V.JUMP_FORCE[kk])
                        rec = (v2, x2, y2, vy2, mf2, dum2, kk)
                    elif grounded:
                        rec = (v2, x2, y, 0, 0, dum, k)
                    else:
                        y2, _, vy2, mf2, dum2 = V.vstep(y, 0, vy, mf, dum,
                                                        V.FALL_FORCE[k])
                        f = land_on(hf(x2), y, y2)
                        if f is not None and vy >= 0:
                            rec = (v2, x2, f, 0, 0, dum2, k)
                        else:
                            rec = (v2, x2, y2, vy2, mf2, dum2, k)
                    nxt.setdefault((f2, m2), []).append(rec)
        cur = {kk: ramp_y.prune_y(v) for kk, v in nxt.items()}
        traj.append(max(s[1] for fr in cur.values() for s in fr))
    return traj, segs


def main(models=None):
    rows = rows_cached()
    tas = [r['p_x24'] for r in rows]
    print(f'rows {len(rows)}  entry {A.ENTRY_X24}  threshold {A.THRESH_X24}')
    for m in (models or ['attested', 'flat144', 'flat176', 'both', 'ledge176', 'h3', 'ledge128', 'any16']):
        traj, segs = dp(rows, m)
        first12 = ramp.first_cross(traj, A.THRESH_X24)
        first13 = ramp.first_cross(traj, 1229568)
        lead = max(t - p for t, p in zip(traj, tas))
        print(f'{m:10s} segs={len(segs):2d}  col12={first12}  col13={first13}  '
              f'final={traj[-1]:8d} (TAS {tas[-1]})  max_lead={lead:+d}')


if __name__ == '__main__':
    main(sys.argv[1:] or None)
