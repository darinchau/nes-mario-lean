"""Sweep the per-frame maximum horizontal speed over all pad sequences.

Question: how long can the §7 prefix be, i.e. up to which frame `t` is `|V| <= 24` forced?
The answer pins the largest *sound* two-regime prefix (note 98).

Three sweeps, all exhaustive over the 8 pad classes that `X_Physics` distinguishes
(`lr = pad & 3`, `B = pad & 0x40`, and "nothing but A held", which matters only for the ground
mode's `(pad & 0x7f) == 0` test):

* `ground`  -- the player is grounded on every frame (over-approximates a floor run);
* `air`     -- airborne on every frame;
* `free`    -- either mode each frame (the optimistic envelope; over-approximates every run).

`ramp.step_map` carries the full 16.8 speed `V`, so the sweep keeps the moveforce fraction, which
is exactly what note 98 says the two-regime profile loses.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, 'tools', 'endgame'))

import ramp  # noqa: E402
from accel_abs import sign8  # noqa: E402

PADS = [0x00, 0x01, 0x02, 0x03, 0x40, 0x41, 0x42, 0x43]
TMAX = 40
ENTRY = (0, 1, 0)          # V = 0, facing = 1, movingdir = 0 (note 96 §14)
GATE = 166656
MAXDIST = None             # filled from Room279.lean's table below


def sweep(modes):
    cur = {ENTRY}
    speeds, sizes = [], []
    for _ in range(TMAX + 1):
        speeds.append(max(sign8(V >> 8) for V, _, _ in cur))
        sizes.append(len(cur))
        nxt = set()
        for V, f, m in cur:
            for mode in modes:
                for pad in PADS:
                    V2, f2, m2, _ = ramp.step_map((V, f, m), mode, pad)
                    nxt.add((V2, f2, m2))
        cur = nxt
    return speeds, sizes


def first_over(speeds, thr):
    for t, s in enumerate(speeds):
        if s > thr:
            return t
    return None


def profile(prefix, n):
    """The §7 two-regime profile from note 98, distance after `n` frames."""
    v = x = 0
    for k in range(n):
        cap, add = (24 * 256, 304) if k < prefix else (40 * 256, 456)
        v = min(cap, v + add)
        x += 16 * (v // 256)
    return x


def main():
    print('sweep over pads 00/01/02/03/40/41/42/43, entry (V,facing,md) = (0,1,0)')
    res = {}
    for name, modes in (('ground', [ramp.GROUND]), ('air', [ramp.AIR]),
                        ('free', [ramp.GROUND, ramp.AIR])):
        speeds, sizes = sweep(modes)
        res[name] = speeds
        print(f'\n{name:7s} max |V| per frame, t=0..{TMAX}')
        print('  t   ' + ' '.join(f'{t:3d}' for t in range(0, TMAX + 1, 5)))
        print('  max ' + ' '.join(f'{speeds[t]:3d}' for t in range(0, TMAX + 1, 5)))
        print('  |S| ' + ' '.join(f'{sizes[t]:3d}' for t in range(0, TMAX + 1, 5)))
        for thr in (24, 25, 26, 39):
            print(f'  first t with |V| > {thr}: {first_over(speeds, thr)}')
        print('  t=20..30: ' + ' '.join(f'{speeds[t]}' for t in range(20, 31)))

    # Largest prefix that the *free* sweep still bounds by 24.
    free = res['free']
    p = -1
    for t, s in enumerate(free):
        if s > 24:
            break
        p = t
    print(f'\nlargest free-sweep prefix with |V| <= 24 through t=p: p = {p}')
    print(f'  profile(p={p})  t278={profile(p, 278)}  t279={profile(p, 279)}  gate={GATE}')
    print(f'  profile(p=24)   t278={profile(24, 278)}  t279={profile(24, 279)}')
    print(f'  profile(p=25)   t278={profile(25, 278)}  t279={profile(25, 279)}')

    # Per-frame staircase from the free envelope: sum 16*V_k.
    tot, acc = [], 0
    for k, s in enumerate(free):
        acc += 16 * free[k + 1] if k + 1 < len(free) else 0
        tot.append(acc)
    print('\nfree-envelope staircase distances t=20..34:')
    print('  t    ' + ' '.join(f'{t:6d}' for t in range(20, 35)))
    print('  dist ' + ' '.join(f'{tot[t]:6d}' for t in range(20, 35)))


if __name__ == '__main__':
    main()
