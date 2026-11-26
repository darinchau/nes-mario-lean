"""Resync search: does the jump-over-the-wall prefix convert into a real commit-frame gain?

`shift42.py --metric reach --reach 512 --reachY 127` finds that a fresh 24-frame A+RIGHT jump
starting on movie frame 6706 puts Mario past the x 480-511 wall at frame **6809**, 25 frames before
the TAS's own push-through (6834).  But the TAS input after 6809 is position-sensitive, so that
prefix alone does not commit.

This tool re-anchors the remaining TAS input onto the improved prefix: keep the mutated pads up to
frame F, then continue with the *original* TAS pad stream starting at frame s (s < F pulls the whole
tail earlier, s > F pushes it later), and measure the true objective (first WorldNumber == 7).

    movie(F, s) = mutated[.. F)  ++  tas[s .. ]

One savestate (frame T, before the mutation's first frame) per worker; every (F, s) is a fresh run
from that state, so this is a 2-parameter branch search around the improvement.

Usage
    python tools/route/resync42.py                      # default grid, jump @6706 k=24
    python tools/route/resync42.py --F 6809 6890 --s 6780 6940
"""
import argparse
import itertools
import multiprocessing as mp
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

import shift42 as S  # noqa: E402  boot/load_window/build are reused verbatim

TAS_COMMIT = S.TAS_COMMIT
_E = None
_W = None
_PADS = None
_T = None


def _init(states, t, mut, base_pads):
    global _E, _W, _T, _PADS, _PADS_BASE
    _E = S.boot()
    _W = states
    _T = t
    _PADS = mut
    _PADS_BASE = base_pads


def _run(movie, horizon):
    nes = _E
    nes.load(_W[_T])
    for i, p in enumerate(movie):
        if i >= horizon:
            return None
        nes.controller = p
        nes.step()
        if nes[S.WORLDNUM] == 7:
            return _T + i
        if nes[S.GES] in (6, 11):
            return None
    return None


def _task(job):
    F, s = job
    movie = tuple(_PADS[:F - _T]) + tuple(_PADS_BASE[s:])
    return F, s, _run(movie, TAS_COMMIT - _T + 120)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--t', type=int, default=6706, help='first frame of the mutated prefix')
    ap.add_argument('--k', type=int, default=24, help='A+RIGHT hold length of the jump')
    ap.add_argument('--mode', default='jump')
    ap.add_argument('--F', type=int, nargs=2, default=[6809, 6890], metavar=('F0', 'F1'))
    ap.add_argument('--s', type=int, nargs=2, default=[6780, 6940], metavar=('S0', 'S1'))
    ap.add_argument('--jobs', type=int, default=0)
    ap.add_argument('--top', type=int, default=15)
    args = ap.parse_args()

    pads, states = S.load_window(args.t, args.t)
    base = pads[args.t - 1:TAS_COMMIT]
    mut = S.build(base, 0, args.k, args.mode)          # mutation starts at frame t
    tas_stream = pads[args.t - 1:]                      # TAS stream, absolute frame -> index
    jobs = list(itertools.product(range(args.F[0], args.F[1] + 1), range(args.s[0], args.s[1] + 1)))
    njobs = args.jobs or (os.cpu_count() or 4)
    print(f'prefix: {args.mode} @{args.t} k={args.k}; {len(jobs)} (F,s) pairs on {njobs} workers')
    _init(states, args.t, mut, tas_stream)
    print('baseline (pure TAS from t):', _run(tuple(base), len(base) + 120))
    results = []
    with mp.Pool(njobs, initializer=_init, initargs=(states, args.t, mut, tas_stream)) as pool:
        for r in pool.imap_unordered(_task, jobs, chunksize=4):
            results.append(r)
    keep = [r for r in results if r[2] is not None and r[2] < TAS_COMMIT]
    ncom = sum(1 for r in results if r[2] is not None)
    print(f'{len(results)} runs, {ncom} committed, {len(keep)} beat {TAS_COMMIT}')
    for F, s, c in sorted(keep, key=lambda r: r[2])[:args.top]:
        print(f'  F={F} s={s}: commit {c}  (-{TAS_COMMIT - c})')
    if not keep:
        com = sorted((r for r in results if r[2] is not None), key=lambda r: r[2])[:args.top]
        for F, s, c in com:
            print(f'  committed but no gain: F={F} s={s}: {c} (+{c - TAS_COMMIT})')


if __name__ == '__main__':
    main()
