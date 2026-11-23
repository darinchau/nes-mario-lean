"""Alphabet / depth study for the 1-1 start (movie frame 195) - feeds notes/36.

    python tools/search/alphabench.py [--max-depth 8] [--beam 3000]

Question: how does the reachable max-position depend on (a) the depth and (b) which
button combinations the search is allowed to press?  In particular the TAS's
1-1 start uses `R|L` (0x03) on frame 196, which is a *speed exploit* (see
notes/36), not noise: a "generic" alphabet without it cannot reproduce the TAS.
"""
import argparse
import os
import sys
import time

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

from search import harness as H          # noqa: E402
from search import movie as M            # noqa: E402
from search import search as S           # noqa: E402

START = 195

ALPHABETS = {
    'tas': S.ALPHA_TAS,          # exactly the 6 values the TAS uses in 1-1
    'basic': S.ALPHA_BASIC,      # {0,R,RB,RA,LB,LA,RAB}
    'full': S.ALPHA_FULL,        # all 24 subsets
    'dpadB': S.ALPHA_DPAD_B,     # dpad x {none,B}
    'dir': S.ALPHA_DIRS,         # {0,U,D,L,R,UL,UR,DL,DR}
    'hjkl': S.ALPHA_HJKL,        # R/L x {none,A,B,RB}
}


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument('--max-depth', type=int, default=8)
    ap.add_argument('--beam', type=int, default=3000)
    ap.add_argument('--alphas', default='tas,basic,full')
    ap.add_argument('--depth60', action='store_true')
    ap.add_argument('--goal', action='store_true',
                    help='goal-directed beam: reach the TAS 60-frame position (37308) as early as possible')
    a = ap.parse_args(argv[1:])
    pads = M.tas_pads()
    h = H.TasHarness(pads)
    names = a.alphas.split(',')
    print('TAS inputs from frame %d: %s' % (START, ' '.join('%02x' % p for p in pads[START:START + 60])))
    print('TAS distinct values in 1-1 (frames 195-1940): %s' % sorted(set(pads[START:1940])))
    print()
    rows = {}
    for d in range(1, a.max_depth + 1):
        row = {}
        for nm in names:
            alpha = ALPHABETS[nm]
            t0 = time.time()
            # beam per depth so we can watch the curve; width caps the work
            res = S.beam(h, START, d, score=lambda e: e.pos(), alphabet=alpha,
                         width=a.beam)
            row[nm] = (res.score, res.frames, time.time() - t0)
        tas = h.eval_segment(START, pads[START:START + d], H.MaxPosAt())
        rows[d] = row
        line = 'depth %2d  TAS %6d  ' % (d, tas)
        line += '  '.join('%s %6d (%+.0f, %d fr, %.0fs)' % (
            nm, row[nm][0], row[nm][0] - tas, row[nm][1], row[nm][2]) for nm in names)
        print(line, flush=True)
    if a.goal:
        # goal-directed: stop at the first depth where any survivor reaches the TAS's
        # end-of-60-frame position.  This is the "can the beam find a >= TAS segment?"
        # question phrased as a reachability problem (see notes/36 section 5b).
        print()
        TASPOS = 37308
        for w in (96, 256, 512):
            t0 = time.time()
            res = S.beam(h, START, 61, score=lambda e: e.pos(), alphabet=S.ALPHA_TAS,
                         width=w, goal=lambda e: e.pos() >= TASPOS)
            print('goal width %3d: depth %s after %d frames (%.0fs)  best pos %d  %s' % (
                w, res.depth, res.frames, time.time() - t0,
                h.eval_segment(START, res.path, H.MaxPosAt()), res.score >= TASPOS), flush=True)
    if a.depth60:
        print()
        for nm in names:
            t0 = time.time()
            res = S.beam(h, START, 60, score=lambda e: e.pos(), alphabet=ALPHABETS[nm],
                         width=a.beam, log=5)
            tas = h.eval_segment(START, pads[START:START + 60], H.MaxPosAt())
            print('%s depth 60: found %d vs TAS %d (%+d)  %s  %.1fs' % (
                nm, res.score, tas, res.score - tas, res.frames, time.time() - t0), flush=True)


if __name__ == '__main__':
    main(sys.argv)
