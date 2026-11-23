"""Grid-aware hill climbing: can a local edit make the *level transition* happen earlier?

    python tools/search/gridhc.py [--iters 250] [--seg 1-2a1,4-2a1]

Objective (`NextAreaAt`): the segment frame at which `(WorldNumber, LevelNumber, AreaNumber)`
first changes — i.e. exactly the event that advances the movie clock, rather than a position
proxy (notes/36 §3, §5d).  Lower is better, so `hill_climb(..., minimize=True)`.

The two windows are the only ones where the frame-rule staircase shows slack at all
(1-2 area 1 and 4-2 area 1 absorb any 0..21 frame delay at zero cost, notes/36 §3).
A win here would be a real end-to-end gain; anything found is written as a full FM2 +
PADS candidate for `tools/search/attempt.py verify`.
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
from search.nes import RAM               # noqa: E402

CACHE = os.path.join(H.ROOT, '.cache')

# name -> (control-start frame of the segment, window length incl. the transition frame)
SEGS = {
    '1-2a1': (1973, 520),     # 1-2 area 1 -> area 2 transition at movie frame 2442
    '4-2a1': (6071, 520),     # 4-2 area 1 -> area 2 transition at movie frame 6540
}


class NextAreaAt(H.Objective):
    """Segment frame index at which (world, level, area) changes. Lower = better."""

    name = 'next-area'
    sign = -1

    def reset(self):
        self.key = None
        self.done = None

    def update(self, emu, i):
        n = emu.nes
        k = (n[RAM['WorldNumber']], n[RAM['LevelNumber']], n[RAM['AreaNumber']])
        if self.key is None:
            self.key = k
        elif k != self.key:
            self.done = i
            return i
        return None

    def finish(self, emu):
        return 10 ** 6          # never transitioned inside the window


def run_seg(h, pads, name, length, iters, alphabet, seed):
    start = SEGS[name][0]
    win = list(pads[start:start + length])
    base = h.eval_segment(start, win, NextAreaAt())
    print('%s window [%d,%d): TAS frames-until-area-change = %s' % (
        name, start, start + length, base), flush=True)
    t0 = time.time()
    res = S.hill_climb(h, start, win, lambda p: h.eval_segment(start, p, NextAreaAt()),
                       alphabet=alphabet, iters=iters, seed=seed, minimize=True)
    changed = sum(1 for a, b in zip(win, res.pads) if a != b)
    print('  %s: best=%s (TAS %s) after %d iters, %d frames changed, %.0fs' % (
        name, res.score, base, iters, changed, time.time() - t0), flush=True)
    if base is not None and res.score is not None and res.score < base:
        mv = M.Movie.load(M.FM2)
        path = os.path.join(CACHE, 'cand_%s.fm2' % name)
        mv.spliced(start, list(res.pads)).write(path)
        print('  CANDIDATE (segment metric %s < TAS %s): %s' % (res.score, base, path))
        print('  verify: python tools/search/attempt.py verify %s' % path)
    return res


def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument('--iters', type=int, default=250)
    ap.add_argument('--seg', default=','.join(SEGS))
    ap.add_argument('--seed', type=int, default=3)
    ap.add_argument('--alpha', default='tas')
    a = ap.parse_args(argv[1:])
    alphabet = getattr(S, 'ALPHA_' + a.alpha.upper(), S.ALPHA_TAS)
    pads = M.tas_pads()
    h = H.TasHarness(pads)
    for name in a.seg.split(','):
        run_seg(h, pads, name, SEGS[name][1], a.iters, alphabet, a.seed)


if __name__ == '__main__':
    main(sys.argv)
