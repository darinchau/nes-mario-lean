"""How much of the 256-pad alphabet is redundant inside one BFS level? (notes/57 §5.7)

`bfs2.py` enumerates all 256 pad bytes for every state of every level, at a cost of
`256 · |R_d|` expansions.  Pads are *not* independent: a button that no animation
handler reads this frame produces the same successor as not pressing it, so most of
the 256 successors collide in the dedupe key (the `distinct` column of the BFS log).
If the collisions are predictable from a small context, the level can enumerate one
representative per class instead of 256 pads.

This script measures the headroom, and nothing else:

* for a sample of frames `A-32 … A`, run all 256 pads for one frame and hash the
  successor with `common.masked_key`;
* report the number of distinct successors per frame (the quotient size) and, for
  every pad bit, how often flipping that bit alone changes the successor;
* report the bits that are inert on *every* sampled frame (safe-to-ignore
  candidates, still subject to a longer-horizon check: a button can be inert for
  the transition and matter by being *held* after it, which is why this is a
  measurement, not a key).

Usage:
    python tools/endgame/alphabet.py --samples 64 --jobs 8
"""
import argparse
import collections
import multiprocessing as mp
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from endgame import common as C          # noqa: E402
from search.nes import Emu               # noqa: E402

A = 17867
LO, HI = A - 32, A
BIT_NAMES = ['A', 'B', 'select', 'start', 'up', 'down', 'left', 'right']


def init(lo, hi):
    W['emu'] = Emu()
    W['win'] = C.window(lo, hi)


W = {}


def frame_keys(frame):
    emu = W['emu']
    st = W['win'][frame]
    keys = {}
    for pad in range(256):
        emu.load(np.frombuffer(bytes(st), dtype=np.uint8).copy())
        emu.step(pad)
        keys[pad] = C.masked_key(emu.save())
    return frame, keys


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--samples', type=int, default=64)
    ap.add_argument('--jobs', type=int, default=max(1, (os.cpu_count() or 8) // 2))
    a = ap.parse_args()
    frames = sorted({LO + 1 + round(i * (HI - LO - 2) / max(1, a.samples - 1))
                     for i in range(a.samples)})
    with mp.Pool(a.jobs, initializer=init, initargs=(LO, HI)) as pool:
        res = pool.map(frame_keys, frames, chunksize=1)

    quot = []
    bit_sens = collections.Counter()          # bit -> #frames where it ever matters
    bit_flips = collections.Counter()         # bit -> #pairs (p, p^b) that differ
    for frame, keys in sorted(res):
        classes = len(set(keys.values()))
        quot.append((frame, classes))
        for b in range(8):
            pairs = [p for p in range(256) if not p & (1 << b)]
            bit_flips[b] += sum(keys[p] != keys[p | (1 << b)] for p in pairs)
            bit_sens[b] += any(keys[p] != keys[p | (1 << b)] for p in pairs)

    n = len(res)
    cs = sorted(c for _, c in quot)
    print('%d frames, |successor classes| : min %d  median %d  max %d  mean %.1f'
          % (n, cs[0], cs[n // 2], cs[-1], sum(cs) / n))
    print('\npad bit   frames-where-it-matters   pairs (p, p^b) that differ (of %d)'
          % (128 * n))
    for b in range(8):
        print('  %-7s %6d / %d                 %8.2f%%'
              % (BIT_NAMES[b], bit_sens[b], n, 100.0 * bit_flips[b] / (128.0 * n)))
    inert = [BIT_NAMES[b] for b in range(8) if bit_sens[b] == 0]
    print('\ninert on all sampled frames: %s' % (inert or '(none)'))
    print('per-frame: ' + ', '.join('%d:%d' % fr for fr in quot))


if __name__ == '__main__':
    main()
