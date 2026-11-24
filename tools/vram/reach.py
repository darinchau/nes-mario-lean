"""S7/G3: local search for the largest VRAM-buffer offset reachable by input.

The primitive in question is a buffer overflow, so the quantity that matters is
the value of a *buffer offset* just before a writer runs:

  $0300 VRAM_Buffer1_Offset : bytes are appended at $0301+$0300
  $0340 VRAM_Buffer2_Offset : bytes are appended at $0341+$0340

This tool hill-climbs the pad bits of a window of frames to maximise the offset
(maximum ever observed inside the segment, or its value at the end of the
segment), which upper-bounds how far an overflow could be pushed from the TAS by
local input changes.

Usage (repo root):
  PYTHONUTF8=1 python tools/vram/reach.py --start 640 --frames 60 --target off1
  PYTHONUTF8=1 python tools/vram/reach.py --start 690 --frames 30 --target off1 --alpha 256
  PYTHONUTF8=1 python tools/vram/reach.py --list-high          # TAS windows worth attacking
"""
import argparse
import os
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _HERE)
sys.path.insert(0, os.path.dirname(_HERE))

from search.harness import TasHarness, Objective            # noqa: E402
from search.nes import ALPHABET_BASIC, ALPHABET_SMALL       # noqa: E402

OFF = {'off1': 0x0300, 'off2': 0x0340}
CTRL = 0x0773


class MaxOffset(Objective):
    """Maximise the largest value of `addr` seen during the segment."""

    def __init__(self, addr, mode='max', at=None, emu_addr=OFF['off1']):
        self.addr, self.mode, self.at, self.name = addr, mode, at, addr

    def reset(self):
        self.best, self.frame, self.last = -1, None, None

    def update(self, emu, i):
        v = emu.r(self.addr)
        self.last = v
        if v > self.best:
            self.best, self.frame = v, i
        return None

    def finish(self, emu):
        return self.best if self.mode == 'max' else self.last


def ram_trace(path=None):
    path = path or os.path.join(os.path.dirname(os.path.dirname(_HERE)),
                                '.cache', 'cynes_ram_17868.npy')
    return np.load(path)


def list_high(a):
    R = ram_trace(a.npy)
    off1, off2 = R[:, 0x300].astype(int), R[:, 0x340].astype(int)
    print('TAS maxima: $0300 = %d (frames %s), $0340 = %d (frames %s)'
          % (off1.max(), list(np.nonzero(off1 == off1.max())[0][:6]),
             off2.max(), list(np.nonzero(off2 == off2.max())[0][:6])))
    print('$0300 >= 40: %d frames; >= 51 (can touch $0340): %d; >= 243 (can touch $0400): %d'
          % ((off1 >= 40).sum(), (off1 >= 51).sum(), (off1 >= 243).sum()))
    print('$0340 >= 162 (can touch $0400): %d frames; >= 191: %d'
          % ((off2 >= 162).sum(), (off2 >= 191).sum()))
    hi = np.nonzero(off1 >= 40)[0]
    groups = []
    for f in hi:
        if groups and f - groups[-1][-1] <= 8:
            groups[-1].append(f)
        else:
            groups.append([f])
    print('windows with $0300 >= 40:')
    for g in groups:
        print('  frames %d-%d, max $0300 = %d' % (g[0], g[-1], off1[g].max()))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--start', type=int, default=640)
    ap.add_argument('--frames', type=int, default=60)
    ap.add_argument('--target', default='off1', choices=['off1', 'off2'])
    ap.add_argument('--mode', default='max', choices=['max', 'last'])
    ap.add_argument('--alpha', default='small', choices=['small', 'basic', '256'])
    ap.add_argument('--sweeps', type=int, default=3)
    ap.add_argument('--npy', default=None)
    ap.add_argument('--list-high', action='store_true')
    a = ap.parse_args()
    if a.list_high:
        list_high(a)
        return

    addr = OFF[a.target]
    alpha = {'small': ALPHABET_SMALL, 'basic': ALPHABET_BASIC,
             '256': list(range(256))}[a.alpha]
    h = TasHarness()
    S, N = a.start, a.frames
    pads = list(h.pads[S:S + N])
    obj = MaxOffset(addr, a.mode)
    base = h.eval_segment(S, pads, obj)
    R = ram_trace(a.npy)
    print('window %d..%d target %s mode %s alpha %s' % (S, S + N - 1, a.target, a.mode, a.alpha))
    print('  TAS trace value over the window: max %d, end %d'
          % (R[S:S + N + 1, addr].max(), R[S + N, addr]))
    print('  replay of TAS pads over the window: %d' % base)
    best, best_pads = base, pads
    evals = 1
    for sweep in range(a.sweeps):
        improved = False
        for i in range(N):
            for cand in alpha:
                if cand == best_pads[i]:
                    continue
                trial = list(best_pads)
                trial[i] = cand
                val = h.eval_segment(S, trial, obj)
                evals += 1
                if val > best:
                    best, best_pads, improved = val, trial, True
        print('  sweep %d: best %d (%d evals)' % (sweep + 1, best, evals))
        if not improved:
            break
    print('  RESULT: TAS %d -> best found %d after %d evals; changed frames: %s'
          % (base, best, evals,
             [(S + i, pads[i], best_pads[i]) for i in range(N) if pads[i] != best_pads[i]]))


if __name__ == '__main__':
    main()
