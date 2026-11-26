#!/usr/bin/env python3
"""4-2 forward beam search at the door (x 480..511) -- frames-to-x, emulator oracle.

Why a beam and not a bound: `notes/77` shows the 4-2 slack is *coupled* -- clearing the
door needs the box in `y 96..143` while crossing, at a rise of ~65 px, and no branch has
block collision + depenetration in the step function to price that.  So instead of bounding
the door, search it: from a state on the approach, expand every pad in a beam and report the
best `x24` reachable at each depth.  That answers "is the TAS's own door line optimal?" with
the emulator as the oracle, and it makes no model assumption beyond cynes.

Beam state = the cynes savestate, deduped by a coarse `(x24//64, y//4, $57, $9F, $1D)` key
and pruned to the best `--beam` by `x24`.  Depth is frame count, so the output is directly
comparable to the TAS's own `x24` per frame.

    python tools/route/door_beam.py --start 6750 --depth 78 --beam 250
    python tools/route/door_beam.py --start 6750 --depth 78 --beam 250 --quiet

`notes/86` records the run: the beam beats the TAS by at most ~1.8k subpixels (~2.8 frames)
around f = 6805..6828, i.e. the door is not worth the 13 frames a frame-rule step costs.
"""
import argparse
import os
import sys
import time

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))            # tools/ (search/, endgame/)

import endgame.common as C                            # noqa: E402
from search.nes import Emu, RAM_OFF, RAM_LEN          # noqa: E402

PADS = [0x00, 0x01, 0x02, 0x03, 0x40, 0x41, 0x80, 0x81, 0xC1]


def x24(ram):
    return ram[0x6D] * 65536 + ram[0x86] * 256 + ram[0x400]


def coarse(ram):
    return (x24(ram) // 64, ram[0xCE] // 4, ram[0x57], ram[0x9F], ram[0x1D])


def alive(ram):
    return ram[0x0E] == 8 and ram[0x770] == 1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--start', type=int, default=6750)
    ap.add_argument('--depth', type=int, default=78)
    ap.add_argument('--beam', type=int, default=250)
    ap.add_argument('--budget', type=float, default=700.0, help='wall-clock cap in seconds')
    ap.add_argument('--quiet', action='store_true')
    a = ap.parse_args()

    ps = C.pads()
    emu = Emu()
    for f in range(a.start):
        emu.step(ps[f])

    # the TAS reference, for the frames we are about to search
    ref = {}
    for f in range(a.start, a.start + a.depth + 1):
        ref[f] = x24(bytes(emu.save()[RAM_OFF:RAM_OFF + RAM_LEN]))
        if f < a.start + a.depth:
            emu.step(ps[f])

    # the loop above consumed the emulator, so rebuild the start state
    emu = Emu()
    for f in range(a.start):
        emu.step(ps[f])
    frontier = [(emu.save(), b'')]

    t0 = time.time()
    best_gain = 0
    if not a.quiet:
        print(f"{'frame':>6} {'beam x24':>9} {'TAS x24':>9} {'gain px':>8} {'n':>5}")
    for d in range(1, a.depth + 1):
        seen = {}
        for st, path in frontier:
            for pad in PADS:
                emu.load(st)
                emu.step(pad)
                nst = emu.save()
                ram = bytes(nst[RAM_OFF:RAM_OFF + RAM_LEN])
                if not alive(ram):
                    continue
                k = coarse(ram)
                if k not in seen:
                    seen[k] = (nst, path + bytes([pad]))
        items = sorted(seen.values(),
                       key=lambda p: -x24(bytes(p[0][RAM_OFF:RAM_OFF + RAM_LEN])))
        frontier = items[:a.beam]
        bx = x24(bytes(frontier[0][0][RAM_OFF:RAM_OFF + RAM_LEN]))
        f = a.start + d
        gain = (bx - ref[f]) / 256.0
        best_gain = max(best_gain, gain)
        if not a.quiet:
            print(f"{f:>6} {bx:>9} {ref[f]:>9} {gain:>8.2f} {len(seen):>5}")
        if time.time() - t0 > a.budget:
            print(f"time cap at depth {d}")
            break
    print(f"\nbest gain over the TAS: {best_gain:.2f} px = {best_gain * 256 / 640:.2f} frames")


if __name__ == '__main__':
    main()
