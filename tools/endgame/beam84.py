#!/usr/bin/env python3
"""Beam search on the *real* 8-4 room-4 physics (cynes), hunting frames below the TAS's 696.

Why a beam and not a model: the horizontal rule is trivial (dx24 = 16*s, s <= 24 in water),
but whether the player may *hold* s = 24 depends on the vertical path (the corridor's blocks
stall a flat-out run: see `ramp84.py --sweep`, where holding A from any frame stops the player
at x24 ~ 31k-41k).  So the search plays the game instead of modelling it.

Scoring is greedy on x24 (distance covered), which is exactly the quantity a lower bound is
about.  Pad alphabet is the four that can matter horizontally plus "no input":
    00 none, 01 right, 81 right+A (swim stroke), 03 both, 83 both+A

    python tools/endgame/beam84.py --beam 64 --start 16719
"""
import argparse
import os
import sys
import time

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.dirname(_HERE))

import endgame.common as C  # noqa: E402

PADS = [0x00, 0x01, 0x81, 0x03, 0x83]
RAM = C.N.RAM_OFF


def feat(st):
    b = [int(v) for v in st[RAM:RAM + 0x800]]
    x24 = (b[0x6D] << 16) | (b[0x86] << 8) | b[0x400]
    return dict(x24=x24, s=b[0x57], abs=b[0x700], st=b[0x1D], ges=b[0x0E],
                area=b[0x74E], y=b[0xCE], op=b[0x770])


def score(f):
    # distance first; keep states near the corridor height as a tie-break
    return f['x24'] * 4 - abs(f['y'] - 122)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--start', type=int, default=16719)
    ap.add_argument('--beam', type=int, default=64)
    ap.add_argument('--frames', type=int, default=720)
    args = ap.parse_args()
    ps = C.pads()
    emu, st0 = C.replay_to(args.start)
    target = 275536            # pipe-collision x24 reached by the TAS at frame 17415
    beam = [(score(feat(st0)), st0, None)]
    best = feat(st0)['x24']
    hits = []
    t0 = time.time()
    maxx = 0
    for k in range(args.frames):
        fr = args.start + k
        cand = []
        for sc, st, hist in beam:
            for pad in PADS:
                emu.load(st)
                emu.step(pad)
                nst = emu.save()
                f = feat(nst)
                if f['op'] != 1 or f['area'] != 0:
                    continue
                if f['ges'] == 2:                       # pipe collision latched
                    hits.append((fr + 1, f['x24'], hist))
                    continue
                cand.append((score(f), nst, hist))
                if f['x24'] > best:
                    best = f['x24']
                maxx = max(maxx, f['x24'])
        if hits:
            break
        if not cand:
            print('beam died at frame %d' % (fr + 1))
            break
        cand.sort(key=lambda t: -t[0])
        # dedupe on (x24//2, y, s) so the beam does not collapse onto one trajectory
        seen, beam = set(), []
        for sc, st, hist in cand:
            f = feat(st)
            k2 = (f['x24'] // 2, f['y'], f['s'])
            if k2 in seen:
                continue
            seen.add(k2)
            beam.append((sc, st, hist))
            if len(beam) >= args.beam:
                break
        if k % 50 == 0 or k < 5:
            print('frame %d  best x24 %d (%.1f px)  s %d  y %d  %.0fs' % (
                fr + 1, best, best / 256.0, feat(beam[0][1])['s'], feat(beam[0][1])['y'],
                time.time() - t0))
    dt = time.time() - t0
    if hits:
        fr, x, hist = min(hits)
        print('COLLISION at frame %d (TAS 17415) x24 %d, %d frames earlier = %s' % (
            fr, x, 17415 - fr, 'IMPROVEMENT' if fr < 17415 else 'no better'))
    else:
        print('no collision within %d frames from %d; best x24 %d (%.1f px) after %.0fs' % (
            args.frames, args.start, best, best / 256.0, dt))


if __name__ == '__main__':
    main()
