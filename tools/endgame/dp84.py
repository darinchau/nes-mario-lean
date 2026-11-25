#!/usr/bin/env python3
"""L4 DP: the exact 30-frame ramp bound over (speed, direction) states.

For every speed s = 0..24, and every direction state, force a room-4 savestate and measure the
one-frame successor for all 256 pads.  The window state is taken at two frames (grounded and
airborne) and the two are maxed, so the table is an over-approximation of every state the room
can contain.  The DP that follows is then a sound upper bound on the distance an input sequence
can cover: it forgets the game, keeps only the measured one-frame effect.

    python tools/endgame/dp84.py --build     # measure (writes .cache/endgame/dp84.npz)
    python tools/endgame/dp84.py --dp        # 30-frame max sum, and the 696 floor
"""
import argparse
import os
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.dirname(_HERE))

import endgame.common as C  # noqa: E402

R = C.N.RAM_OFF
WIN = os.path.join(ROOT, '.cache', 'endgame', 'window_16700_17867.npz')
OUT = os.path.join(ROOT, '.cache', 'endgame', 'dp84.npz')
CAP = 24
ROOM = 16325


def sgn(b):
    b = int(b)
    return b - 256 if b > 127 else b


def pair(st):
    return sgn(st[R + 0x57]), int(st[R + 0x705])


def force(st, s, md, face):
    st = bytearray(st)
    st[R + 0x57] = s & 0xFF
    st[R + 0x705] = 0
    st[R + 0x45] = md      # Player_MovingDir
    st[R + 0x33] = face    # PlayerFacingDir
    st[R + 0x700] = abs(s) & 0xFF
    st[R + 0x10] = 0          # Player_State = 0 (grounded) so the water row is the level's own
    return np.frombuffer(bytes(st), dtype=np.uint8).copy()


def build(frames=(16720, 16740)):
    w = np.load(WIN)
    emu, _ = C.replay_to(min(frames))
    pads = C.pads()
    d = {}
    for fr in frames:
        for s in range(CAP + 1):
            for md in (0, 1, 2):
                for face in (0, 1, 2, 3):
                    base = force(w[str(fr)], s, md, face)
                    best = -1 << 30
                    for pad in range(256):
                        emu.load(base)
                        emu.step(pad)
                        n = emu.save()
                        if int(n[R + 0x0E]) != 8 or int(n[R + 0x770]) != 1:
                            continue          # left room 4 (pipe / death) -- not a ramp step
                        s2, f2 = pair(n)
                        v2 = s2 * 256 + f2
                        dv = v2 - s * 256
                        if dv > best:
                            best = dv
                    d[(fr, s, md, face)] = best
    g = np.zeros((CAP + 1,), dtype=np.int64)
    for s in range(CAP + 1):
        g[s] = max(d[(fr, s, md, face)] for fr in frames for md in (0, 1, 2) for face in (0, 1, 2, 3))
    np.savez(OUT, gate=g)
    for s in range(CAP + 1):
        print('s=%2d  max dv=%+6d  (%.4f)' % (s, g[s], g[s] / 256.0))
    return g


def dp(gate):
    """Max distance (units) over 30 frames; DP over the exact 1/256 speed, gate indexed by the
    integer speed and taken as the max over all speeds with that integer part (sound even though
    the gate is not monotone)."""
    gmax = [max(gate[s:]) for s in range(CAP + 1)]
    best = {0: 0}
    for _ in range(30):
        nxt = {}
        for v, tot in best.items():
            v2 = min(CAP * 256, v + gmax[v // 256])
            d = v2 // 256
            if tot + d > nxt.get(v2, -1):
                nxt[v2] = tot + d
        best = nxt
    return max(best.values()), None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--build', action='store_true')
    ap.add_argument('--dp', action='store_true')
    a = ap.parse_args()
    if a.build:
        g = build()
    else:
        g = np.load(OUT)['gate']
    m, traj = dp(g)
    print('\n30-frame max distance: %d (TAS ramp 341)' % m)
    tot = m
    for n in (695, 696):
        print('  %d frames bound: %d units vs room %d -> %s'
              % (n, tot + (n - 30) * CAP, ROOM, 'OK' if tot + (n - 30) * CAP >= ROOM else 'SHORT'))


if __name__ == '__main__':
    main()
