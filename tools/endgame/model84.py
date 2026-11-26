#!/usr/bin/env python3
"""L4: a three-byte automaton for the room-4 ramp, checked against the TAS and then optimised.

The speed of the level is the 8.8 pair `($57, $0705)`; one frame adds the friction pair
`($0701, $0702)` and clamps `$57` to `MaximumRightSpeed`.  The friction is doubled exactly when
`PlayerFacingDir ($33) != Player_MovingDir ($45)` at the moment `ImposeFriction` runs, and
`GetPlayerAnimSpeed` (called first) zeroes the speed when the pad pushes against a sub-11 speed
("skid").  This module predicts the next speed from `(v, md, facing, pad)` only, checks that
prediction frame by frame against the TAS, and then runs the 30-frame DP on it.

    python tools/endgame/model84.py --check     # TAS trajectory vs the automaton
    python tools/endgame/model84.py --dp        # 30-frame optimum, and the 696 floor
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(
    os.path.abspath(__file__)))), 'tools'))

import endgame.common as C  # noqa: E402

R = C.N.RAM_OFF
F1, F2 = 152, 304                  # single / doubled water friction ($98)
VSTAR = 11 * 256                   # skid reset threshold (|$0700| < 11)
VMAX = 24 * 256                    # MaximumRightSpeed in the water (y=1 row)
ROOM = 16325                       # units still to travel at 16719 (notes/68)
START = 16719
SKID = [[0x03], [0x02], [0x01], [0x00]]


def sgn(b):
    b = int(b)
    return b - 256 if b > 127 else b


def pair(st):
    return sgn(st[R + 0x57]) * 256 + int(st[R + 0x705])


def step(s, f, md, face, pad):
    """(s', f', md', face'): $57, $0705, $45, $33 after one frame.

    Measured rules (all three verified against W16719-W16737 single steps):
    - a *real* skid (pad presses against the motion, |v| < 11) zeroes the speed and the frame
      moves 0 (W16720 pad 03: 1.1875 -> 0);
    - friction is added only when a direction is held, and it is doubled when the frame-start
      facing differs from the moving direction (W16720 pad 01: doubled although the pad is the
      moving direction, because $33 still holds the previous frame's 3);
    - the clamp touches $57 only, so the pair may sit at 24 + f/256, but the level advances by
      16*$57.
    """
    v = s * 256 + f
    d = pad & 3
    moving = v != 0
    against = (d == 3 and moving) or (v > 0 and d == 2) or (v < 0 and d == 1)
    if against and abs(v) < VSTAR:
        v = 0
    if d:                                      # ImposeFriction runs only with a direction held
        v += F2 if face != md else F1
        f = v & 0xFF
        s = v >> 8
        if s > 24:
            s = 24
        v = s * 256 + f
    face = d if d else face
    if v > 0:
        md = 1
    elif v < 0:
        md = 2
    return s, f, md, face


def check():
    w = [x for x in os.listdir(os.path.join(os.path.dirname(os.path.dirname(
        os.path.dirname(os.path.abspath(__file__)))), '.cache', 'endgame'))
        if x.startswith('window_')][0]
    win = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(
        os.path.abspath(__file__)))), '.cache', 'endgame', w)
    import numpy as np
    W = np.load(win)
    pads = C.pads()
    st = W[str(START)]
    cur = (sgn(st[R + 0x57]), int(st[R + 0x705]), int(st[R + 0x45]), int(st[R + 0x33]))
    print('start: $57=%d $0705=%d md=%d face=%d' % cur)
    bad = 0
    for fr in range(START, START + 30):
        p = int(pads[fr])
        pred = step(*cur, p)
        n = W[str(fr + 1)]
        got = (sgn(n[R + 0x57]), int(n[R + 0x705]), int(n[R + 0x45]), int(n[R + 0x33]))
        if got != pred:
            bad += 1
            print('frame %d pad %02x: model %s | TAS %s' % (fr, p, pred, got))
        cur = got
    print('mismatched frames: %d / 30' % bad)


def dp():
    # dict DP over reachable (s, f, md, face); the pad only matters through pad & 3
    cur = {(0, 0, 0, 1): 0}
    traj = []
    for _ in range(30):
        nxt = {}
        for (s, f, md, face), b in cur.items():
            for d in range(4):
                s2, f2, md2, face2 = step(s, f, md, face, d)
                cand = b + s2
                k = (s2, f2, md2, face2)
                if nxt.get(k, -1) < cand:
                    nxt[k] = cand
        cur = nxt
        traj.append(max(cur.values()))
        print('  frame %2d: %5d states, best %3d' % (len(traj), len(cur), traj[-1]))
    print('model 30-frame optimum: %d (TAS 341)' % traj[-1])
    tot = traj[-1]
    for n in (695, 696):
        s = tot + (n - 30) * 24
        print('  %d frames: %d units vs room %d -> %s' % (n, s, ROOM, 'OK' if s >= ROOM else 'SHORT'))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--dp', action='store_true')
    a = ap.parse_args()
    if a.check:
        check()
    if a.dp:
        dp()


if __name__ == '__main__':
    main()
