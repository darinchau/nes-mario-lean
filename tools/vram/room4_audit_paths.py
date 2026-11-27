"""Independent audit: does every room-4 frame follow `Room4WaterStep.update`?

Checks the ROM against a literal Python transcription of
`NesMario/Endgame/Room4WaterStep.lean`'s `update`/`Input`, frame by frame, on
(a) the HappyLee replay, and (b) any other saved pads handed in.

Per transition we ask: does there EXIST an `Input` (pad, collision, ground,
suppress, arrest, idle) with `update a u = b`?  The `Input` domain is enumerated
exhaustively (160 classes, which is the full quotient of the 2^32 literal domain
once you note that `update` reads `collision` only through `lr &&& collision` and
`pad` only through `pad &&& 3`, `pad &&& 127`).

Read-only for tracked files: reads .cache/, writes only .cache/.
Usage (repo root):  PYTHONUTF8=1 python .cache/audit_paths.py [--frames N]
"""
import argparse
import os
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'tools'))

from search.nes import Emu                     # noqa: E402
from endgame import common as C                # noqa: E402

ENTRY = 16719
ENTRY_STATE = os.path.join(ROOT, '.cache', 'r4_entry.npy')

X_SPEED, X_MOVEFORCE, XABS, FACE, MDIR, RUNSPD = 0x57, 0x0705, 0x0700, 0x33, 0x45, 0x0703
PSTATE, SWIMFLAG, GES, XPAGE, XPOS, XSUB = 0x1D, 0x0704, 0x0E, 0x6D, 0x86, 0x0400
COLLIDE = 0x0490

# ---------------------------------------------------------------------------
# literal transcription of NesMario/Endgame/Room4WaterStep.lean `update`


def hi(w):
    return (w >> 8) & 0xFF


def frac(w):
    return w & 0xFF


def abs8(b):
    return (256 - b) & 0xFF if b & 0x80 else b


def v_of(a):
    return 0 if a[0] & 0x8000 else a[0]


def c_of(a):
    return 0 if a[2] == a[3] else 152


def update(a, pad, collision, ground, suppress, arrest, idle):
    sf, ab, face, direc, running = a
    if idle:
        return a
    single = 208 if (running != 0 or ab >= 33) else 152
    adder = single if face == direc else single + single
    raw = pad & 3
    lr = 0 if suppress else raw
    skid = (pad & 127) != 0 and raw != direc and ab < 11
    old = 0 if skid else sf
    f = lr if lr != 0 else face
    d = face if skid else direc
    mask = lr & collision
    impose = ground or lr != 0
    right = (mask & 1) != 0 or (mask == 0 and (old & 0x8000) != 0)
    if (not impose) or (mask == 0 and hi(old) == 0):
        moved = old
    else:
        w = (old + adder) & 0xFFFF if right else (old - adder) & 0xFFFF
        cap = 16 if ground else 24
        if right:
            s = hi(w) if ((hi(w) - cap) & 0xFF) & 0x80 else cap
        else:
            s = ((-cap) & 0xFF) if (((hi(w) + cap) & 0xFF) & 0x80) else hi(w)
        moved = (s << 8) | frac(w)
    speed = hi(moved)
    absp = abs8(speed) if impose else ab
    direc2 = d if speed == 0 else (2 if speed & 0x80 else 1)
    running2 = ab if ab >= 28 else (0 if (pad & 127) != 0 and raw == direc else running)
    return ((frac(moved) if arrest else moved), absp, f, direc2, running2)


# input classes: pad only matters as (raw, any of the low 7 bits)
PAD_CLASSES = [(0, 0), (0, 1), (1, 1), (2, 1), (3, 1)]


def reachable(a):
    """All `b` such that some `Input` gives `update a u = b`."""
    out = set()
    for raw, anybit in PAD_CLASSES:
        pad = raw | (0x04 if anybit and raw == 0 else 0)
        for collision in range(4):
            for ground in (0, 1):
                for suppress in (0, 1):
                    for arrest in (0, 1):
                        lr = 0 if suppress else raw
                        if collision & ~lr:
                            continue        # mask = lr &&& collision only sees those bits
                        out.add(update(a, pad, collision, ground, suppress, arrest, 0))
    out.add(a)                              # idle
    return out


def project(ram):
    return ((ram[X_SPEED] << 8) | ram[X_MOVEFORCE], ram[XABS], ram[FACE], ram[MDIR],
            ram[RUNSPD])


def x24(ram):
    return (ram[XPAGE] << 16) | (ram[XPOS] << 8) | ram[XSUB]


# ---------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--frames', type=int, default=700, help='transitions to audit')
    ap.add_argument('--no-cache', action='store_true')
    args = ap.parse_args()

    ps = C.pads()
    emu = Emu()
    if os.path.exists(ENTRY_STATE) and not args.no_cache:
        emu.load(np.load(ENTRY_STATE))
        src = 'cached state_at(%d)' % ENTRY
    else:
        for i in range(ENTRY):
            emu.step(ps[i])
        np.save(ENTRY_STATE, emu.save())
        src = 'replayed %d frames' % ENTRY
    print('entry: %s; project = %s (entry tuple is (0, 0, 1, 0, 0))'
          % (src, project(emu.ram())))

    proj = [project(emu.ram())]
    meta = [dict(f=ENTRY, x24=x24(emu.ram()), st=emu.r(PSTATE), swim=emu.r(SWIMFLAG),
                 ges=emu.r(GES), coll=emu.r(COLLIDE))]
    for t in range(args.frames):
        f = ENTRY + t
        emu.step(ps[f])
        proj.append(project(emu.ram()))
        meta.append(dict(f=f + 1, x24=x24(emu.ram()), st=emu.r(PSTATE), swim=emu.r(SWIMFLAG),
                         ges=emu.r(GES), coll=emu.r(COLLIDE)))

    bad = []
    for t in range(args.frames):
        a, b = proj[t], proj[t + 1]
        if b not in reachable(a):
            bad.append(t)

    # invariants the model's table selection relies on
    maxabs = max(m['st'] for m in meta), max(p[1] for p in proj)
    print('frames audited: %d (%d..%d pads), states %d' % (args.frames, ENTRY,
                                                           ENTRY + args.frames - 1, len(proj)))
    print('max $0700 = %d, max $0703 = %d, max Player_State = %d'
          % (max(p[1] for p in proj), max(p[4] for p in proj), maxabs[0]))
    print('violations: %d' % len(bad))
    for t in bad:
        m = meta[t + 1]
        print('  t=%d frame=%d  %s -> %s   pad=%#04x  x24 %d->%d  st=%d swim=%d ges=%d coll=%#x'
              % (t, ENTRY + t, proj[t], proj[t + 1], ps[ENTRY + t], meta[t]['x24'], m['x24'],
                 m['st'], m['swim'], m['ges'], m['coll']))
        cands = sorted(reachable(proj[t]))
        print('    model reach: %s' % cands)
    return 0


if __name__ == '__main__':
    sys.exit(main())
