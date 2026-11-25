#!/usr/bin/env python3
"""Chase the room-4 ramp: does buying the 24 px/frame row earlier pay off?

Room 4 of 8-4 is water.  The only horizontal loss in the TAS's 696 frames is the ramp
(0 -> 24 sixteenths of a px/frame), and the ramp is slow because the player is *grounded*
for its first 22 frames (grounded water selects the +-16 row, `X_Physics` at $b51c).
The row-2 (+-16) cap and the row-1 (+-24) cap differ, so the question is whether pressing
A (swim stroke -> Player_State = 1 -> airborne row) earlier buys frames.

This sweeps "the first frame that holds A" over the TAS's own pad tail and reports, for each
variant, the frame at which the pipe collision latches (`GES 2`) and the state right before
it.  Nothing is inferred from a model: every number is cynes.

    python tools/endgame/ramp84.py --sweep 16719 16750
    python tools/endgame/ramp84.py --variants        # a few hand-written tails
"""
import argparse
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.dirname(_HERE))

import endgame.common as C  # noqa: E402

A_BTN = 0x80


def byte(st, addr):
    return int(st[C.N.RAM_OFF + addr])


def x24(st):
    return (byte(st, 0x6D) << 16) | (byte(st, 0x86) << 8) | byte(st, 0x400)


def run(emu, st0, lo, hi, pads, a_from=None, a_to=None, a_every=None, ormask=None):
    """Replay [lo, hi) from st0 with A forced on for frames in the window given."""
    emu.load(st0)
    coll = None
    s_at24 = None
    st = st0
    maxy = 0
    for fr in range(lo, hi):
        pad = pads[fr]
        if a_from is not None and fr >= a_from and (a_to is None or fr < a_to):
            pad |= A_BTN
        if a_every and (fr - a_every[0]) % a_every[1] == 0:
            pad |= A_BTN
        if ormask and ormask[0] <= fr < ormask[1]:
            pad |= ormask[2]
        emu.step(pad)
        st = emu.save()
        if s_at24 is None and byte(st, 0x57) == 24 and byte(st, 0x0700) == 24:
            s_at24 = fr + 1
        maxy = max(maxy, byte(st, 0x00CE))
        if coll is None and byte(st, 0x0E) == 2:
            coll = (fr + 1, x24(st), byte(st, 0x1D), byte(st, 0x00CE))
    return dict(coll=coll, s24=s_at24, end=(x24(st), byte(st, 0x57), byte(st, 0x0E),
                                            byte(st, 0x74E), byte(st, 0x1D), byte(st, 0x779)),
                maxy=maxy)


def dsweep(emu, st0, lo, frames, pads):
    """Max per-frame increase of $57 over all 256 pads, from the TAS state at each frame."""
    print('%5s %4s %2s | %s' % ('frame', 's', 'st', 'max ds (pad / new s / new st) and histogram'))
    emu.load(st0)
    for fr in range(lo, max(frames) + 1):
        st = emu.save()
        if fr in frames:
            tst = st
            hist = {}
            best = None
            for pad in range(256):
                emu.load(st)
                emu.step(pad)
                n = emu.save()
                ds = byte(n, 0x57) - byte(st, 0x57)
                hist[ds] = hist.get(ds, 0) + 1
                if best is None or ds > best[0]:
                    best = (ds, pad, byte(n, 0x57), byte(n, 0x1D), byte(n, 0x0E))
            print('%5d %4d %2d | max ds %d with pad %02x -> s %d st %d ges %d   hist %s' % (
                fr, byte(st, 0x57), byte(st, 0x1D), best[0], best[1], best[2], best[3], best[4],
                sorted(hist.items())))
            emu.load(tst)
        emu.step(pads[fr])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--lo', type=int, default=16719)
    ap.add_argument('--hi', type=int, default=17500)
    ap.add_argument('--sweep', nargs=2, type=int, metavar=('A', 'B'),
                    help='sweep the first A-holding frame over [A, B)')
    ap.add_argument('--variants', action='store_true')
    ap.add_argument('--dsweep', nargs='*', type=int,
                    help='max per-frame $57 increase over all 256 pads at these frames')
    ap.add_argument('--hold', type=int, default=0, help='keep A on from a_from to a_to= a_from+hold')
    args = ap.parse_args()
    pads = C.pads()
    emu, st0 = C.replay_to(args.lo)
    if args.dsweep:
        dsweep(emu, st0, args.lo, args.dsweep, pads)
        return
    base = run(emu, st0, args.lo, args.hi, pads)
    print('%-22s %-28s %-8s %s' % ('variant', 'collision frame/x24/st/y', 's==24 at', 'end x24 s ges area st task74f'))
    print('%-22s %-28s %-8s %s' % ('TAS', base['coll'], base['s24'], base['end']))
    if args.sweep:
        for t0 in range(args.sweep[0], args.sweep[1]):
            r = run(emu, st0, args.lo, args.hi, pads, a_from=t0,
                    a_to=(t0 + args.hold if args.hold else None))
            print('%-22s %-28s %-8s %s' % ('A from %d' % t0, r['coll'], r['s24'], r['end']))
    if args.variants:
        for name, kw in [('L+R (03) ramp 719-761', dict(ormask=(16719, 16761, 0x02))),
                         ('L+R ramp whole room', dict(ormask=(16719, 17415, 0x02))),
                         ('R forced 719-761', dict(ormask=(16719, 16761, 0x01))),
                         ('L+R 719-6800', dict(ormask=(16719, 16800, 0x02))),
                         ('no direction 719-761', dict(ormask=(16719, 16761, 0x00)))]:
            r = run(emu, st0, args.lo, args.hi, pads, **kw)
            print('%-22s %-28s %-8s %s' % (name, r['coll'], r['s24'], r['end']))


if __name__ == '__main__':
    main()
