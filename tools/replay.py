"""Replay an FM2 movie in cynes and print game-mode milestones.

Sync recipe (verified): power on, step 1 frame, reset, then feed FM2 frame i
on step i. Without the 1-frame pre-step + reset the run desyncs in 1-1.
Usage: python tools/replay.py [movie.fm2]
"""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
import cynes
from fm2 import parse_fm2

ROM = os.path.join(os.path.dirname(__file__), '..', 'super-mario.nes')


def boot():
    """Deterministic power-on. cynes leaves savestate byte 24 (CPU-side flag)
    uninitialised (0 or 8 at random per process), which desyncs replays; force 0."""
    nes = cynes.NES(ROM)
    st = nes.save()
    st[24] = 0
    nes.load(st)
    nes.step(1)
    nes.reset()
    return nes


def milestones(path):
    fr = parse_fm2(path)
    nes = boot()
    prev = None
    start = axe = None
    for i, (_, m) in enumerate(fr):
        nes.controller = m
        nes.step()
        st = (nes[0x75f], nes[0x75c], nes[0x760], nes[0x770], nes[0x772], nes[0x0e])
        if st != prev:
            print(i, 'W%d-%d area%d OperMode%d Task%d GES%d' % (st[0] + 1, st[1] + 1, *st[2:]),
                  'ITC', nes[0x77f], 'x', nes[0x6d] * 256 + nes[0x86])
            if start is None and st[3] == 1 and st[4] == 3 and st[5] == 8:
                start = i
            if axe is None and st[3] == 2:
                axe = i
            prev = st
    if start is not None and axe is not None:
        n = axe - start
        print(f'1-1 first PlayerCtrl frame {start}, axe frame {axe}: {n} frames = {n / 60.0988:.3f} s')


if __name__ == '__main__':
    milestones(sys.argv[1] if len(sys.argv) > 1 else
               os.path.join(os.path.dirname(__file__), '..', 'happylee_4m54_032_official.fm2'))
