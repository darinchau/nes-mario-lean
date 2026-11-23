"""ACE movie (BizHawk .bk2) replay experiments in cynes.

Usage:
  python tools/ace_replay.py [movie.bk2] [--frames N] [--dump ram.npy] [--pads pads.bin]

Prints the same milestone tuple as tools/replay.py so the two movies are comparable,
plus PC-relevant signals for the ACE part: has_crashed (JAM), and the SMB "game engine"
state. `--pads` writes the per-frame cynes controller bitmask (one byte/frame), which is
exactly the input file format of `nesmario replay`.
"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(__file__))
import cynes  # noqa: E402
from bk2 import parse_bk2  # noqa: E402
from replay import boot  # noqa: E402

ROOT = os.path.join(os.path.dirname(__file__), '..')


def state(nes):
    return (nes[0x75F], nes[0x75C], nes[0x0760], nes[0x0770], nes[0x0772], nes[0x000E])


def main():
    args = sys.argv[1:]
    movie = os.path.join(ROOT, 'SMB_GameEndGlitch_ACE_TAS.bk2')
    n = None
    dump = None
    pads_out = None
    i = 0
    while i < len(args):
        a = args[i]
        if a == '--frames':
            n = int(args[i + 1]); i += 2
        elif a == '--dump':
            dump = args[i + 1]; i += 2
        elif a == '--pads':
            pads_out = args[i + 1]; i += 2
        else:
            movie = a; i += 1
    hdr, frames = parse_bk2(movie)
    if n is None:
        n = len(frames)
    frames = frames[:n]
    print(f'{os.path.basename(movie)}: {len(frames)} frames, core {hdr.get("Core")}, '
          f'MD5 {hdr.get("MD5")}')

    nes = boot()
    if pads_out:
        open(pads_out, 'wb').write(bytes(f.p1 for f in frames))
    dumps = None if dump is None else np.zeros((len(frames), 0x800), dtype=np.uint8)

    prev = None
    start = None
    first_crash = None
    for i, f in enumerate(frames):
        if f.reset:
            print(f'frame {i}: reset flag')
            nes.reset()
        nes.controller = f.p1
        nes.step()
        if dumps is not None:
            dumps[i] = [nes[a] for a in range(0x800)]
        cr = nes.has_crashed
        if cr and first_crash is None:
            first_crash = i
            print(f'frame {i}: CPU CRASHED (JAM)')
        st = state(nes)
        if st != prev:
            print(i, 'W%d-%d area%d OperMode%d Task%d GES%d' % (st[0] + 1, st[1] + 1, *st[2:]),
                  'ITC', nes[0x77F], 'x', nes[0x6D] * 256 + nes[0x86], 'crashed' if cr else '')
            prev = st
        if start is None and st[3] == 1 and st[4] == 3 and st[5] == 8:
            start = i
    if dumps is not None:
        np.save(dump, dumps)
        print('wrote', dump)
    print('first GES8 frame', start, 'has_crashed', nes.has_crashed, 'first_crash',
          first_crash)


if __name__ == '__main__':
    main()
