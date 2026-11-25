"""Beam search for the earliest axe touch, with the game itself as the oracle.

Every node is a cynes savestate, so the search cannot be wrong about the physics.  The TAS's
own line is replayed alongside and forced into the beam, so the search is self-checking: it
must find the TAS's touch frame if nothing better exists.

Finish test: `OperMode` ($0770) becomes 2 in the frame the axe handler runs.
"""

import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import Emu, pads

ALPHA = [0x00, 0x01, 0x02, 0x03, 0x40, 0x41, 0x42, 0x43]
START = 17588          # the room's first frame; room frame 17588 is t = 1
END = 17872
BEAM = 200
OPERMODE = 0x0770


def st(buf):
    return np.frombuffer(buf, dtype=np.uint8).copy()


def x24(emu):
    return emu.nes[0x006D] * 65536 + emu.nes[0x0086] * 256 + emu.nes[0x0400]


def key(emu):
    return (x24(emu) >> 5, emu.nes[0x00CE] >> 2, emu.nes[0x009F] >> 2, emu.nes[0x0456])


def main():
    ps = pads()
    emu = Emu()
    for f in range(START + 1):
        emu.step(ps[f])
    beam = [(bytes(emu.save()), x24(emu))]
    mine = (bytes(emu.save()), x24(emu))        # the TAS's own line
    print(f'beam search from frame {START} (t={START - 17588 + 1}), '
          f'{len(ALPHA)} pads, beam {BEAM}')
    for f in range(START + 1, END + 1):
        t = f - 17588 + 1
        kids, seen, fin = [], set(), None
        for st_, _ in beam:
            for pad in ALPHA:
                emu.load(st(st_))
                emu.step(pad)
                if emu.nes[OPERMODE] == 2:
                    fin = (t, pad, x24(emu), emu.nes[0x00CE])
                k = key(emu)
                if k in seen:
                    continue
                seen.add(k)
                kids.append((bytes(emu.save()), x24(emu)))
        emu.load(st(mine[0]))
        emu.step(ps[f])
        if emu.nes[OPERMODE] == 2:
            fin = (t, ps[f], x24(emu), emu.nes[0x00CE])
        mine = (bytes(emu.save()), x24(emu))
        kids.append(mine)
        kids.sort(key=lambda n: -n[1])
        beam = kids[:BEAM]
        if fin or t % 20 == 0 or f > 17860:
            print(f'  f={f} t={t:3d} kids={len(kids):5d} best={beam[0][1]:8d} '
                  f'tas={mine[1]:8d} y={emu.nes[0x00CE]:3d}'
                  + (f'  FINISH pad={fin[1]:#04x} x24={fin[2]} y={fin[3]}' if fin else ''))
        else:
            print(f'  f={f} t={t:3d} kids={len(kids):5d} best={beam[0][1]:8d} best-tas_delta='
                  f'{beam[0][1] - mine[1]:+d}')
        if fin:
            print(f'FINISH at t={fin[0]} (frame {f}), pad {fin[1]:#04x}, '
                  f'x24 {fin[2]}, y {fin[3]}')
            return
    print('no finish found in the beam window')


if __name__ == '__main__':
    main()
