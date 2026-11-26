"""Exhaustive single-frame equivalence check: `ramp.step_map` vs the running ROM.

The physics is a fixed function of the console state, so the model does not have to be checked
along *the TAS's* trajectory only -- it can be checked at every state the room can put the player
in.  This harness patches RAM inside a savestate (position taken from a real standing frame, so
the player stays grounded), then steps one frame and compares the horizontal outputs with
`accel_abs.step_map`:

    (Player_X_Speed, Player_X_MoveForce, x24, PlayerFacingDir, Player_MovingDir)

What is *not* covered: states the player can never be in (the patch is applied to states the room
does not produce, but the comparison is only meaningful where `Player_State` stays 0, i.e. on the
floor).  Mismatches here mean the map has a branch the trace never exercised.
"""

import itertools
import os

import numpy as np

import accel_abs as A
import ramp
from search import nes as N
from common import Emu, pads

ROOM_FRAME = 17750          # inside the 40-frame ground run at y = 128 (17744..17783)
STATE = os.path.join(os.path.dirname(__file__), '..', '..', '.cache', 'endgame',
                     'st_%d.bin' % ROOM_FRAME)


def get_state():
    if os.path.exists(STATE):
        return open(STATE, 'rb').read()
    ps = pads()
    emu = Emu()
    st = None
    for f in range(ROOM_FRAME + 1):
        if f == ROOM_FRAME:
            st = emu.save()
        emu.step(ps[f])
    open(STATE, 'wb').write(st)
    return st


def patch(test=0x100):
    ps = pads()
    emu = Emu()
    st = bytearray(get_state())
    ps_ = ps

    def rd(a):
        return int(st[N.RAM_OFF + a])

    def wr(a, v):
        st[N.RAM_OFF + a] = v & 0xFF

    out = {
        'state': rd(0x1D), 'ges': rd(0x0E), 'area': rd(0x74E), 'page': rd(0x6D),
        'x': rd(0x86), 'sub': rd(0x400), 'y': rd(0xCE), 'collide': rd(0x490),
    }
    return bytes(st), out


def main():
    ps = pads()
    st0, info = patch()
    print('patched-from state:', {k: (v if isinstance(v, int) else '...') for k, v in info.items()})
    emu = Emu()
    # `step_map` takes (V, facing, md, mode, pad, ges, area) only: it has no `RunningTimer`
    # and no `RunningSpeed`, so those are held at 0 for the equivalence run.  The other entries
    # are diagnostics for the inputs the model does not take, printed with their reading.
    VARIANTS = [('base', {}, 'g'), ('rspeed40', {'rspeed': 40}, 'g'),
                ('ges7', {'ges': 7}, 'g'), ('area0', {'area': 0}, 'g')]
    for name, extra, mode in VARIANTS:
      stats = {'agree': 0, 'mismatch': 0, 'cases': 0, 'nonground': 0}
      first = []
      for hi, mf, facing, md, pad in itertools.product(
            range(0, 41), (0, 96, 192, 240), (1, 2), (0, 1, 2),
            (0x01, 0x02, 0x03, 0x40, 0x41, 0x42, 0x43)):
        st = bytearray(st0)
        base = N.RAM_OFF

        def wr(a, v):
            st[base + a] = v & 0xFF
        wr(0x57, hi)
        wr(0x705, mf)
        wr(0x700, hi)
        wr(0x33, facing)
        wr(0x45, md)
        wr(0x703, 0)
        wr(0x783, 0)          # RunningTimer: an input `step_map` does not take
        wr(0x70B, 0)
        for k, v in extra.items():
            wr({'rspeed': 0x703, 'ges': 0x0E, 'area': 0x74E, 'state': 0x1D,
                'md': 0x45}[k], v)
        wr(0x1D, 0)
        emu.load(np.asarray(st, dtype=np.uint8))
        before = (int(emu.r(0x6D)) * 65536 + int(emu.r(0x86)) * 256 + int(emu.r(0x400)))
        emu.step(pad)
        after = (int(emu.r(0x6D)) * 65536 + int(emu.r(0x86)) * 256 + int(emu.r(0x400)))
        spd2, mf2 = int(emu.r(0x57)), int(emu.r(0x705))
        f2, m2, st2 = int(emu.r(0x33)), int(emu.r(0x45)), int(emu.r(0x1D))
        dx = after - before
        ges = extra.get('ges', info['ges'])
        area = extra.get('area', info['area'])
        v2, fm2, mm2, s2 = ramp.step_map(((hi << 8) | mf, facing, md), mode, pad, ges, area)
        stats['cases'] += 1
        if st2 != 0:
            stats['nonground'] += 1
        ok = (spd2 == (v2 >> 8) and mf2 == (v2 & 0xFF) and dx == 16 * s2
              and f2 == fm2 and m2 == mm2)
        if ok:
            stats['agree'] += 1
        else:
            stats['mismatch'] += 1
            if len(first) < 25:
                first.append(dict(hi=hi, mf=mf, facing=facing, md=md, pad=hex(pad),
                                  rom=dict(speed=spd2, mf=mf2, dx=dx, facing=f2, md=m2, state=st2),
                                  model=dict(speed=v2 >> 8, mf=v2 & 0xFF, dx=16 * s2,
                                             facing=fm2, md=mm2)))
      note = {'base': 'model domain: exact',
              'rspeed40': 'model has no RunningSpeed input -> index 2 unreachable for it',
              'ges7': 'GES 7 pads are replaced by AutoControlPlayer -> not comparable',
              'area0': 'water caps are wrong in the model; unreachable in room 8-4'}[name]
      print(f'{name:9s} {mode} {stats}   {note}')
      for f in first[:4]:
        print('   ', f)


if __name__ == '__main__':
    main()
