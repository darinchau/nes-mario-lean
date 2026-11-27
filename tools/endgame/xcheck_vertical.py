"""Cross-check the vertical model against the Lean transcription and against the running ROM.

Two layers, like `xcheck_horizontal.py` + `hcheck.py`:

1. `xcheck`: walk `NesMario/Endgame/Vertical.lean`'s `moverDomain` in the same order through
   `vertical.vstep` and print the same checksum (`Vertical.crossCheck`, currently 1103196537).
2. `rom`: patch a savestate of a falling frame, sweep the vertical registers, step one frame and
   compare the ROM's `(y, yhi, speed, mf, dummy)` with `vertical.vstep` at every patched state.

The patched y values are chosen in open air (the axe room's floor is far below), so the frame
runs `FallingSub` -> `MovePlayerVertically` untouched by the land rule.
"""

import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, 'tools'))
sys.path.insert(0, HERE)

import accel_abs as A          # noqa: E402
import vertical as V           # noqa: E402
from common import Emu, pads   # noqa: E402
from search import nes as N    # noqa: E402

MOD = 2147483647


# --- 1. the checksum over the Lean domain ------------------------------------------------------

def mover_domain():
    """`Vertical.moverDomain`: y outer, then yhi, spd, mf, dum, force."""
    for y in range(5):
        for yhi in (96, 128, 144, 176, 240):
            for spd in (252, 253, 254, 255, 0, 1, 2, 3, 4):
                for mf in (0, 64, 128, 192, 240, 255):
                    for dum in (0, 128):
                        for force in (0x1E, 0x20, 0x28, 0x70, 0x90):
                            yield yhi, y, spd, mf, dum, force


def xcheck():
    acc, n = 1, 0
    for yhi, y, spd, mf, dum, force in mover_domain():
        y2, yhi2, sp2, mf2, dum2 = V.vstep(y, yhi, spd, mf, dum, force)
        v = y2 + 256 * yhi2 + 65536 * sp2 + 16777216 * mf2
        acc = (acc * 31 + (v % 1000003) + 7) % MOD
        n += 1
    print(f'xcheck: {n} states, checksum {acc}  (lean 1103196537)',
          'MATCH' if acc == 1103196537 else 'MISMATCH')
    return acc == 1103196537


# --- 2. the ROM sweep --------------------------------------------------------------------------

def fall_frame():
    """The first frame of the room's first fall, from the TAS trace itself."""
    rows = A.load_csv()
    for r in rows:
        if r['state'] == 2 and 120 <= r['ypos'] <= 150 and r['ges'] == 8:
            return r['frame']
    raise SystemExit('no falling frame found')


def savestate(frame):
    path = os.path.join(ROOT, '.cache', 'endgame', 'vst_%d.bin' % frame)
    if os.path.exists(path):
        return path
    ps = pads()
    emu = Emu()
    st = None
    for f in range(frame + 1):
        if f == frame:
            st = emu.save()
        emu.step(ps[f])
    open(path, 'wb').write(st)
    return path


def rom_sweep(frame=None):
    frame = frame or fall_frame()
    state = open(savestate(frame), 'rb').read()
    ps = pads()
    emu = Emu()
    n = bad = 0
    first = []
    YS = (80, 96, 112, 128, 144, 160)
    for y in YS:
        for spd in (251, 252, 253, 254, 255, 0, 1, 2, 3, 4):
            for mf in (0, 64, 128, 192, 240, 255):
                for dum in (0, 128):
                    st = bytearray(state)
                    base = N.RAM_OFF

                    def wr(a, v):
                        st[base + a] = v & 0xFF
                    wr(0x00CE, y)
                    wr(0x00B5, 1)
                    wr(0x009F, spd)
                    wr(0x0433, mf)
                    wr(0x0416, dum)
                    wr(0x001D, 2)          # falling
                    wr(0x070A, 0x28)       # VerticalForceDown: the falling force
                    wr(0x0714, 0)          # not crouching
                    # the frame to run: no buttons, so no friction and no jump
                    emu.load(np.asarray(st, dtype=np.uint8))
                    before = (int(emu.r(0x00CE)), int(emu.r(0x00B5)), int(emu.r(0x009F)),
                              int(emu.r(0x0433)), int(emu.r(0x0416)))
                    emu.step(0x00)
                    after = (int(emu.r(0x00CE)), int(emu.r(0x00B5)), int(emu.r(0x009F)),
                             int(emu.r(0x0433)), int(emu.r(0x0416)))
                    pred = V.vstep(y, 1, spd, mf, dum, 0x28)
                    pred = (pred[0], pred[1], pred[2], pred[3], pred[4])
                    n += 1
                    if pred != after:
                        bad += 1
                        if len(first) < 12:
                            first.append((y, spd, mf, dum, before, after, pred))
    print(f'rom: {n - bad}/{n} patched states exact (frame {frame})')
    for f in first:
        print('   y=%d spd=%d mf=%d dum=%d before=%s rom=%s model=%s' % f)
    return bad == 0


if __name__ == '__main__':
    ok1 = xcheck()
    ok2 = rom_sweep()
    print('XCHECK', 'PASS' if ok1 else 'FAIL')
    print('ROM   ', 'PASS' if ok2 else 'FAIL')
