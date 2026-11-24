"""Is the pad-echo mask (`common.ECHO`) sound? -- an experiment, not a proof.

Claim: at a frame boundary, the bytes {SavedJoypad1Bits $06FC, SavedJoypad2Bits
$06FD, JoypadBitMask $074A} are dead: they are overwritten by `ReadJoypads`
($8E5C, called from the NMI at $80E7) before any gameplay code reads them, so two
states that differ only in those bytes have identical futures.

Method: take frame-boundary states `state_at(f)` from the TAS, overwrite the echo
bytes with many different patterns (including values that are *not* reachable
from any pad, and pause-bit combinations), then play the rest of the TAS and
compare the resulting RAM byte-for-byte over a long horizon.

If the claim held everywhere, every patched run would end in exactly the TAS's
own state.  Any divergence that persists after one frame is reported.
"""
import os
import random
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from endgame import common as C
from search.nes import Emu, RAM_OFF, RAM_LEN

FRAMES = [17866, 17865, 17860, 17850, 17830, 17800, 17700, 17600, 17588,
          17000, 16000, 15000, 10000, 5000, 195, 300]
PATTERNS = [0x00, 0xFF, 0x01, 0x02, 0x03, 0x10, 0x20, 0x30, 0x80, 0xC0, 0x88,
            0x55, 0xAA, 0x5A, 0xA5, 0x47, 0xB3]
HORIZON = 40


def main():
    pads = C.pads()
    emu = Emu()
    rnd = random.Random(1234)
    bad = 0
    checks = 0
    print('frame  pattern  frames-to-diverge  note')
    for f in sorted(FRAMES):
        # rebuild the state at frame f (sequential to keep it cheap)
        emu = Emu()
        for i in range(f):
            emu.step(pads[i])
        base = emu.save()
        # reference: play the TAS tail
        emu.load(base)
        for i in range(f, min(f + HORIZON, len(pads))):
            emu.step(pads[i])
        ref = emu.save()
        for pat in PATTERNS:
            for variant in ('same', 'spread'):
                st = base.copy()
                for k, o in enumerate(C._ECHO_OFF):
                    st[o] = pat if variant == 'same' else (pat + 0x40 * k) & 0xFF
                emu.load(st)
                for i in range(f, min(f + HORIZON, len(pads))):
                    emu.step(pads[i])
                got = emu.save()
                same = bytes(got[RAM_OFF:RAM_OFF + RAM_LEN]) == \
                    bytes(ref[RAM_OFF:RAM_OFF + RAM_LEN])
                checks += 1
                if not same:
                    d = [i for i in range(RAM_LEN)
                         if got[RAM_OFF + i] != ref[RAM_OFF + i]]
                    print('%6d  0x%02x/%s  DIFFERS  %d bytes: %s'
                          % (f, pat, variant, len(d),
                             ' '.join('$%04X' % a for a in d[:12])))
                    bad += 1
        print('%6d  (16 patterns x2) -> %s' % (f, 'ok' if bad == 0 else 'see above'))
    print('\n%d patched runs checked, %d diverged' % (checks, bad))
    print('verdict:', 'echo bytes are dead over the 40-frame horizon' if bad == 0
          else 'MASK UNSOUND -- do not use masked keys')


if __name__ == '__main__':
    main()
