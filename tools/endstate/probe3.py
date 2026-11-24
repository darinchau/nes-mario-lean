"""PC-redirect probe: at a frame boundary, set the CPU PC to an address inside HandleAxeMetatile.
cynes savestate bytes: [1]=A [2]=X [3]=Y [5]=S [6]=PCL [7]=PCH."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from probe2 import snaps, from_snap, outcome

ks = [400, 1195, 5179, 9877, 15624, 17099, 17865]
S = snaps(ks)
for target in (0xDE0E, 0xDE13, 0xDE15):
    for k in ks:
        s = S[k].copy()
        pc0 = s[6] | s[7] << 8
        s[6], s[7] = target & 0xFF, target >> 8
        if target == 0xDE15:
            s[1] = 2          # A = 2 so `sta OperMode` stores the axe value
        n = from_snap(s)
        w = int(n[0x75f])
        print('PC=%04X k=%5d (was %04X, S=%02X) W%d -> %s' % (target, k, pc0, s[5], w + 1, outcome(n)))
    # variant: world 8 forced
    for k in ks[:3]:
        s = S[k].copy(); s[6], s[7] = target & 0xFF, target >> 8; s[1] = 2
        n = from_snap(s); n[0x75f] = 7
        print('PC=%04X k=%5d W8-forced -> %s' % (target, k, outcome(n)))
