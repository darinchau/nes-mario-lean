"""Which coordinate limits the axe touch? From the TAS state before movie frame F, poke player x or y,
step once with the TAS pad, and report OperMode (RAM row F of the TAS = state after that step)."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from probe2 import snaps, from_snap
from probe import PADS
A, Y = 0x86, 0xce
def run(S, F, dx=0, sub=None, y=None, ys=None):
    n = from_snap(S[F]); n[A] = (int(n[A]) + dx) & 255
    if sub is not None: n[0x400] = sub
    if y is not None: n[Y] = y
    if ys is not None: n[0x9f] = ys
    n.controller = int(PADS[F]); n.step()
    return int(n[0x770]), int(n[A]), int(n[0x400]), int(n[Y])
fs = [17862, 17863, 17864, 17865, 17866]
S = snaps(fs)
for F in fs:
    print('F=%d unpoked -> om,x,sub,y = %s' % (F, run(S, F)))
print('X sweep (dx added to x before the step):')
for F in fs:
    r = [(dx, run(S, F, dx)) for dx in range(0, 16)]
    hit = [(dx, hex(v[1]), hex(v[2]), hex(v[3])) for dx, v in r if v[0] == 2]
    miss = [(dx, hex(v[1]), hex(v[2])) for dx, v in r if v[0] != 2]
    print(' F=%d first hit %s | last miss %s' % (F, hit[:1], miss[-1:]))
print('Y sweep at F=17865 and 17866, x unpoked: y values (before step, speed kept) that touch')
for F in (17864, 17865, 17866):
    print(' F=%d' % F, [hex(y) for y in range(0x20, 0xc0) if run(S, F, y=y)[0] == 2])
