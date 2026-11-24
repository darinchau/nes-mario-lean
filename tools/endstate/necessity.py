"""Empirical necessity check: OperMode becomes 2 only via the axe.
(a) TAS: every frame where $0770 changes to 2.  (b) random-input fuzz from TAS snapshots:
any OperMode=2 entry is reported with the player position and the axe check context."""
import sys, os, random, numpy as np
sys.path.insert(0, os.path.dirname(__file__))
from probe2 import snaps, from_snap

a = np.load(os.path.join(os.path.dirname(__file__), '..', '..', '.cache', 'cynes_ram_17868.npy'))
om = a[:, 0x770]
print('TAS: frames entering OperMode=2:', [int(i) for i in np.nonzero((om[1:] == 2) & (om[:-1] != 2))[0] + 1])
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
ks = sorted(random.sample(range(200, 17800), 40))
S = snaps(ks); entries = []; total = 0
for k in ks:
    for rep in range(3):
        n = from_snap(S[k]); prev = int(n[0x770])
        for i in range(1500):
            n.controller = random.randrange(256); n.step(); total += 1
            if n.has_crashed: break
            o = int(n[0x770])
            if o == 2 and prev != 2:
                entries.append((k, rep, i, int(n[0x75f]) + 1, int(n[0x75c]) + 1, int(n[0x6d]) * 256 + int(n[0x86])))
            prev = o
print('fuzz frames', total, 'OperMode=2 entries', len(entries))
for e in entries: print('  k=%d rep=%d +%d W%d-%d x=%d' % e)
