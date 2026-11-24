"""Sufficiency batch + PC-redirect probes (note 46). cynes savestate: [1]=A [2]=X [3]=Y [5]=S [6,7]=PC lo,hi."""
import sys, os, random, numpy as np
sys.path.insert(0, os.path.dirname(__file__))
from probe import state_at, PADS, obs, OBS, boot

B_BTN = 64


def outcome(n, frames=1800, holdB_from=900):
    """Classify: 'END' = world select unlocked (WSel=1, the game-end sequence after 8-4),
    'NEXTWORLD' = OperMode back to 1 with world+1, 'TITLE', 'CRASH', 'STUCK(om,task)'."""
    w0 = int(n[0x75f]); seen = set()
    for i in range(frames):
        n.controller = B_BTN if i >= holdB_from else 0
        n.step()
        if n.has_crashed:
            return 'CRASH@%d' % i
        om, task, w = int(n[0x770]), int(n[0x772]), int(n[0x75f])
        seen.add((om, task))
        if int(n[0x7fc]) == 1:
            return 'END@%d' % i
        if om == 1 and w != w0 and (2, 4) in seen:
            return 'NEXTWORLD(W%d)@%d' % (w + 1, i)
    return 'STUCK om=%d task=%d' % (int(n[0x770]), int(n[0x772]))


def snaps(ks):
    n = boot(); out = {}; ks = sorted(ks); j = 0
    for i in range(max(ks) + 1):
        if i == ks[j]:
            out[i] = n.save().copy(); j += 1
            if j == len(ks): break
        n.controller = int(PADS[i]); n.step()
    return out


def from_snap(s):
    n = boot(); n.load(s.copy()); return n


def main():
    random.seed(46)
    ks = sorted(random.sample(range(200, 17860), 24)) + [17000, 17865]
    ks = sorted(set(ks))
    S = snaps(ks)
    print('== A. poke OperMode=2, OperMode_Task=0 (HandleAxeMetatile semantics), keep world')
    for k in ks:
        n = from_snap(S[k]); w = int(n[0x75f]); ges = int(n[0x0e]); om = int(n[0x770])
        n[0x772] = 0; n[0x770] = 2
        print('  k=%5d W%d om=%d ges=%2d -> %s' % (k, w + 1, om, ges, outcome(n)))
    print('== B. same + WorldNumber=7 (world 8)')
    for k in ks:
        n = from_snap(S[k]); n[0x772] = 0; n[0x770] = 2; n[0x75f] = 7
        print('  k=%5d -> %s' % (k, outcome(n)))
    print('== C. OperMode=2, World 8, OperMode_Task = t (all 256 values) at k=1000')
    res = {}
    for t in range(256):
        n = from_snap(S[ks[3]]); n[0x772] = t; n[0x770] = 2; n[0x75f] = 7
        r = outcome(n, frames=1500, holdB_from=800).split('@')[0]; r = 'STUCK' if r.startswith('STUCK') else r
        res.setdefault(r, []).append(t)
    for r, ts in res.items():
        print('  %-22s %d values: %s' % (r, len(ts), ts if len(ts) < 20 else (ts[:10], '...')))


if __name__ == '__main__':
    main()
