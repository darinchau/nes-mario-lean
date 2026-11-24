'''Shifted-arrival experiment for the frame-rule hand-off model.

For every control-resume hand-off in the HappyLee TAS we replay the run in cynes from a savestate
taken during the area load that precedes the destination level, insert k (0..K) idle frames at that
point, and measure the new (level-end trigger, control-resume) pair.  Because the insertion happens
before the level's play starts, the level's own input stream is replayed identically, only shifted --
so the arrival phase mod 21 changes while everything else is unchanged.  The timer model must then
predict the new hand-off duration from the new arrival frame alone.

Output: .cache/bounds_shift.json
Usage: PYTHONUTF8=1 python tools/bounds_shift.py [K]
'''
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(__file__))
import cynes
from replay import boot

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
RAM_CACHE = os.path.join(ROOT, '.cache', 'cynes_ram_17868.npy')
PADS = os.path.join(ROOT, '.cache', 'pads.bin')
OUT = os.path.join(ROOT, '.cache', 'bounds_shift.json')
ROM = os.path.join(ROOT, 'super-mario.nes')

A_GES, A_OPERMODE, A_OPERMODE_TASK = 0x0e, 0x0770, 0x0772
A_INTERVAL, A_SFTASK = 0x077f, 0x0746


def load_tas():
    R = np.load(RAM_CACHE)
    pads = np.fromfile(PADS, dtype=np.uint8)
    assert len(pads) == R.shape[0], (len(pads), R.shape)
    ges = R[:, A_GES].astype(np.int64)
    oper = R[:, A_OPERMODE].astype(np.int64)
    optask = R[:, A_OPERMODE_TASK].astype(np.int64)
    ctrl = (ges == 8) & (oper == 1) & (optask == 3)
    return R, pads, ges, ctrl


def handoffs(ctrl):
    '''(last control frame of a run, first control frame of the next run) pairs, for long runs.'''
    starts, ends = [], []
    i = 0
    n = len(ctrl)
    while i < n:
        if ctrl[i]:
            j = i
            while j + 1 < n and ctrl[j + 1]:
                j += 1
            if j - i >= 30:
                starts.append(i)
                ends.append(j)
            i = j + 1
        else:
            i += 1
    return [(ends[k], starts[k + 1]) for k in range(len(ends) - 1)], starts, ends


def main():
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    R, pads, ges, ctrl = load_tas()
    hands, starts, ends = handoffs(ctrl)
    results = []
    for hi, (t_end, t_res) in enumerate(hands):
        ins = max(starts[hi + 1] - 60, 0)
        # replay to `ins` once, savestate, then run each shift from it
        nes = boot()
        for j in range(ins):
            nes.controller = int(pads[j])
            nes.step()
        st0 = nes.save()
        for k in range(K + 1):
            nes.load(st0)
            for _ in range(k):
                nes.controller = 0
                nes.step()
            # resume the identical input stream from `ins`
            grab = res = None
            for j in range(ins, len(pads)):
                nes.controller = int(pads[j])
                nes.step()
                fr = j + k
                g = nes[A_GES]
                if grab is None and fr > t_end + k and g != 8:
                    grab = fr
                if grab is not None and g == 8 and nes[A_OPERMODE] == 1 and nes[A_OPERMODE_TASK] == 3:
                    res = fr
                    break
                if fr > t_res + 400:
                    break
            results.append(dict(handoff=hi, t_end=t_end, t_res=t_res, ins=ins, k=k,
                                grab=grab, resume=res,
                                itc=nes[A_INTERVAL], sftask=nes[A_SFTASK]))
            print(f"handoff {hi:>2} ({t_end}->{t_res}) ins={ins} k={k:>2} "
                  f"grab={grab} resume={res} dur={None if (grab is None or res is None) else res - grab}",
                  flush=True)
        del nes
    with open(OUT, 'w') as f:
        json.dump(dict(K=K, results=results), f, indent=1)
    print('wrote', OUT)


if __name__ == '__main__':
    main()
