"""End-state sufficiency/necessity probes (note 46).

Poke OperMode (and friends) into TAS states, or redirect the CPU PC into
HandleAxeMetatile, and watch what the game does for N frames.
Savestate layout (cynes CPU::stream_state): [0]=frozen [1]=A [2]=X [3]=Y [4]=M [5]=S [6..7]=PC.
"""
import sys, os, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from replay import boot

PADS = np.fromfile(os.path.join(os.path.dirname(__file__), '..', '..', '.cache', 'pads.bin'), dtype=np.uint8)
OBS = dict(OM=0x770, Task=0x772, W=0x75f, L=0x75c, A=0x760, GES=0x0e, PMsg=0x719, SMsg=0x749,
           WET=0x7a1, WSel=0x7fc, Lives=0x75a, VWC=0x35)


def state_at(k):
    n = boot()
    for i in range(k):
        n.controller = int(PADS[i]); n.step()
    return n


def obs(n):
    return tuple(int(n[a]) for a in OBS.values())


def run(n, frames, pad=lambda i: 0, label=''):
    prev = None; log = []
    for i in range(frames):
        n.controller = pad(i)
        try:
            n.step()
        except Exception as e:
            log.append((i, 'EXC', str(e))); break
        if n.has_crashed:
            log.append((i, 'CRASHED')); break
        o = obs(n)
        if o[:6] != (prev or (None,) * 6)[:6] or o[10] != (prev or (0,) * 11)[10]:
            log.append((i, dict(zip(OBS, o))))
        prev = o
    print('==', label)
    for l in log[:40]:
        print('  ', l)
    if len(log) > 40: print('   ...', len(log), 'events; last', log[-1])
    return log


if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    B = 0x40  # cynes/fm2 pad byte: R L D U T S B A from bit7..0? check tools/fm2.py
    A_BTN, B_BTN = 128, 64
    K = 400  # 1-1, mid gameplay (control started at 195)
    base = state_at(K)
    snap = base.save()

    def fresh():
        n = state_at(0); n.load(snap.copy()); return n

    print('baseline at', K, dict(zip(OBS, obs(base))))
    # S1: what HandleAxeMetatile does: OperMode_Task=0, OperMode=2 (+Player_X_Speed=$18)
    n = fresh(); n[0x772] = 0; n[0x770] = 2; n[0x57] = 0x18
    run(n, 1500, label='S1 1-1: Task=0, OperMode=2 (axe semantics), no input')
    # S1b: only OperMode=2 (Task stays 3)
    n = fresh(); n[0x770] = 2
    run(n, 1500, label='S1b 1-1: OperMode=2 only (Task=3)')
    # S1c: as S1 but WorldNumber=7 (world 8), then hold B
    n = fresh(); n[0x772] = 0; n[0x770] = 2; n[0x75f] = 7
    run(n, 1500, label='S1c 1-1: Task=0, OperMode=2, World=8, no input')
    n = fresh(); n[0x772] = 0; n[0x770] = 2; n[0x75f] = 7
    run(n, 1500, pad=lambda i: B_BTN if i > 600 else 0, label='S1d 1-1: as S1c, hold B from +600')
