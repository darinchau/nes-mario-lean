"""Step-1 analysis of the frame-boundary instrumentation (`.cache/frames.csv`).

Prints, for every instrumented field, how many distinct values it takes across the 17,868 frame
boundaries of the HappyLee TAS, plus the lag-frame statistics and the NMI-handler occupancy of a
frame.  This is the evidence that decides which fields `GameState` must carry.

Usage: python tools/frame_analyze.py [.cache/frames.csv]
"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import frame_util as F

groups = {
    'cpu': ['pc', 'a', 'x', 'y', 's', 'p'],
    'nmi': ['nmiLine', 'nmiEdge', 'nmiDelay', 'nmiShould'],
    'ppu-timing': ['dy', 'dx', 'vblank', 'zeroHit', 'overflow', 'preventVbl', 'oddLatch',
                   'rend', 'rendDelayed'],
    'ppu-ctrl': ['nmiEnable', 'incMode', 'fgTable', 'bgTable', 'fgLarge'],
    'ppu-mask': ['bgOn', 'fgOn', 'gray', 'bgLeft', 'fgLeft', 'emph'],
    'ppu-addr': ['w', 't', 'v', 'dv', 'fineX', 'wrDelay', 'rdDelay', 'buf'],
    'ppu-openbus': ['decay', 'dc0', 'dc1', 'dc2'],
    'bus': ['openBus', 'sh1', 'sh2', 'apuLatch', 'dmaPending', 'dmaPage', 'oamPtr'],
    'ppu-pipeline': ['bd0', 'bs0', 'fgDp', 'fgCount', 'evalStep'],
    'ram': ['ram09'],
}

LAG_MECH_FIELDS = ['nInsn', 'nInNmi', 'nEndless', 'nmiTaken']


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(F.CACHE, 'frames.csv')
    c = F.read_csv(path)
    n = len(c['k'])
    print(f'# instrumentation: {n} frame boundaries from {os.path.basename(path)}')
    print(f'# last frame index {int(c["k"][-1])}, total CPU cycles {int(c["cyc"][-1])}, '
          f'{int(c["cyc"][-1]) / n:.1f} cycles/frame')

    print('\n## distinct values per field at frame boundaries\n')
    print('| group | field | distinct | values (first 6, count) |')
    print('|---|---|---|---|')
    for g, fields in groups.items():
        for f in fields:
            col = c[f]
            vals, cnts = np.unique(col, return_counts=True)
            show = ', '.join(f'{int(v)}({int(k)})' for v, k in list(zip(vals, cnts))[:6])
            print(f'| {g} | `{f}` | {len(vals)} | {show} |')

    print('\n## lag frames\n')
    lag = c['ram09']
    lagflag = np.concatenate([[False], lag[1:] == lag[:-1]])
    nmi = c['nmiTaken']
    print(f'frames with $09 unchanged : {int(lagflag.sum())}')
    print(f'frames with nmiTaken == 0 : {int((nmi == 0).sum())}')
    print(f'agreement of the two      : {bool((lagflag == (nmi == 0)).all())}')
    print('lag frame indices         :', list(np.nonzero(lagflag)[0]))
    print('nmiTaken==0 indices       :', list(np.nonzero(nmi == 0)[0]))

    print('\n## boundary PC / CPU state\n')
    pcvals, pccnts = np.unique(c['pc'], return_counts=True)
    for v, k in zip(pcvals, pccnts):
        print(f'  pc=${int(v):04x}  {int(k)} frames ({100 * k / n:.1f}%)')
    for f in ['a', 'x', 'y', 's', 'p']:
        vals, cnts = np.unique(c[f], return_counts=True)
        print(f'  {f}: {len(vals)} distinct -> ' +
              ', '.join(f'{int(v)}({int(k)})' for v, k in list(zip(vals, cnts))[:8]))
    print('  pc on lag frames:', sorted(set(int(c["pc"][i]) for i in np.nonzero(nmi == 0)[0]))[:20])

    print('\n## per-frame instruction statistics\n')
    for f in LAG_MECH_FIELDS:
        col = c[f]
        print(f'  {f}: min {int(col.min())} max {int(col.max())} mean {col.mean():.1f}')
    for name, m in (('non-lag', nmi == 1), ('lag', nmi == 0)):
        if m.sum():
            print(f'  {name}: nInsn mean {c["nInsn"][m].mean():.0f}, '
                  f'in-NMI share {c["nInNmi"][m].sum() / c["nInsn"][m].sum():.2f}, '
                  f'EndlessLoop share {c["nEndless"][m].sum() / c["nInsn"][m].sum():.2f}, '
                  f'cycles/frame {c["cyc"][m].mean():.0f}')

    print('\n## game-state landmarks (ram columns)\n')
    st = list(zip(c['ram770'], c['ram772'], c['ram760'], c['ram0e']))
    prev = None
    for i, s in enumerate(st):
        if s != prev:
            if prev is not None:
                print(f'  frame {int(c["k"][i]):6d}: OperMode={s[0]} Task={s[1]} GES={s[2]} PlayerState={s[3]}'
                      f'  (W{int(c["ram75f"][i]) + 1}-{int(c["ram75c"][i]) + 1})')
                prev = s
            else:
                prev = s


if __name__ == '__main__':
    main()
