"""G2: lag-frame agreement between the Lean model and cynes.

A lag frame is a frame in which `FrameCounter` ($09) does not advance, i.e. the frame in which the
SMB NMI handler (`$8082`) never ran its increment at `$8119`.  This script computes the lag list
twice, from two independent implementations:

* Lean: the `frames` instrumentation CSV (`.cache/frames.csv`, produced by `frametool frames`)
  -> `ram09` column, plus the direct "NMI taken" column (`nmiTaken`, from the step trace).
* cynes: `tools/replay.py:boot` replayed frame by frame (`.cache/cynes_ram_N.npy`).

Usage: python tools/frame_lag.py [frames.csv]
"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import frame_util as F


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(F.CACHE, 'frames.csv')
    c = F.read_csv(path)
    n = len(c['k'])
    lean_fc = c['ram09']
    lean_lag = np.concatenate([[False], lean_fc[1:] == lean_fc[:-1]])
    have_trace = 'nEntry' in c

    ram = F.cynes_ram(n)
    cyn_lag = F.lag_flags_from_ram(ram)

    print(f'frames                : {n}')
    print(f'Lean  lag frames ($09): {int(lean_lag.sum())}')
    if have_trace:
        print(f'Lean  nEntry == 0     : {int((c["nEntry"] == 0).sum())}')
    print(f'cynes lag frames ($09): {int(cyn_lag.sum())}')
    agree = bool((lean_lag == cyn_lag).all())
    print(f'AGREEMENT Lean vs cynes: {"PASS" if agree else "FAIL"}')
    if not agree:
        bad = np.nonzero(lean_lag != cyn_lag)[0]
        print(f'  {len(bad)} disagreeing frames:', [int(k) for k in bad[:40]])
        for k in bad[:10]:
            print(f'    frame {k}: lean $09={lean_fc[k]} (prev {lean_fc[k - 1]}) '
                  f'cynes $09={ram[k][9]} (prev {ram[k - 1][9]})')
    if have_trace:
        # Mechanistic predicate: the frame's handler *body* did not run (nInNmi == 0).  This is the
        # direct form of "the game logic did not step"; it differs from the $09 criterion only in
        # the boot window, where the init code writes $09 itself (see notes/33).
        nolag = c['nInNmi'] == 0
        diff = [int(k) for k in np.nonzero(nolag != cyn_lag)[0]]
        print(f'AGREEMENT Lean (nInNmi == 0) vs cynes lag: '
              f'{"identical" if not diff else f"differs at {diff}"}')
    else:
        print('(no `nEntry`/`nmiTaken` column in this CSV -- the mechanistic cross-check needs the'
              ' trace columns; run `frametool frames ROM PADS .cache/frames2.csv` and then'
              ' `python tools/frame_lag.py .cache/frames2.csv`)')
    lag = [int(k) for k in np.nonzero(cyn_lag)[0]]
    print(f'lag frame list (cynes, $09): {lag}')
    lagl = [int(k) for k in np.nonzero(lean_lag)[0]]
    print(f'lag frame list (Lean, $09): {lagl}')

    # $09 delta histogram: 0 = lag, 2 = NMI handler ran twice in one frame (late NMI), 1 = normal.
    d = (lean_fc[1:].astype(int) - lean_fc[:-1].astype(int))
    vals, cnts = np.unique(d, return_counts=True)
    print(f'\n$09 delta histogram (frame k vs k-1): '
          f'{dict(zip([int(v) for v in vals], [int(c) for c in cnts]))}')
    print(f'  delta != 1 frames: {[int(k) + 1 for k in np.nonzero(d != 1)[0]]}')

    # Mechanistic cross-check, if the instrumentation columns are present.
    if 'nEntry' in c:
        ent = c['nEntry']
        nin = c['nInNmi']
        print(f'\nnEntry histogram (NMI dispatches attributed to the frame): '
              f'0 x {int((ent == 0).sum())}, 1 x {int((ent == 1).sum())}, '
              f'2 x {int((ent == 2).sum())}')
        print(f'frames with nInNmi == 0 (handler body not run): {[int(k) for k in np.nonzero(nin == 0)[0]]}')
        print(f'nInNmi on the $09-lag frames: '
              f'{[(int(k), int(nin[k]), int(ent[k])) for k in lagl]} (frame, nInNmi, nEntry)')


if __name__ == '__main__':
    main()
