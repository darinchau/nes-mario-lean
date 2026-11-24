'''Per-level data for the lower-bound ladder (`notes/38-lower-bounds.md`).

Reads the verified cynes RAM trace of the HappyLee TAS (`.cache/cynes_ram_17868.npy`, byte
identical to the Lean model's trace on all 17868 frames) and splits the run into one segment per
(world, level, area) triple -- that is, one segment per *area* the run visits.  For every segment
it records what the Lean ladder tool needs:

  start, end      first / last frame of the segment
  ctrl            number of frames on which the player is under player control
                  (`NesMario.Smb.controlStart`: GameEngineSubroutine $0e = 8, OperMode $0770 = 1,
                  OperMode_Task $0772 = 3).  The physics bound only applies to these frames.
  x0, x1          player 24-bit horizontal position (page:x:subpixel = $006d:$0086:$0400) at the
                  first control frame of the segment and at its maximum over the segment
  dist24          x1 - x0  (net forward displacement the run has to make in this area)
  excess          sum over the segment's control frames of max(0, d(pos24) - 640): the number of
                  pos24 units by which the run exceeded the per-frame physics bound.  A rigorous
                  bound is ceil((dist24 - excess) / 640) control frames.
  over640         number of control frames with d(pos24) > 640 (i.e. excess > 0 frames)
  backjump        number of control frames with d(pos24) < 0 (wall ejection / area reset)
  maxAbsSpeed     max |Player_X_Speed| ($0057, sign-magnitude)
  tas_frames      length of the whole segment (control + hand-off frames)

Output: .cache/bounds_ladder.json
'''
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
RAM_CACHE = os.path.join(ROOT, '.cache', 'cynes_ram_17868.npy')
OUT = os.path.join(ROOT, '.cache', 'bounds_ladder.json')
OUT_TXT = os.path.join(ROOT, '.cache', 'bounds_ladder.txt')

A_GES, A_OPERMODE, A_OPERMODE_TASK = 0x0e, 0x0770, 0x0772
A_PAGE, A_X, A_MF = 0x006d, 0x0086, 0x0400
A_SPEED = 0x0057
A_WORLD, A_LEVEL, A_AREA = 0x075f, 0x075c, 0x0760

MAX_ADVANCE = 640  # 40 * 16 = 640 pos24 units per frame at |Player_X_Speed| = 40


def main():
    R = np.load(RAM_CACHE).astype(np.int64)
    n = R.shape[0]
    ctrl = (R[:, A_GES] == 8) & (R[:, A_OPERMODE] == 1) & (R[:, A_OPERMODE_TASK] == 3)
    pos24 = R[:, A_PAGE] * 65536 + R[:, A_X] * 256 + R[:, A_MF]
    speed = np.where(R[:, A_SPEED] >= 128, R[:, A_SPEED] - 256, R[:, A_SPEED])
    key = R[:, A_WORLD] * 10000 + R[:, A_LEVEL] * 100 + R[:, A_AREA]

    segs, i = [], 0
    while i < n:
        j = i
        while j + 1 < n and key[j + 1] == key[i]:
            j += 1
        idx = [f for f in range(i, j + 1) if ctrl[f]]
        if idx:
            d = [int(pos24[f + 1] - pos24[f]) for f in range(i, j)]
            exc = sum(max(0, v - MAX_ADVANCE) for k, v in zip(range(i, j), d) if ctrl[k])
            segs.append(dict(
                idx=len(segs), start=int(i), end=int(j),
                world=int(R[i, A_WORLD]), level=int(R[i, A_LEVEL]), area=int(R[i, A_AREA]),
                ctrl=len(idx), ctrl_start=int(idx[0]),
                x0=int(pos24[idx[0]]), x1=int(max(pos24[f] for f in idx)),
                maxAbsSpeed=int(max(abs(int(speed[f])) for f in idx)),
                over640=sum(1 for k, v in zip(range(i, j), d) if ctrl[k] and v > MAX_ADVANCE),
                backjump=sum(1 for k, v in zip(range(i, j), d) if ctrl[k] and v < 0),
                tas_frames=int(j - i + 1),
            ))
        else:
            segs.append(dict(idx=len(segs), start=int(i), end=int(j),
                             world=int(R[i, A_WORLD]), level=int(R[i, A_LEVEL]),
                             area=int(R[i, A_AREA]), ctrl=0, ctrl_start=None,
                             x0=int(pos24[i]), x1=int(pos24[i]), maxAbsSpeed=0,
                             over640=0, backjump=0, tas_frames=int(j - i + 1)))
        i = j + 1
    for s in segs:
        s['dist24'] = s['x1'] - s['x0']
        s['excess'] = 0
    # recompute excess per segment (needs the per-frame walk)
    for s in segs:
        exc = 0
        for f in range(s['start'], s['end']):
            if ctrl[f]:
                v = int(pos24[f + 1] - pos24[f])
                if v > MAX_ADVANCE:
                    exc += v - MAX_ADVANCE
        s['excess'] = exc

    # ---- stretch accounting -------------------------------------------------------------
    # A *stretch* is a maximal run of consecutive control frames inside one (w,l,area) segment
    # during which pos24 never jumps backwards (no area reset / wall ejection) and never exceeds
    # 640 per frame except for a recorded `excess`.  Inside a stretch the per-frame physics bound
    # applies to every step, so the stretch needs at least ceil((x1-x0-excess)/640) frames.
    for s in segs:
        idx = [f for f in range(s['start'], s['end'] + 1) if ctrl[f]]
        stretches, cur = [], None
        for f in idx:
            if cur is None or f != cur[-1] + 1:
                cur = [f]
                stretches.append(cur)
                continue
            d = int(pos24[f] - pos24[f - 1])
            # A frame that displaces the position by more than the physics maximum in *either*
            # direction is not a step of the modelled update: it is a direct position write (area
            # load, pipe, flagpole snap, end-of-level script, wall ejection).  Such a frame starts a
            # new stretch, so its displacement is never credited to the physics bound.
            if d < -MAX_ADVANCE or d > MAX_ADVANCE:
                cur = [f]
                stretches.append(cur)
            else:
                cur.append(f)
        rows = []
        for st in stretches:
            x0 = int(pos24[st[0]])
            x1 = int(pos24[st].max()) if hasattr(pos24[st], 'max') else max(int(pos24[f]) for f in st)
            net = x1 - x0
            assert net >= 0, (x0, x1)
            bound = 0 if net <= 0 else -(-net // MAX_ADVANCE)
            rows.append(dict(frames=len(st), x0=x0, x1=x1, excess=0, bound=bound))
        s['stretches'] = rows
        s['proven'] = sum(r['bound'] for r in rows)
    print(f'{"#":>2} {"level":>7} {"frames":>8} {"ctrl":>6} {"dist24":>8} {"px":>8} '
          f'{"bound":>6} {"gap":>5} {"str":>4} {"vmax":>4} {"o640":>4} {"back":>4}')
    tot_tas = tot_ctrl = tot_bound = 0
    for s in segs:
        if s['ctrl'] == 0:
            print(f"{s['idx']:2d} {s['world']+1}-{s['level']+1}-{s['area']:>2} {s['tas_frames']:8d} "
                  f"{0:6d} {0:8d} {0:8d} {0:6d} {s['tas_frames']:5d} (no player control)")
            tot_tas += s['tas_frames']
            continue
        tot_tas += s['tas_frames']
        tot_ctrl += s['ctrl']
        tot_bound += s['proven']
        print(f"{s['idx']:2d} {s['world']+1}-{s['level']+1}-{s['area']:>2} {s['tas_frames']:8d} "
              f"{s['ctrl']:6d} {s['dist24']:8d} {s['dist24']/256:8.1f} {s['proven']:6d} "
              f"{s['ctrl']-s['proven']:5d} {len(s['stretches']):4d} {s['maxAbsSpeed']:4d} "
              f"{s['over640']:4d} {s['backjump']:4d}")
    print(f'segments {len(segs)}  TAS total {tot_tas} frames, TAS control frames {tot_ctrl}, '
          f'proven travel lower bound {tot_bound}, travel gap {tot_ctrl - tot_bound}')
    # ---- plain-text form for the Lean ladder tool (`tools/Bounds.lean`, `boundstool ladder`) ----
    # One `SEG` line per (world, level, area) segment, one `FRAME` line per movie frame:
    #   SEG <idx> <world> <level> <area> <start> <end> <tasFrames>
    #   FRAME <frame> <pos24> <ctrl 0|1>
    with open(OUT_TXT, 'w', encoding='utf-8', newline='\n') as f:
        for s in segs:
            f.write(f"SEG {s['idx']} {s['world']} {s['level']} {s['area']} "
                    f"{s['start']} {s['end']} {s['tas_frames']}\n")
        for fr in range(n):
            f.write(f"FRAME {fr} {int(pos24[fr])} {1 if ctrl[fr] else 0}\n")
    print('wrote', OUT_TXT)
    with open(OUT, 'w') as f:
        json.dump(dict(maxAdvance=MAX_ADVANCE, objective=17671, segments=segs,
                       marioStart=195, operModeVictory=17866), f, indent=1)
    print('wrote', OUT)
    return 0


if __name__ == '__main__':
    sys.exit(main())
