"""VRAM buffer occupancy of the HappyLee TAS (S7, gate G2).

Reads the per-frame RAM trace of the reference movie (`.cache/cynes_ram_17868.npy`,
R[f] = RAM after stepping pad f, 0-based, same convention as `tools/route/*` and
`smbtool`) and answers:

  * distribution of VRAM_Buffer1_Offset ($0300) / VRAM_Buffer2_Offset ($0340) /
    VRAM_Buffer_AddrCtrl ($0773);
  * every frame with $0300 above a threshold (default 40), grouped into runs, with the
    gameplay context (OperMode, GES, world/level/area, previous level's offset);
  * which HUD entries are in the buffer at those frames (decoded from the buffer bytes
    themselves: 3-byte headers `$20/$22, low, len`, data, terminator);
  * longest runs of frames in which a column was rendered ($0340 != 0 at frame end, i.e.
    AddrCtrl was 6 for the NMI => buffer 1 is NOT flushed => carries over).

Usage (repo root):
  PYTHONUTF8=1 python tools/vram/occupancy.py                 # summary
  PYTHONUTF8=1 python tools/vram/occupancy.py --frames        # per-frame table of high frames
  PYTHONUTF8=1 python tools/vram/occupancy.py --npy X.npy     # other trace
"""
import argparse
import os
import sys

import numpy as np

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))

OFF1 = 0x0300          # VRAM_Buffer1_Offset
BUF1 = 0x0301          # VRAM_Buffer1   ($0301-$033F, 63 bytes by the disassembly's {addr/63})
OFF2 = 0x0340          # VRAM_Buffer2_Offset
BUF2 = 0x0341          # VRAM_Buffer2
CTRL = 0x0773          # VRAM_Buffer_AddrCtrl
OPMODE = 0x0770
GES = 0x000E
WLD, LVL, AREA = 0x075F, 0x075C, 0x0760
TIMER = 0x07F8         # GameTimerDisplay (3 digits, hundreds first)
COINS = 0x07DB         # CoinTally

STATUS_HEADERS = {
    0x62: 'score',
    0x6D: 'coins',
    0x7A: 'timer',
    0xF0: 'topscore',
    0x23: 'attribute',
}


def decode_buffer1(ram):
    """Walk VRAM_Buffer1 like UpdateScreen does: 3-byte header (hi, lo, len|flags),
    `len & 0x3F` data bytes, then the next header; stops at a zero byte."""
    out = []
    p, end = BUF1, min(BUF1 + 0x40, 0x0800)
    while p + 2 < end:
        hi, lo, ln = int(ram[p]), int(ram[p + 1]), int(ram[p + 2])
        if hi == 0:
            break
        n = ln & 0x3F
        out.append((hi, lo, ln, [int(v) for v in ram[p + 3:p + 3 + n]]))
        p += 3 + n
    return out


def describe(entries):
    parts = []
    for hi, lo, ln, data in entries:
        what = STATUS_HEADERS.get(lo, '?')
        parts.append('%02x%02x/%d(%s)' % (hi, lo, ln & 0x3F, what))
    return ' '.join(parts)


def runs(idx):
    """Group sorted frame indices into (start, end, length) runs of consecutive frames."""
    out = []
    for f in idx:
        f = int(f)
        if out and f == out[-1][1] + 1:
            out[-1][1] = f
            out[-1][2] += 1
        else:
            out.append([f, f, 1])
    return [tuple(r) for r in out]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--npy', default=os.path.join(ROOT, '.cache', 'cynes_ram_17868.npy'))
    ap.add_argument('--level', type=int, default=40, help='report frames whose $0300 exceeds this')
    ap.add_argument('--frames', action='store_true', help='per-frame table for high frames')
    ap.add_argument('--max-runs', type=int, default=40)
    a = ap.parse_args()

    R = np.load(a.npy)
    n = len(R)
    off1 = R[:, OFF1].astype(int)
    off2 = R[:, OFF2].astype(int)
    ctrl = R[:, CTRL].astype(int)
    ges = R[:, GES].astype(int)
    om = R[:, OPMODE].astype(int)
    print('frames: %d' % n)
    print('$0300 (buffer1 offset): min %d max %d mean %.2f' % (off1.min(), off1.max(), off1.mean()))
    print('$0340 (buffer2 offset): min %d max %d ; nonzero frames %d' %
          (off2.min(), off2.max(), int((off2 != 0).sum())))
    print('$0773 (addr ctrl) histogram: %s' % dict(zip(*np.unique(ctrl, return_counts=True))))
    print('$0300 histogram of nonzero values:')
    vals, cnts = np.unique(off1[off1 > 0], return_counts=True)
    print('  ' + ', '.join('%d:%d' % (int(v), int(c)) for v, c in zip(vals, cnts)))
    print('$0300 >= 63: %s' % list(np.nonzero(off1 >= 63)[0]))
    print('$0300 >= %d: %s' % (a.level, list(np.nonzero(off1 >= a.level)[0])))

    # ---- growth analysis: how big can one frame's queue get? ----------------
    # A single AreaParserTaskHandler sweep runs the 8 default tasks, i.e. four
    # RenderAreaGraphics spans (29 B) plus one RenderAttributeTables span (28 B)
    # = 144 bytes.  Anything larger needs two sweeps in the same frame.
    d1 = np.diff(off1)
    d2 = np.diff(off2)
    print('\ngrowth of $0300 per frame: max %d (frame %d), values seen %s'
          % (d1.max(), int(np.argmax(d1)) + 1, sorted(set(d1[d1 > 0].tolist()))))
    print('growth of $0340 per frame: max %d (frame %d), values seen %s'
          % (d2.max(), int(np.argmax(d2)) + 1, sorted(set(d2[d2 > 0].tolist()))))
    print('frames whose $0340 grows by more than one full sweep (>144): %s'
          % list(np.nonzero(d2 > 144)[0]))
    print('frames whose $0340 grows to a span end past $0400 (off2 >= 162): %s'
          % list(np.nonzero(off2 >= 162)[0]))
    # true highest address written: a sweep appends `growth` bytes starting at the
    # offset it found, i.e. it covers [$0341+off2[f-1], $0341+off2[f-1]+growth-1].
    end = 0
    for f in range(1, len(off2)):
        if d2[f - 1] > 0:
            end = max(end, 0x341 + off2[f - 1] + d2[f - 1])
    print('largest $0340 write address on the route: $%04x (last byte of the biggest sweep)'
          % (end - 1))
    print('smallest $0340 that would touch $0400: 48 (a 144-byte sweep) / 99 to touch $0433')
    end1 = 0
    for f in range(1, len(off1)):
        if d1[f - 1] > 0:
            end1 = max(end1, 0x301 + off1[f - 1] + d1[f - 1])
    print('largest $0300 write address on the route: $%04x (last byte of the biggest append)'
          % (end1 - 1))
    print('smallest $0300 that would touch $0400: 240 (16-byte HUD entry) / 254 (2 B entry)')

    # contiguous runs of frames with a column rendered ($0340 != 0 at frame end -> AddrCtrl=6
    # at the NMI of the *next* frame -> buffer 1 not flushed)
    col = np.nonzero(off2 != 0)[0]
    rr = runs(col)
    print('\nframes with a column render pending at frame end: %d, in %d runs; '
          'longest run %d' % (len(col), len(rr), max([r[2] for r in rr], default=0)))
    rr.sort(key=lambda r: -r[2])
    print('longest runs (start,end,len): %s' % rr[:10])

    # where do columns get rendered, per level?
    wl = R[:, WLD].astype(int) * 4 + R[:, LVL].astype(int)
    print('\ncolumn-render frames per level (wld*4+lvl):')
    for k in sorted(set(wl.tolist())):
        m = wl == k
        c = int((off2[m] != 0).sum())
        print('  level key %d: frames %d, column frames %d' % (k, int(m.sum()), c))

    # per-level max buffer-1 offset and the frame it occurs at
    print('\nper-level max $0300:')
    for k in sorted(set(wl.tolist())):
        m = np.nonzero(wl == k)[0]
        j = m[int(np.argmax(off1[m]))]
        print('  level key %d: max %d at frame %d (GES %d)' % (k, off1[j], j, ges[j]))

    high = np.nonzero(off1 > a.level)[0]
    if a.frames:
        print('\nframe  off1 off2 ctrl om ges wld-lvl-area  buffer1 entries')
        for f in high:
            print('%5d %4d %4d %4d %2d %3d  %d-%d-%d   %s' % (
                f, off1[f], off2[f], ctrl[f], om[f], ges[f],
                R[f, WLD] + 1, R[f, LVL] + 1, R[f, AREA], describe(decode_buffer1(R[f]))))
    print('\nhigh run grouping (>%d): %s' % (a.level, runs(high)[:a.max_runs]))


if __name__ == '__main__':
    main()
