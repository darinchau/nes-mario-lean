"""Compact 4-2 stall trace + block-buffer write log.

Modes:
  --compact (default) : one line per frame: pads, x/y, speeds, state, collision bits, side probes
  --bufwatch          : log every change to the 13x16 block buffers ($0500..$069f) together with the
                        area-parser state ($071f AreaParserTaskNum, $0725 CurrentPageLoc,
                        $0726 CurrentColumnPos, $0727 TerrainControl, $0742 BackgroundScenery),
                        so we can see which absolute column/page the parser actually wrote.

Usage:
  python tools/trace/bufwatch.py --lo 6700 --hi 6900
  python tools/trace/bufwatch.py --bufwatch --lo 6543 --hi 7000
  python tools/trace/bufwatch.py --lo 6780 --hi 6790 --full
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from replay import boot, ROM  # noqa: E402
from fm2 import parse_fm2  # noqa: E402

XADDER = [0x08, 0x03, 0x0c, 0x02, 0x02, 0x0d, 0x0d, 0x08, 0x03, 0x0c, 0x02, 0x02,
          0x0d, 0x0d, 0x08, 0x03, 0x0c, 0x02, 0x02, 0x0d, 0x0d, 0x08, 0x00, 0x10,
          0x04, 0x14, 0x04, 0x04]
YADDER = [0x04, 0x20, 0x20, 0x08, 0x18, 0x08, 0x18, 0x02, 0x20, 0x20, 0x08, 0x18,
          0x08, 0x18, 0x12, 0x20, 0x20, 0x18, 0x18, 0x18, 0x18, 0x18, 0x14, 0x14,
          0x06, 0x06, 0x08, 0x10]
ADDERDATA = [0x00, 0x07, 0x0e]
NAMES = {0: 'head', 1: 'feetL', 2: 'feetR', 3: 'sideA', 4: 'sideB', 5: 'sideC'}
BUF = list(range(0x0500, 0x06a0))


def s8(v):
    return v - 256 if v >= 128 else v


def probe(nes, idx, x, page, y):
    """Exact replica of BlockBufferCollision + GetBlockBufferAddr address arithmetic."""
    xa16 = (x + XADDER[idx]) & 0xff
    carry = 1 if x + XADDER[idx] > 0xff else 0
    pg = (page + carry) & 1
    col = xa16 >> 4
    base = 0x0500 if pg == 0 else 0x05d0
    row = (((y + YADDER[idx]) & 0xf0) - 0x20) & 0xff
    return base + row + col, row, nes[base + row + col], col


def eb_of(nes):
    if nes[0x0754] == 0 or nes[0x0714] != 0:
        return ADDERDATA[2]
    if nes[0x0704] != 0:
        return ADDERDATA[1]
    return ADDERDATA[0]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--movie', default=os.path.join(ROM, '..', 'happylee_4m54_032_official.fm2'))
    ap.add_argument('--lo', type=int, default=6700)
    ap.add_argument('--hi', type=int, default=6900)
    ap.add_argument('--bufwatch', action='store_true')
    ap.add_argument('--full', action='store_true', help='print all six probes per frame')
    ap.add_argument('--grid', type=int, nargs='*', default=[])
    args = ap.parse_args()

    fr = parse_fm2(args.movie)
    nes = boot()
    prev = None
    for i, (_, m) in enumerate(fr):
        nes.controller = m
        nes.step()
        f = i + 1
        if f < args.lo:
            continue
        if f > args.hi:
            break

        if args.bufwatch:
            cur = bytes(nes[a] for a in BUF)
            if prev is not None:
                changed = [k for k in range(len(BUF)) if prev[k] != cur[k]]
                cols = sorted({(k & 0x0f, 'buf1' if k < 0xd0 else 'buf2') for k in changed})
                if cols:
                    pl = nes[0x0725]
                    print(f'{f:5d} GES={nes[0x000e]} task={nes[0x071f]} '
                          f'curpage={pl} curcol={nes[0x0726]} '
                          f'terrain={nes[0x0727]:02x} bg={nes[0x0742]:02x} '
                          f'screenleft={nes[0x071a]} columns={cols}')
                    for c, b in cols:
                        base = 0x0500 if b == 'buf1' else 0x05d0
                        colbm = bytes(nes[base + r * 16 + c] for r in range(13))
                        print(f'      {b} col={c:2d} -> ' + ' '.join(f'{v:02x}' for v in colbm))
            prev = cur
            continue

        x, page, y = nes[0x0086], nes[0x006d], nes[0x00ce]
        eb = eb_of(nes)
        mt = [probe(nes, eb + k, x, page, y)[2] for k in range(6)]
        pcf = [nes[0x03a2 + s] for s in range(6)]
        print(f'{f:5d} pad={m:3d} x={page * 256 + x:5d} y={nes[0x00b5] * 256 + y:4d}'
              f'({x:02x},{y:02x}) v={s8(nes[0x0057]):4d} vy={s8(nes[0x009f]):4d} '
              f'st={nes[0x001d]} size={nes[0x0754]} cr={nes[0x0714]} face={nes[0x0033]} '
              f'mdir={nes[0x0045]} cb={nes[0x0490]:02x} tmr={nes[0x0785]:2d} '
              f'scrl={nes[0x071a]} eb={eb:02x} '
              f'mt={"/".join(f"{v:02x}" for v in mt)} pcf={"".join(f"{v:02x}" for v in pcf)} '
              f'area={nes[0x074e]} GES={nes[0x000e]}')
        if args.full:
            for k in range(6):
                addr, row, v, col = probe(nes, eb + k, x, page, y)
                print(f'        {NAMES[k]:6s} idx={eb + k:2d} ${addr:04x} col={col:2d} '
                      f'row=${row:02x} mt=${v:02x} absx={page * 256 + col * 16}')
        for g in args.grid:
            if g == f:
                for name, base in (('buf1', 0x0500), ('buf2', 0x05d0)):
                    print(f'   {name} (cols 0..15, rows 0..12, abs y = 32+16*row):')
                    for r in range(13):
                        print(f'     r{r:02d} ' + ' '.join(f'{nes[base + r * 16 + c]:02x}'
                                                           for c in range(16)))


if __name__ == '__main__':
    main()
