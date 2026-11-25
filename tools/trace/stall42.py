"""First-hand per-frame dump of the 4-2 underground 58-frame stall (frames 6785-6842).

Replicates `BlockBufferCollision` ($e3f0), `GetBlockBufferAddr` ($9be1),
`PlayerBGCollision` ($dc64) probe selection, `CheckForSolidMTiles` ($df8f) and
dumps `PlatformCollisionFlag` ($03a2,x) for every sprite slot.

Env tables (from `.cache/smb.asm`):
  BlockBufferAdderData $e3ad = [$00,$07,$0e]   (index 0 = big, upright, not swimming)
  BlockBuffer_X_Adder  $e3b0 = 28 bytes
  BlockBuffer_Y_Adder  $e3cc = 28 bytes
  SolidMTileUpperExt   $df8b = [$10,$61,$88,$c4]
  GetMTileAttrib       $dfb0 = (mt & $c0) rotated right 6 -> 0..3
  BlockBufferAddr      $9bdd = [$00,$d0,$05] -> base $0500 for even pages, $05d0 for odd

Probes (index = $eb + k):
  eb=0  : head 0, feet 1,2, sides 3,4 (->$00=2), side 5 (->$00=1)
  eb=7  : big + swimming
  eb=14 : small, or big + crouching

Usage: python tools/trace/stall42.py [--lo 6740] [--hi 6900] [--every 1] [--grid 6860]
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
SOLID_UPPER_EXT = [0x10, 0x61, 0x88, 0xc4]

PROBE_NAME = {0: 'head', 1: 'feetL', 2: 'feetR', 3: 'sideA(00=2)', 4: 'sideB(00=2)', 5: 'sideC(00=1)'}


def s8(v):
    return v - 256 if v >= 128 else v


def mt_attrib(mt):
    a = mt & 0xc0
    a = ((a << 1) & 0xff) | (a >> 7)           # asl + rol + rol of the masked value
    a = ((a << 1) & 0xff) | (a >> 7)
    return a >> 6 if False else (mt & 0xc0) >> 6


def is_solid(mt):
    # CheckForSolidMTiles: GetMTileAttrib then cmp SolidMTileUpperExt,x -> carry set = solid
    return mt >= SOLID_UPPER_EXT[(mt & 0xc0) >> 6]


def probe(nes, idx, x, page, y):
    """Return (addr, row, metatile) exactly as BlockBufferCollision computes them."""
    xa = XADDER[idx]
    xa16 = (x + xa) & 0xff
    carry = 1 if x + xa > 0xff else 0
    pg = (page + carry) & 0x01
    # A = (pg<<4) | ((x+XAdder & $ff) >> 4); GetBlockBufferAddr uses A>>4 as table
    # index (=> base) and A&$0f as the column.
    col = xa16 >> 4
    base = 0x0500 if pg == 0 else 0x05d0
    ya = (y + YADDER[idx]) & 0xf0
    row = (ya - 0x20) & 0xff
    return base + row + col, row, nes[base + row + col], col


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--movie', default=os.path.join(ROM, '..', 'happylee_4m54_032_official.fm2'))
    ap.add_argument('--lo', type=int, default=6740)
    ap.add_argument('--hi', type=int, default=6900)
    ap.add_argument('--every', type=int, default=1)
    ap.add_argument('--grid', nargs='*', type=int, default=[],
                    help='frames at which to dump the 13x16 block buffer grid')
    args = ap.parse_args()

    fr = parse_fm2(args.movie)
    nes = boot()
    for i, (_, m) in enumerate(fr):
        nes.controller = m
        nes.step()
        f = i + 1
        if f < args.lo:
            continue
        if f > args.hi:
            break
        if (f - args.lo) % args.every:
            continue

        x = nes[0x0086]
        page = nes[0x006d]
        y = nes[0x00ce]
        v = s8(nes[0x0057])
        eb = ADDERDATA[0] if (nes[0x0754] and not nes[0x0714]) else ADDERDATA[2]
        print(f'--- {f} pad=0x{m:02x} x24={(page << 16) | (x << 8) | nes[0x0400]} '
              f'x={page*256+x} y24={(nes[0x00b5] << 16) | (y << 8) | nes[0x0433]} '
              f'v={v} vy={s8(nes[0x009f])} state={nes[0x001d]} size={nes[0x0754]} '
              f'crouch={nes[0x0714]} face={nes[0x0033]} mdir={nes[0x0045]} '
              f'collbits=0x{nes[0x0490]:02x} sidetmr={nes[0x0785]} '
              f'GES={nes[0x000e]} area={nes[0x074e]} scrolllock={nes[0x072b]} '
              f'screenleft={nes[0x071a]}')
        for k in range(6):
            addr, row, mt, col = probe(nes, eb + k, x, page, y)
            print(f'   probe[{eb+k:2d}] {PROBE_NAME[k]:12s} addr=${addr:04x} col={col:2d} '
                  f'row=${row:02x} mt=${mt:02x} solid={int(is_solid(mt))} '
                  f'coin={int(mt in (0xc2, 0xc3))} climb={int(mt in (0x24, 0x25))}')
        print('   PlatformCollisionFlag =',
              ' '.join(f'{nes[0x03a2 + s]:02x}' for s in range(6)))
        for s in range(6):
            fl = nes[0x000f + s]
            if s and fl == 0:
                continue
            print(f'   slot{s}: flag=${fl:02x} id=${nes[0x0016 + s]:02x} st={nes[0x001e + s]:3d} '
                  f'x=${nes[0x006e + s]:02x}{nes[0x0087 + s]:02x}.{nes[0x0400 + s]:02x} '
                  f'y=${nes[0x00b5 + s]:02x}{nes[0x00cf + s]:02x}.{nes[0x0433 + s]:02x} '
                  f'v={s8(nes[0x0057 + s]):4d} vy={s8(nes[0x009f + s]):4d}')
        for g in args.grid:
            if g == f:
                xp, pgp = x, page
                for name, base in (('buf1 $0500 (even pg)', 0x0500), ('buf2 $05d0 (odd pg)', 0x05d0)):
                    print(f'   grid {name}:')
                    for r in range(13):
                        cells = []
                        for c in range(16):
                            mt = nes[base + r * 16 + c]
                            cells.append(f'{mt:02x}{"*" if is_solid(mt) else "."}')
                        print(f'     r{r:02d} ' + ' '.join(cells))


if __name__ == '__main__':
    main()
