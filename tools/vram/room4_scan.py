#!/usr/bin/env python3
"""Room 4: the pipe entry as a *cell* predicate, and the single-tic check.

The sideways-pipe entry in 8-4 room 4 is not a position compare.  On a landing frame
(`Player_State = 0`) the side check builds a column window and looks one block-buffer
cell up:

    BlockBufferColumnPos ($06a0) = (page & 1) << 4 | (($86 + 13) >> 4)
    ($eb = BlockBufferAdderData[2] = 14 for a big player; passes y = 17,18 / 19,20 ->
     X_Adder 2,2 / 13,13; the 13 px right half sets the earliest trigger)
    GetBlockBufferAddr ($9be1)   : high nibble selects Block_Buffer_1 ($0500) or
                                   Block_Buffer_2 ($05d0); low nibble is added to the
                                   base low byte, so the slot is `($86 + 13) & 15`
    row                          : a 16-byte-strided y offset; 0x60 at the pipe landing
    ChkPBtm ($ddbb)              : gate on state 0, facing right, metatile $6c/$1f,
                                   GameEngineSubroutine = 8

so with the scroll in whole 16-px columns the predicate is absolute: the exit fires iff
`x24 >= 275200` (tested point `x24 + 13*256` reaches level column 68, slot 4, row 0x60).
The collision runs after the frame's horizontal move, so the frame that fires is the
first one whose *post-move* `x24` reaches 275200.

    PYTHONUTF8=1 python tools/vram/room4_scan.py              # TAS verdict
    PYTHONUTF8=1 python tools/vram/room4_scan.py --cells 48   # checkpoints
    PYTHONUTF8=1 python tools/vram/room4_scan.py --map 17414  # block-buffer dump
    PYTHONUTF8=1 python tools/vram/room4_scan.py --window      # every frame the window covers the pipe column
"""
import argparse
import json
import os
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'tools'))

from search.nes import Emu                       # noqa: E402
from endgame import common as C                  # noqa: E402

CACHE = os.path.join(ROOT, '.cache')
ENTRY_STATE = os.path.join(CACHE, 'r4_entry.npy')

PAGE, XPOS, XSUB, SPEED = 0x6D, 0x86, 0x0400, 0x57
GES, STATE, FACE, YHI, YPOS = 0x0E, 0x1D, 0x33, 0x00B5, 0x00CE
BUF_LO, BUF_HI = 0x0500, 0x05D0
BUF_LEN = 208
TILE_PIPE = 0x6C
X_ADDER, ROW_OFF, Y_ADDER_BIG = 13, 0x60, 0x12
X24_MIN = 275200                               # measured, tools/vram/room4_exit.py

ENTRY, LAST = 16719, 17414


def x24(ram):
    return (int(ram[PAGE]) << 16) | (int(ram[XPOS]) << 8) | int(ram[XSUB])


def cell_at(ram, x):
    """Buffer byte the side check reads if the player's x24 were `x`."""
    page, xs = (x >> 16) & 0xFF, (x >> 8) & 0xFF
    base = BUF_HI if page & 1 else BUF_LO
    col = (xs + X_ADDER) & 0xFF
    slot = ((page & 1) << 4) | (col >> 4)
    return base, slot, int(ram[base + ROW_OFF + (slot & 15)])


def post86(ram):
    """$86 after the frame's horizontal move: the move adds 16*$57 to (frac, $86)."""
    return (int(ram[XPOS]) + ((int(ram[XSUB]) + 16 * int(ram[SPEED])) >> 8)) & 0xFF


def side_row(ram):
    return ((int(ram[YPOS]) + Y_ADDER_BIG) & 0xF0) - 0x20


def window_ok(ram, x):
    return ((x >> 8) & 0xFF) & 15 >= 3        # tested point is inside slot 4


def snapshots(pads, k0=ENTRY, until=LAST + 2):
    emu = Emu(); emu.load(np.load(ENTRY_STATE))
    for f in range(ENTRY, k0):
        emu.step(pads[f] if f < len(pads) else 0)
    out = []
    for f in range(k0, until):
        out.append((f, emu.ram()))
        emu.step(pads[f] if f < len(pads) else 0)
    return out


def dump_map(emu, f):
    ram = emu.ram()
    print("=== frame %d  x24=%d ($6d=%d $86=%d $0400=%d $57=%d state=%d ges=%d yhi=%d ypos=%d)"
          % (f, x24(ram), ram[PAGE], ram[XPOS], ram[XSUB], ram[SPEED], ram[STATE],
             ram[GES], ram[YHI], ram[YPOS]))
    for base, name in ((BUF_LO, 'Block_Buffer_1 ($0500, even page)'),
                       (BUF_HI, 'Block_Buffer_2 ($05d0, odd page)')):
        print("--- %s" % name)
        for r in range(13):
            print("  row 0x%02x  %s" % (r * 16,
                  bytes(int(ram[base + r * 16 + i]) for i in range(16)).hex(' ')))
    print("--- side row 0x60, slots 0..15")
    base = BUF_HI if ram[PAGE] & 1 else BUF_LO
    print("  " + " ".join("%02x" % ram[base + ROW_OFF + s] for s in range(16)))
    print("--- cells just before / at the threshold")
    for x in (275152, 275184, 275200, 275216, 275536):
        base, slot, tile = cell_at(ram, x)
        print("  x24=%7d page=%d slot=%2d tile=$%02x window_ok=%d"
              % (x, (x >> 16) & 0xFF, slot, tile, window_ok(ram, x)))


def window(pads):
    """Every frame whose post-move side window covers slot 4, with the cell read."""
    emu = Emu(); emu.load(np.load(ENTRY_STATE))
    out = []
    for f in range(ENTRY, LAST + 2):
        ram = emu.ram(); pg = int(ram[PAGE]); post = post86(ram)
        base = BUF_HI if pg & 1 else BUF_LO
        row = side_row(ram) & 0xFF
        for A in (2, X_ADDER):
            if ((post + A) & 0xFF) >> 4 == 4:
                out.append(dict(f=f, page=pg, x86=int(ram[XPOS]), frac=int(ram[XSUB]),
                                speed=int(ram[SPEED]), post=post, ges=int(ram[GES]),
                                state=int(ram[STATE]), face=int(ram[FACE]), row=row,
                                cell=int(ram[base + row + 4]), add=A))
        emu.step(pads[f] if f < len(pads) else 0)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--k0', type=int, default=ENTRY)
    ap.add_argument('--cells', type=int, nargs='?', const=48, default=None)
    ap.add_argument('--map', type=int, default=None)
    ap.add_argument('--window', action='store_true', help='frames whose side window covers slot 4')
    ap.add_argument('--json', type=str, default=None)
    a = ap.parse_args()

    pads = C.pads()
    frames = snapshots(pads, k0=a.k0)
    exits, rows = [], []
    for i in range(1, len(frames)):
        f0, r0 = frames[i - 1]
        f1, r1 = frames[i]
        if int(r0[GES]) == 8 and int(r1[GES]) == 2:
            post = x24(r0) + 16 * int(r0[SPEED])
            base, slot, tile = cell_at(r0, post)
            exits.append(dict(frame=f0, x24_before=x24(r0), post=post, page=(post >> 16) & 0xFF,
                              slot=slot, tile=tile, window_ok=window_ok(r0, post),
                              speed=int(r0[SPEED]), state=int(r0[STATE])))
    rep = []
    if a.cells:
        k = 17000
        while k < LAST:
            rep.append(k); k += a.cells
    for f, ram in frames:
        if f in rep:
            base, slot, tile = cell_at(ram, x24(ram))
            rows.append(dict(f=f, x24=x24(ram), page=int(ram[PAGE]), x86=int(ram[XPOS]),
                             slot=slot, tile=tile, speed=int(ram[SPEED]),
                             state=int(ram[STATE]), ges=int(ram[GES])))

    print("baseline (HappyLee pads), frames %d..%d" % (frames[0][0], frames[-1][0]))
    print("GES 8 -> 2 transitions (pipe entry):")
    for e in exits:
        print("  frame %d: x24 %d -> post %d (page %d slot %d, tile $%02x, window_ok %d, "
              "speed %d, state %d)" % (e['frame'], e['x24_before'], e['post'], e['page'],
                                       e['slot'], e['tile'], e['window_ok'], e['speed'],
                                       e['state']))
    if not exits:
        print("  none")
    if a.window:
        w = window(pads)
        first = next((r for r in w if r['cell'] in (TILE_PIPE, 0x1F)), None)
        print("frames whose post-move window covers slot 4 (%d):" % len(w))
        for r in w:
            print("  f=%5d page=%d $86=%3d $0400=%3d $57=%2d post=%3d ges=%d state=%d face=%d "
                  "row=0x%02x cell=$%02x add=%d" % (r['f'], r['page'], r['x86'], r['frac'],
                  r['speed'], r['post'], r['ges'], r['state'], r['face'], r['row'], r['cell'],
                  r['add']))
        print("first frame whose window cell is a pipe metatile: %s"
              % (str(None) if first is None
                 else "f=%d cell=$%02x x86=%d" % (first['f'], first['cell'], first['x86'])))
    print("checkpoints:")
    for r in rows:
        print("  f=%5d x24=%7d page=%d $86=%3d slot=%2d tile=$%02x ges=%d state=%d speed=%2d"
              % (r['f'], r['x24'], r['page'], r['x86'], r['slot'], r['tile'], r['ges'],
                 r['state'], r['speed']))
    if a.json:
        with open(a.json, 'w') as fh:
            json.dump(dict(exits=exits, rows=rows, x24_min=X24_MIN), fh, indent=1)
        print('wrote %s' % a.json)

    if a.map is not None:
        emu = Emu(); emu.load(np.load(ENTRY_STATE))
        f = ENTRY
        while f < a.map:
            emu.step(pads[f] if f < len(pads) else 0); f += 1
        dump_map(emu, f)


if __name__ == '__main__':
    main()
