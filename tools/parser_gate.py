#!/usr/bin/env python
"""Check `NesMario/Bounds/{Blocks,Parser}.lean`'s buffer claims against a real run.

`Parser.lean` proves that anything the merge keeps has passed `BlockBuffLowBounds`, i.e. that the
block buffer never holds a non-zero metatile below the storage bound.  `Blocks.lean`'s
`sideObstructs_imp_stored` *assumes* that; the whole point of `Parser.merge_stored` is to stop
assuming it.  This script tests the claim the way the ROM actually behaves: run the HappyLee TAS
through cynes and look at every byte of both block buffers on every frame.

    python tools/parser_gate.py check          # invariant over the whole TAS (exit 1 on violation)
    python tools/parser_gate.py stats          # histogram of what the buffers hold
    python tools/parser_gate.py cells          # non-zero cells on frame 3000, as (col,row,value)

Two further checks, cheap and worth having:

* the buffers are 208 bytes each (`$0500-$05cf`, `$05d0-$069f`), so `$06a0` is a gap and
  `MetatileBuffer $06a1` starts immediately after — anything non-zero at `$06a0` would falsify the
  geometry in `Parser.cellAt_mem`;
* every non-zero value satisfies `T4 storeLow group <= value`, which is the predicate Lean proves.
"""
from __future__ import annotations

import sys

sys.path.insert(0, "tools")

BLOCK_1 = 0x0500
BLOCK_2 = 0x05D0
BUFFER_LEN = 0xD0
METATILE_BUFFER = 0x06A1

# BlockBuffLowBounds $9504
STORE_LOW = [0x10, 0x51, 0x88, 0xC0]


def stored(m: int) -> bool:
    """`NesMario.Bounds.stored`: group = m / 64, keep when m >= STORE_LOW[group]."""
    return m >= STORE_LOW[(m // 64) % 4]


def iter_frames(limit: int | None = None):
    """Yield `(frame, ram)` for the TAS, RAM as a bytearray of the full 2 KiB."""
    import endgame.common as C
    from search.nes import RAM_LEN, RAM_OFF

    pads, emu = C.pads(), C.Emu()
    n = len(pads) if limit is None else min(limit, len(pads))
    for f in range(n):
        yield f, bytearray(emu.save()[RAM_OFF:RAM_OFF + RAM_LEN])
        emu.step(pads[f])


def check(limit: int | None = None) -> int:
    bad_value = 0
    bad_gap = 0
    nonzero = 0
    frames = 0
    first = None
    for f, ram in iter_frames(limit):
        frames += 1
        for a in range(BLOCK_1, BLOCK_2 + BUFFER_LEN):
            v = ram[a]
            if v:
                nonzero += 1
                if not stored(v):
                    bad_value += 1
                    if first is None:
                        first = (f, a, v)
        if ram[METATILE_BUFFER - 1]:
            bad_gap += 1
    print(f"frames              {frames}")
    print(f"non-zero cells      {nonzero}")
    print(f"below store bound   {bad_value}")
    print(f"$06a0 non-zero      {bad_gap}")
    if bad_value:
        f, a, v = first
        buf = 1 if a < BLOCK_2 else 2
        print(f"  first violation  frame {f}  ${a:04x} (buffer {buf}, "
              f"col {(a - (BLOCK_1 if buf == 1 else BLOCK_2)) % 16}, "
              f"row {(a - (BLOCK_1 if buf == 1 else BLOCK_2)) // 16})  value ${v:02x}")
    ok = bad_value == 0
    print("\nPASS: every non-zero cell was kept by the merge" if ok else "\nFAIL")
    return 0 if ok else 1


def stats(limit: int | None = None) -> int:
    from collections import Counter

    hist: Counter[int] = Counter()
    per_frame: list[int] = []
    for f, ram in iter_frames(limit):
        n = 0
        for a in range(BLOCK_1, BLOCK_2 + BUFFER_LEN):
            v = ram[a]
            if v:
                hist[v] += 1
                n += 1
        per_frame.append(n)
    print(f"frames {len(per_frame)}  mean non-zero/frame {sum(per_frame)/max(1,len(per_frame)):.1f}"
          f"  max {max(per_frame)}  min {min(per_frame)}")
    print("\nmost common metatiles in the block buffer:")
    for v, c in hist.most_common(20):
        print(f"  ${v:02x}  group {v // 64}  {c:7d}   stored={stored(v)}")
    return 0


def cells(frame: int = 3000) -> int:
    for f, ram in iter_frames(frame + 1):
        if f != frame:
            continue
        print(f"frame {frame}: non-zero block-buffer cells")
        for base, name in ((BLOCK_1, "buffer 1"), (BLOCK_2, "buffer 2")):
            print(f"  {name} (${base:04x})")
            rows: dict[int, list[str]] = {}
            for a in range(base, base + BUFFER_LEN):
                v = ram[a]
                if v:
                    col = (a - base) % 16
                    row = (a - base) // 16
                    rows.setdefault(row, []).append(f"c{col}=${v:02x}")
            for row in sorted(rows):
                print(f"    r{row:2d}  " + "  ".join(rows[row]))
    return 0


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "check"
    arg = int(sys.argv[2]) if len(sys.argv) > 2 else None
    if cmd == "cells":
        sys.exit(cells(arg if arg is not None else 3000))
    sys.exit({"check": check, "stats": stats}[cmd](arg))
