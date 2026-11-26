#!/usr/bin/env python
"""Check `NesMario/Bounds/Blocks.lean`'s tables against the cartridge.

The Lean file carries eight ROM tables as literals.  Lean proofs never mention the ROM, so the link
between them is exactly one claim: *these literals are those bytes*.  This script is that claim's
only support, so it is deliberately paranoid — it re-derives every literal from `super-mario.nes`
and fails on any difference, including a length change.

    python tools/blocks_gate.py romcheck      # verify all tables (exit 1 on mismatch)
    python tools/blocks_gate.py tables        # print the ROM's bytes for each table

The addresses come from `decompiled.html`'s listing; the PRG offset is `addr - $8000 + 16` for an
iNES file with a 16-byte header and a 32 KiB PRG bank (NROM, mapper 0).
"""
from __future__ import annotations

import sys

ROM = "super-mario.nes"
HEADER = 16
PRG_BASE = 0x8000

# (Lean name, ROM address, the literal in NesMario/Bounds/Blocks.lean)
TABLES: list[tuple[str, int, list[int]]] = [
    ("adderBases / BlockBufferAdderData", 0xE3AD, [0x00, 0x07, 0x0E]),
    ("bbXAdder / BlockBuffer_X_Adder", 0xE3B0, [
        0x08, 0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D, 0x08, 0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D,
        0x08, 0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D, 0x08, 0x00, 0x10, 0x04, 0x14, 0x04, 0x04]),
    ("bbYAdder / BlockBuffer_Y_Adder", 0xE3CC, [
        0x04, 0x20, 0x20, 0x08, 0x18, 0x08, 0x18, 0x02, 0x20, 0x20, 0x08, 0x18, 0x08, 0x18,
        0x12, 0x20, 0x20, 0x18, 0x18, 0x18, 0x18, 0x18, 0x14, 0x14, 0x06, 0x06, 0x08, 0x10]),
    ("bbAddr / BlockBufferAddr", 0x9BDD, [0x00, 0xD0, 0x05, 0x05]),
    ("storeLow / BlockBuffLowBounds", 0x9504, [0x10, 0x51, 0x88, 0xC0]),
    ("solidHigh / SolidMTileUpperExt", 0xDF8B, [0x10, 0x61, 0x88, 0xC4]),
    ("climbHigh / ClimbMTileUpperExt", 0xDF96, [0x24, 0x6D, 0x8A, 0xC6]),
    ("bgUpperExtent / PlayerBGUpperExtent", 0xDC62, [0x20, 0x10]),
]


def lean_list(path: str, name: str) -> list[int]:
    """Parse `def NAME : List Nat := [ ... ]` out of a Lean file."""
    import re
    src = open(path, encoding="utf-8").read()
    m = re.search(r"def " + name + r" : List Nat := \[(.*?)\]", src, re.S)
    if not m:
        raise ValueError(f"missing list {path}:{name}")
    return [int(t.strip(), 0) for t in m.group(1).split(',') if t.strip()]


# Tables embedded as long literals in other files: (Lean name, file, def name, ROM address)
LEAN_TABLES = [
    ("sceneryRom $92f6..$93fb", "NesMario/Bounds/Scenery.lean", "sceneryRom", 0x92F6, 262),
    ("bitmasks / Bitmasks", "NesMario/Bounds/Scenery.lean", "bitmasks", 0xC68A, 8),
]


def rom_bytes(rom: bytes, addr: int, n: int) -> list[int]:
    off = HEADER + addr - PRG_BASE
    return list(rom[off:off + n])


def romcheck(path: str = ROM) -> int:
    rom = open(path, "rb").read()
    if rom[:4] != b"NES\x1a":
        print(f"{path}: not an iNES file")
        return 1
    bad = 0
    for name, addr, lit in TABLES:
        got = rom_bytes(rom, addr, len(lit))
        if got == lit:
            print(f"OK   ${addr:04x}  {name:34s} ({len(lit)} bytes)")
        else:
            bad += 1
            print(f"FAIL ${addr:04x}  {name:34s}")
            print(f"       rom  = {[hex(x) for x in got]}")
            print(f"       lean = {[hex(x) for x in lit]}")
    for name, path, dname, addr, size in LEAN_TABLES:
        lit = lean_list(path, dname)
        got = rom_bytes(rom, addr, size)
        if got == lit:
            print(f"OK   ${addr:04x}  {name:34s} ({len(lit)} bytes, parsed from {path})")
        else:
            bad += 1
            diff = [i for i, (a, b) in enumerate(zip(got, lit)) if a != b]
            print(f"FAIL ${addr:04x}  {name:34s} first diff at +{diff[:1]}")
    total = len(TABLES) + len(LEAN_TABLES)
    print(f"\n{total - bad}/{total} tables match the cartridge")
    return 1 if bad else 0


def tables(path: str = ROM) -> int:
    rom = open(path, "rb").read()
    for name, addr, lit in TABLES:
        print(f"${addr:04x}  {name}  ({len(lit)} bytes)")
        print(f"  {' '.join(f'${x:02x}' for x in rom_bytes(rom, addr, len(lit)))}")
    return 0


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "romcheck"
    sys.exit({"romcheck": romcheck, "tables": tables}[cmd]())
