"""Generate the Lean opcode decode table from the cynes C++ source.

The Lean CPU core is a hand-port of `cynes/src/cpu.cpp`; the 256-entry decode table is the
one piece that must be byte-exact, so it is generated from the C++ source instead of being
transcribed by hand.

Usage:
  python tools/ace_opcodes.py --check      # compare Cpu.lean's table against cynes
  python tools/ace_opcodes.py --emit       # print the Lean `opTable` literal
  python tools/ace_opcodes.py --map        # print `opcode: MNEMONIC/mode` for review

Source of truth: `.cache/cynes/src/cpu.cpp` (`CPU::ADDRESSING_MODES`, `CPU::INSTRUCTIONS`).
Fetch it with `git clone https://github.com/Youlixx/cynes .cache/cynes` (or
`pip download cynes --no-binary :all:` and unpack the sdist, same files).
"""
import argparse
import os
import re
import sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
CPU_CPP = os.path.join(ROOT, '.cache', 'cynes', 'src', 'cpu.cpp')
CPU_LEAN = os.path.join(ROOT, 'NesMario', 'Cpu.lean')


def _array(src, decl):
    """Extract the 256 `&CPU::name` entries of the array declared by `decl`."""
    start = src.index(decl)
    body = src[start:src.index('};', start)]
    names = re.findall(r'&CPU::(\w+)', body)
    if len(names) != 256:
        raise SystemExit(f'{decl}: expected 256 entries, got {len(names)}')
    return names


def cynes_table(path=CPU_CPP):
    src = open(path, encoding='utf-8').read()
    modes = _array(src, 'ADDRESSING_MODES[256] = {')
    ops = _array(src, 'INSTRUCTIONS[256] = {')
    table = []
    for opc, (m, o) in enumerate(zip(modes, ops)):
        assert m.startswith('addr_'), m
        assert o.startswith('op_'), o
        table.append((opc, o[3:].upper(), m[5:]))
    return table


def lean_table(path=CPU_LEAN):
    src = open(path, encoding='utf-8').read()
    start = src.index('def opTable : Array (Mn × Mode) := #[')
    body = src[start:src.index(']', start)]
    entries = re.findall(r'\(\.(\w+), \.(\w+)\)', body)
    if len(entries) != 256:
        raise SystemExit(f'Lean opTable: expected 256 entries, got {len(entries)}')
    return [(i, mn, md) for i, (mn, md) in enumerate(entries)]


def emit(table):
    out = ['def opTable : Array (Mn × Mode) := #[']
    for row in range(32):
        cells = ', '.join(f'(.{mn}, .{md})' for _, mn, md in table[row * 8:row * 8 + 8])
        out.append('    ' + cells + (',' if row < 31 else ''))
    out.append(']')
    return '\n'.join(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--emit', action='store_true')
    ap.add_argument('--map', action='store_true')
    a = ap.parse_args()
    tbl = cynes_table()
    if a.map or not (a.check or a.emit):
        for opc, mn, md in tbl:
            print(f'{opc:02X} {mn}/{md}')
    if a.emit:
        print(emit(tbl))
    if a.check:
        lean = lean_table()
        bad = [(opc, mn, md, lmn, lmd) for (opc, mn, md), (_, lmn, lmd) in zip(tbl, lean)
               if not (mn == lmn and md == lmd)]
        print(f'cynes entries {len(tbl)}, lean entries {len(lean)}, mismatches {len(bad)}',
              file=sys.stderr)
        for opc, mn, md, lmn, lmd in bad:
            print(f'  {opc:02X}: cynes {mn}/{md}  lean {lmn}/{lmd}', file=sys.stderr)
        return 1 if bad else 0
    return 0


if __name__ == '__main__':
    sys.exit(main())
