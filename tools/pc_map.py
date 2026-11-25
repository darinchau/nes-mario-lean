#!/usr/bin/env python3
"""Build the legal-instruction-start bitmap used by `pc_audit` (the `S` oracle).

SMB's code is fully disassembled in `.cache/smb.txt` (6502bench SourceGen export), one line per
instruction / data directive:

    8215: 20 04 8e                     jsr     JumpEngine
    8218: 31 82                        .dd2    TitleScreenMode
    8222: 2c                           bit ▼   Fireball_BoundBoxCtrl   ;BIT instruction opcode

Instruction starts are the lines whose mnemonic column is a real 6502 mnemonic; `.dd2`/`.bulk`
lines are data (jump tables, the CHR dump) and are never executed by legal control flow. The
result is a 0x10000-byte map (1 = legal instruction start) that lets the audit tell

    $2020          <- ROM address, but not an instruction start  => control flow left the game
    $D280          <- legal start, but reached from a wild index => narrow-ACE (gate not satisfied)

apart, without knowing which dispatch was intended.

Usage: python tools/pc_map.py [--out .cache/smb_starts.bin] [--stats]
"""
import argparse
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..')
LISTING = os.path.join(ROOT, '.cache', 'smb.txt')
DEFAULT_OUT = os.path.join(ROOT, '.cache', 'smb_starts.bin')

MNEMONICS = set('''
adc and asl bcc bcs beq bit bmi bne bpl brk bvc bvs clc cld cli clv cmp cpx cpy dec dex dey
eor inc inx iny jmp jsr lda ldx ldy lsr nop ora pha php pla plp rol ror rti rts sbc sec sed sei
sta stx sty tax tay tsx txa txs tya
'''.split())

LINE = re.compile(r'^([0-9a-f]{4}): +((?:[0-9a-f]{2} +)+)')


def mnemonic_of(line):
    """First 6502 mnemonic token on a listing line, or None.

    Lines carry an optional label between the bytes and the mnemonic, and the operand may be
    prefixed by a `▼` marker:

        8000: 78           Start           sei          ;pretty standard 6502 type init
        8014: a0 fe                        ldy     #<ColdBootOffset
        8222: 2c                           bit ▼   Fireball_BoundBoxCtrl
    """
    m = LINE.match(line)
    if not m:
        return None
    tail = line[m.end(2):].split(';')[0].replace('▼', ' ')
    for tok in tail.split():
        t = tok.lower()
        if t in MNEMONICS:
            return t
        if t.startswith('.'):
            return None
    return None


def build_map(path=LISTING):
    starts = bytearray(0x10000)
    n = 0
    data = 0
    for raw in open(path, encoding='utf-8', errors='replace'):
        line = raw.strip()
        m = LINE.match(line)
        if not m:
            continue
        if mnemonic_of(line) is None:
            data += 1
            continue
        starts[int(m.group(1), 16)] = 1
        n += 1
    return starts, n, data


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', default=DEFAULT_OUT)
    ap.add_argument('--listing', default=LISTING)
    ap.add_argument('--stats', action='store_true')
    a = ap.parse_args()

    starts, n, data = build_map(a.listing)
    os.makedirs(os.path.dirname(a.out), exist_ok=True)
    open(a.out, 'wb').write(bytes(starts))
    print(f'{a.out}: {n} instruction starts ({data} data-directive lines skipped)')

    if a.stats:
        addr = [i for i, v in enumerate(starts) if v]
        print(f'  range ${min(addr):04X}-${max(addr):04X}')
        # highest pc that can still fall through: opcode at $FFFF wraps to $0000 (RAM).
        top = max(addr)
        print(f'  highest start ${top:04X}, next pc ${top + 1:04X}'
              + (' -> WRAPS to RAM' if top + 1 > 0xFFFF else ''))
        islands, prev = [], None
        for i in addr:
            if prev is None or i - prev > 0x10:
                islands.append((i, i))
            else:
                islands[-1] = (islands[-1][0], i)
            prev = i
        print(f'  {len(islands)} contiguous code islands; last 3: '
              + ', '.join(f'${s:04X}-${e:04X}' for s, e in islands[-3:]))


if __name__ == '__main__':
    main()
