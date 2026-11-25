#!/usr/bin/env python3
"""Enumerate the state -> pc map of every `jsr JumpEngine` dispatch in SMB.

`JumpEngine` ($8E04) is the only indirect jump in the ROM:

    8e04  asl A                            ; y = 2*A mod 256
    8e06  pla / sta $04 / pla / sta $05    ; $04:$05 := jsr_addr + 2  (the jsr's 3rd byte)
    8e0c  iny / lda ($04),y / sta $06      ; $06 := ROM[base + (2A+1) mod 256]
    8e11  iny / lda ($04),y / sta $07      ; $07 := ROM[base + (2A+2) mod 256]
    8e16  jmp ($0006)

So for any dispatch value A the successor pc is a pure function of ROM bytes:
`target(A) = ROM[base+(2A+1)&255] | ROM[base+(2A+2)&255]<<8`.

In-range A yields the intended routine.  Out-of-range A reads whatever follows the
table, which may be *code bytes* -> a target below $8000, i.e. PC leaving ROM.
This script prints, for every site and every A, whether the target is legal ROM
(>= $8000) or a wild target, so that "no ACE" can be stated as a bound on A.

Usage: python tools/jumpengine_tables.py [--wild-only] [--site ADDR]
"""
import argparse
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..')
LISTING = os.path.join(ROOT, '.cache', 'smb.txt')
ROM = os.path.join(ROOT, 'super-mario.nes')

# Index expression as written at each site (from .cache/smb.txt), for the report.
INDEX = {
    0x8215: 'OperMode ($0770)',
    0x8234: 'OperMode_Task ($0772)',
    0x83A3: 'OperMode_Task ($0772)',
    0x856A: 'ScreenRoutineTask ($073C)',
    0x921B: 'OperMode_Task ($0772)',
    0x92C8: 'AreaParserTaskNum-1 ($071F)',
    0x9664: '$00+$07 (page-0 scratch)',
    0x9743: 'AreaStyle',
    0xAEDF: 'OperMode_Task ($0772)',
    0xB04C: 'GameEngineSubroutine ($000E)',
    0xB34E: 'Y (climb/slide)',
    0xBDBD: 'block number (cmp #$09)',
    0xC27F: 'Y (enemy type)',
    0xC7A8: 'Enemy_ID-$12',
    0xC88F: 'Enemy_ID-$14',
    0xC907: 'Enemy_ID,x',
    0xC987: 'Enemy_ID-$24 (large platform)',
    0xD2E5: 'StarFlagTaskControl (cmp #$05)',
}


def load_rom():
    data = open(ROM, 'rb').read()
    prg = data[16:]
    # NROM: mirror the PRG window as needed
    return prg, len(prg)


def rom_byte(prg, addr):
    off = (addr - 0x8000) & (len(prg) - 1) if len(prg) & (len(prg) - 1) == 0 else (addr - 0x8000) % len(prg)
    return prg[off]


def label_starts():
    """Addresses that begin a line in the listing = plausible routine entries."""
    out = set()
    pat = re.compile(r'^([0-9a-f]{4}):', re.I)
    for line in open(LISTING, encoding='utf-8', errors='replace'):
        m = pat.match(line)
        if m:
            out.add(int(m.group(1), 16))
    return out


def table_length(prg, site, starts):
    """Longest prefix A=0,1,2,... whose target is a ROM line start (the intended table)."""
    n = 0
    while n < 128:
        t = target_at(prg, site, n)
        if t < 0x8000 or t not in starts:
            break
        n += 1
    return n


def sites():
    pat = re.compile(r'^([0-9a-f]{4}): [0-9a-f]{2} [0-9a-f]{2} .*jsr\s+JumpEngine', re.I)
    out = []
    for line in open(LISTING, encoding='utf-8', errors='replace'):
        m = pat.match(line.strip())
        if m:
            out.append(int(m.group(1), 16))
    return out


def target_at(prg, site, a):
    base = (site + 2) & 0xFFFF
    y = (2 * a) & 0xFF
    lo = rom_byte(prg, base + ((y + 1) & 0xFF))
    hi = rom_byte(prg, base + ((y + 2) & 0xFF))
    return lo | (hi << 8)


def is_rom(t):
    return t >= 0x8000


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--wild-only', action='store_true')
    ap.add_argument('--site', type=lambda s: int(s, 0), default=None)
    ap.add_argument('--lengths', action='store_true', help='infer each dispatch table length')
    a = ap.parse_args()

    prg, n = load_rom()
    ss = sites()
    print(f"PRG {n} bytes; {len(ss)} jsr JumpEngine sites\n")

    starts = label_starts()
    if a.lengths:
        print(f"{'site':>6} {'len':>4} {'1st wild A':>10} {'wild target':>11}  index")
        tl = 0
        for site in ss:
            w = [i for i in range(128) if not is_rom(target_at(prg, site, i))]
            L = table_length(prg, site, starts)
            tl += L
            print(f"${site:04X} {L:>4} {w[0] if w else -1:>10} "
                  f"${target_at(prg, site, w[0]) if w else 0:04X}  {INDEX.get(site,'?')}")
        print(f"\nintended dispatch slots total: {tl} of {len(ss)*128}")
        return

    total_wild = 0
    for site in ss:
        if a.site is not None and site != a.site:
            continue
        w = [i for i in range(128) if not is_rom(target_at(prg, site, i))]
        total_wild += len(w)
        print(f"${site:04X}  idx={INDEX.get(site, '?')}")
        if w:
            print(f"   wild A values ({len(w)}/128): "
                  + ', '.join(f"{i}->${target_at(prg, site, i):04X}" for i in w[:12])
                  + (' ...' if len(w) > 12 else ''))
            print(f"   smallest wild A = {w[0]} -> ${target_at(prg, site, w[0]):04X}"
                  f"   (table before it: A=0..{w[0]-1})")
        else:
            print("   no wild A in 0..127 (every read lands in ROM)")
        if not a.wild_only:
            inband = [i for i in range(128) if is_rom(target_at(prg, site, i))]
            print("   ROM targets: " + ', '.join(
                f"{i}:${target_at(prg, site, i):04X}" for i in inband[:10])
                + (' ...' if len(inband) > 10 else ''))
        print()
    print(f"wild (non-ROM) dispatch slots over all sites: {total_wild}")


if __name__ == '__main__':
    main()
