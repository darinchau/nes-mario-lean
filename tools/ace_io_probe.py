"""Targeted probe: which CPU-bus target makes the Lean model diverge from cynes?

The `chaos` family of `tools/ace_fuzz.py` diverges from cynes only when the random program is
allowed to use absolute addressing (i.e. can reach `$2000-$401F`); with the opcode pool
restricted to RAM-only addressing modes it agrees on every frame. This script narrows the
subspace down: one ROM per register target, everything else identical.

Each ROM: the standard deterministic startup, then a loop that repeatedly writes/reads one
address, with the NMI handler bumping RAM `$14` so interrupt delivery is visible in the
compared RAM.

Usage: python tools/ace_io_probe.py [--frames 10]
Output: one line per probe: address, write value pattern, Lean-vs-cynes verdict.
"""
import argparse
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(__file__))
import ace_fuzz as F                                        # noqa: E402

# (label, opcode, address) -- A is loaded with a rotating value first.
PROBES = [
    ('STA $2000 (PPUCTRL)',        0x8D, 0x2000),
    ('STA $2001 (PPUMASK)',        0x8D, 0x2001),
    ('STA $2003 (OAMADDR)',        0x8D, 0x2003),
    ('STA $2004 (OAMDATA)',        0x8D, 0x2004),
    ('STA $2005 (PPUSCROLL)',      0x8D, 0x2005),
    ('STA $2006 (PPUADDR)',        0x8D, 0x2006),
    ('STA $2007 (PPUDATA)',        0x8D, 0x2007),
    ('LDA $2002 (PPUSTATUS)',      0xAD, 0x2002),
    ('STA $4014 (OAM DMA)',        0x8D, 0x4014),
    ('STA $4015 (APUSTATUS)',      0x8D, 0x4015),
    ('STA $4000 (APU pulse 1)',    0x8D, 0x4000),
    ('STA $4017 (frame counter)',  0x8D, 0x4017),
    ('LDA $4016 (joypad 1)',       0xAD, 0x4016),
    ('STA $6000 (PRG-RAM hole)',   0x8D, 0x6000),
    ('LDA $8000 (PRG read)',       0xAD, 0x8000),
    ('STA $8000 (PRG write)',      0x8D, 0x8000),
]


def probe_rom(opc, addr, values):
    """startup; then a loop of `LDA #v; STA/LDA addr`; halts by jumping back."""
    prg = bytearray(b'\xEA' * 0x8000)
    body = bytearray()
    for v in values:
        body += bytes([0xA9, v, opc, addr & 0xFF, addr >> 8])
    loop = 0x8000 + F.CODE_OFF
    body += bytes([0x4C, loop & 0xFF, loop >> 8])
    prg[F.CODE_OFF:F.CODE_OFF + len(body)] = body
    F.startup(prg, loop)
    F.nmi_handler(prg)
    F.vectors(prg)
    return F.build_rom(prg)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--frames', type=int, default=10)
    a = ap.parse_args()
    os.makedirs(F.CACHE, exist_ok=True)
    pads = bytes([0] * a.frames)
    values = [0x00, 0x01, 0x02, 0x08, 0x10, 0x20, 0x40, 0x80]
    rp = os.path.join(F.CACHE, 'io.nes')
    pp = os.path.join(F.CACHE, 'io.pads')
    open(pp, 'wb').write(pads)
    for label, opc, addr in PROBES:
        rom = probe_rom(opc, addr, values * 6)
        open(rp, 'wb').write(rom)
        ref, _, _ = F.cynes_run(rom, pads, os.path.join(F.CACHE, 'io_cy.nes'))
        lean, _, _, _ = F.lean_run(rp, pp, os.path.join(F.CACHE, 'io.ram'))
        if lean is None:
            print(f'{label:28s} LEAN FAULT')
            continue
        fr, d = F.compare(lean, ref, a.frames)
        if fr is None:
            print(f'{label:28s} identical ({a.frames} frames)')
        else:
            print(f'{label:28s} DIVERGES frame {fr}: {len(d)} bytes, first ${d[0]:03X} '
                  f'lean={lean[fr][d[0]]:02X} cynes={ref[fr][d[0]]:02X}')


if __name__ == '__main__':
    main()
