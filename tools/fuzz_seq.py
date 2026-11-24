"""Instruction-level differential fuzzer: Lean vs cynes, straight-line sequences with snapshots.

`ace_fuzz.py` compares only *frame-boundary* RAM, so a divergence tells you "somewhere in frame N".
This tool makes the CPU dump `{A,X,Y,P,SP}` after **every** instruction of a random straight-line
sequence into RAM, so the first differing snapshot names the guilty instruction exactly.

Snapshot dump (balanced stack, no CPU-visible side effects other than the 5 bytes written):

    PHP PHA TXA PHA TYA PHA      ; stack top->bottom: Y X A P
    TSX                          ; X = SP
    LDA $01,X -> dst+2           ; Y
    LDA $02,X -> dst+1           ; X
    LDA $03,X -> dst+0           ; A
    LDA $04,X -> dst+3           ; P
    STX dst+4                    ; SP+4 (i.e. SP before the 4 pushes)
    PLA TAY PLA TAX PLA PLP      ; restore Y X A P and SP

Registers are re-seeded from a table before each instruction (`LDA #a / LDX #x / LDY #y /
LDA #p / PHA / PLP`), so a clobbering dump cannot influence the *next* test; SP deliberately is
not re-seeded, so stack drift is observable.

    python tools/fuzz_seq.py --roms 10 --units 30 --steps 6 --seed 7
    python tools/fuzz_seq.py --find 3            # dump the sequences of ROM 3's units
"""
import argparse
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ace_fuzz as F

SNAP = 0x0400          # RAM base of the snapshot area
SNAP_BYTES = 5
NO_FUEL = {0x00, 0x20, 0x40, 0x4C, 0x60, 0x6C, 0x7C, 0xDC, 0xFC}   # BRK JSR RTI JMP* RTS/JAM
RAM_MODES = ('imp', 'acc', 'imm', 'zpr', 'zpw', 'zxr', 'zxw', 'zyr', 'zyw')


def pool(modes=RAM_MODES):
    return [o for o in range(256)
            if o not in F.JAM and o not in NO_FUEL and F.MODE[o] in modes]


def insn(opc, rng):
    """opcode + deterministic operand byte, ram-only addressing."""
    n = F.MODE_SIZE[F.MODE[opc]]
    return bytes([opc]) + bytes(int(rng.integers(0, 0x80)) for _ in range(n - 1))


def _dump(dst):
    hi, lo = dst >> 8, dst & 0xFF
    out = bytearray()
    for off, srcoff in ((2, 0x01), (1, 0x02), (0, 0x03), (3, 0x04)):
        out += bytes([0xB5, srcoff, 0x8D, lo, hi])
        lo = (lo + 1) & 0xFF
        if lo == 0:
            hi += 1
    out += bytes([0x8E, (dst + 4) & 0xFF, (dst + 4) >> 8])     # STX dst+4
    out += bytes([0x68, 0xA8, 0x68, 0xAA, 0x68, 0x28])         # PLA TAY PLA TAX PLA PLP
    return bytes(out)


def gen_rom(seed, units=30, steps=6, ops=None):
    rng = np.random.default_rng(seed)
    ops = ops or pool()
    prg = bytearray(b'\xEA' * 0x8000)
    blob = bytearray()
    lens = []
    for u in range(units):
        seq = []
        for s in range(steps):
            a, x, y = (int(rng.integers(0, 256)) for _ in range(3))
            p = int(rng.integers(0, 256)) & 0xCF          # avoid setting B/unused via PLP
            opc = int(ops[int(rng.integers(0, len(ops)))])
            ib = insn(opc, rng)
            seq.append((opc, ib.hex(' ')))
            blob += bytes([0xA9, a, 0xA2, x, 0xA0, y, 0xA9, p, 0x48, 0x28])
            blob += ib
            blob += _dump(SNAP + ((u * steps) + s) * SNAP_BYTES)
        lens.append(seq)
    start = 0x8000 + F.CODE_OFF
    blob += bytes([0x4C, start & 0xFF, start >> 8])
    assert F.CODE_OFF + len(blob) < 0x8000, f'blob too big: {len(blob)}'
    prg[F.CODE_OFF:F.CODE_OFF + len(blob)] = blob
    F.startup(prg, start)
    F.nmi_handler(prg)
    F.vectors(prg)
    return F.build_rom(prg), lens, units, steps


def run_rom(name, rom, frames, cache):
    rp = os.path.join(cache, f'{name}.nes')
    pp = os.path.join(cache, f'{name}.pads')
    lp = os.path.join(cache, f'{name}.ram')
    open(rp, 'wb').write(rom)
    pads = bytes(frames)
    open(pp, 'wb').write(pads)
    lean, _, err, _ = F.lean_run(rp, pp, lp)
    if lean is None:
        return None, None, err
    ref, _, _ = F.cynes_run(rom, pads, rp)
    return lean, ref, None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--roms', type=int, default=10)
    ap.add_argument('--units', type=int, default=30)
    ap.add_argument('--steps', type=int, default=6)
    ap.add_argument('--frames', type=int, default=6)
    ap.add_argument('--seed', type=int, default=7)
    ap.add_argument('--find', type=int, default=-1, help='print unit sequences of ROM k')
    a = ap.parse_args()
    os.makedirs(F.CACHE, exist_ok=True)
    fails = 0
    for k in range(a.roms):
        rom, lens, units, steps = gen_rom(a.seed + k, a.units, a.steps)
        if a.find == k:
            for u, seq in enumerate(lens):
                print(f'{k} u{u}: ' + ' | '.join(f'{op:02x}' for op, _ in seq))
            return
        lean, ref, err = run_rom(f'seq{k}', rom, a.frames, F.CACHE)
        if err:
            print(f'seq{k}: LEAN FAILURE {err}', flush=True)
            fails += 1
            continue
        frame, idx = F.compare(lean, ref, a.frames)
        if frame is None:
            print(f'seq{k}: identical ({units*steps} snapshots)', flush=True)
            continue
        fails += 1
        print(f'seq{k}: DIFF frame {frame} at RAM {[hex(i) for i in idx]}', flush=True)
        for i in idx:
            if SNAP <= i < SNAP + units * steps * SNAP_BYTES:
                u, s, f = (i - SNAP) // (steps * SNAP_BYTES), \
                          ((i - SNAP) % (steps * SNAP_BYTES)) // SNAP_BYTES, \
                          (i - SNAP) % SNAP_BYTES
                fld = ('A', 'X', 'Y', 'P', 'SP')[f]
                print(f'   unit {u} step {s} field {fld}: lean=${lean[frame][i]:02X} '
                      f'cynes=${ref[frame][i]:02X}'
                      + (f'  insn={lens[u][s][1]}' if s < len(lens[u]) else ''))
    print(f'{a.roms - fails}/{a.roms} sequence ROMs identical')


if __name__ == '__main__':
    main()
