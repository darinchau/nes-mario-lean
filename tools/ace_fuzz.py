"""Differential CPU fuzzing: synthetic NROM ROMs, Lean model vs cynes.

Gate G3 of the ACE-groundwork task (notes/37-ace-groundwork.md):

  * >= 200 random ROMs x >= 60 frames, per-frame 2 KiB RAM identical Lean vs cynes;
  * every one of the 256 opcodes executed at least once across the corpus (opcode coverage
    comes from the Lean side, `nesmario cover`, whose decode table is verified byte-identical
    to cynes' by `tools/ace_opcodes.py --check`, so a coverage hit in Lean is the same opcode
    cynes executed -- and RAM matches on every frame of the same run);
  * the 12 JAM opcodes in their own small ROMs: both machines must freeze (cynes
    `has_crashed`, Lean `frozen`) and stay RAM-identical afterwards.

Three ROM families are generated (all 32 KiB PRG / 8 KiB CHR, vertical mirroring, NROM):

``coverage``  A straight-line program that executes one *designed* unit per opcode: the unit is
              the opcode plus exactly the operand bytes its addressing mode consumes, with
              operands chosen so control flow continues at the next unit (branches offset 0,
              `JMP`/`JSR`/`RTS`/`RTI` patched to real targets, indirect pointers set up
              beforehand). Every unit is followed by stores of A/X/Y/P to $10-$13, so register
              divergences become RAM divergences. This is what guarantees opcode coverage.

``chaos``     Raw pseudo-random bytes in a `JMP`-backed block, so misaligned decoding, weird
              control flow, stack games and RAM execution all happen. This is what finds bugs.

``jam``       Startup then one JAM opcode; checks the freeze semantics.

Usage:
  python tools/ace_fuzz.py [--roms 200] [--frames 60] [--seed 1234]
  python tools/ace_fuzz.py --coverage-only      # just the designed-coverage corpus
  python tools/ace_fuzz.py --model gen          # generated model (`gentool cover`) instead of
                                                # the cycle-exact one (`nesmario cover`)
Output: .cache/fuzz/report.txt (and a per-opcode coverage table on stdout).
"""
import argparse
import os
import subprocess
import sys
import zipfile  # noqa: F401  (unused, kept out of the way)

import numpy as np

sys.path.insert(0, os.path.dirname(__file__))
import cynes                                              # noqa: E402
from ace_opcodes import cynes_table                       # noqa: E402

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
CACHE = os.path.join(ROOT, '.cache', 'fuzz')
EXE = os.path.join(ROOT, '.lake', 'build', 'bin', 'nesmario')
GEN_EXE = os.path.join(ROOT, '.lake', 'build', 'bin', 'gentool.exe')
# `exact` = cycle-exact Lean model (`nesmario cover`), `gen` = code-generated model
# (`gentool cover`, NesMario/Gen). Set from `--model` in `main()`.
MODEL = 'exact'

MODE_SIZE = {'imp': 1, 'acc': 1, 'imm': 2, 'zpr': 2, 'zpw': 2, 'zxr': 2, 'zxw': 2, 'zyr': 2,
             'zyw': 2, 'ixr': 2, 'ixw': 2, 'iyr': 2, 'iyw': 2, 'iym': 2, 'rel': 2, 'abr': 3,
             'abw': 3, 'axr': 3, 'axw': 3, 'axm': 3, 'aym': 3, 'ayr': 3, 'ayw': 3, 'ind': 3}

JAM = [0x02, 0x12, 0x22, 0x32, 0x42, 0x52, 0x62, 0x72, 0x92, 0xB2, 0xD2, 0xF2]

MODE, OP = {}, {}
for _opc, _mn, _md in cynes_table():
    OP[_opc], MODE[_opc] = _mn, _md

# Handled with a crafted stack/pointer in the coverage ROM instead of inline operands.
CFLOW = {0x00, 0x20, 0x40, 0x4C, 0x60, 0x6C}

# --- PRG layout (offsets into the 32 KiB PRG image; the ROM is mapped at $8000) -----------
NMI_OFF, IRQ_OFF, RTS_OFF, CODE_OFF = 0x100, 0x120, 0x140, 0x200
SCRATCH = 0x30      # 2 bytes, indirect-JMP pointer
ZPTR = 0x40         # 2 bytes, (zp,X)/(zp),Y pointer base
SAFE_ZP = 0x50      # target for the indirect pointer


def build_rom(prg):
    assert len(prg) == 0x8000, len(prg)
    rom = bytearray(b'NES\x1a' + bytes([2, 1, 0x01, 0x00]) + bytes(8))
    rom += prg
    rom += bytes(0x2000)        # CHR: zeros (rendering is off, only CPU state is compared)
    return bytes(rom)


def vectors(prg):
    """NMI / reset / IRQ vectors at the top of PRG."""
    def put(addr, val):
        o = addr - 0x8000
        prg[o] = val & 0xFF
        prg[o + 1] = val >> 8
    put(0xFFFA, 0x8000 + NMI_OFF)
    put(0xFFFC, 0x8000)                 # reset -> startup
    put(0xFFFE, 0x8000 + IRQ_OFF)


def startup(prg, entry):
    """Deterministic machine set-up, then `JMP entry`."""
    code = bytes([
        0x78,                    # SEI
        0xD8,                    # CLD
        0xA2, 0xFF, 0x9A,        # LDX #$FF / TXS
        0xA9, 0x80, 0x8D, 0x00, 0x20,   # LDA #$80 / STA $2000   (NMI on)
        0xA9, 0x00, 0x8D, 0x01, 0x20,   # LDA #$00 / STA $2001   (rendering off)
        0xA9, 0x40, 0x8D, 0x17, 0x40,   # LDA #$40 / STA $4017   (inhibit the frame IRQ:
                                        #  cynes' APU frame IRQ is modelled by neither side)
        0xA9, 0x01, 0x8D, 0x16, 0x40,   # LDA #$01 / STA $4016   (latch controller 1)
        0xA9, 0x00, 0x8D, 0x16, 0x40,   # LDA #$00 / STA $4016
        0xA9, 0xCC,              # LDA #$CC
        0xA2, 0xDD,              # LDX #$DD
        0xA0, 0xEE,              # LDY #$EE
        0x4C, entry & 0xFF, entry >> 8,
    ])
    prg[0:len(code)] = code


def nmi_handler(prg):
    h = bytes([
        0x48, 0x8A, 0x48, 0x98, 0x48,            # PHA TXA PHA TYA PHA
        0xAD, 0x02, 0x20,                        # LDA $2002   (ack vblank / reset latch)
        0xE6, 0x14,                              # INC $14     (NMI counter, RAM-visible)
        0x68, 0xA8, 0x68, 0xAA, 0x68,            # PLA TAY PLA TAX PLA
        0x40,                                    # RTI
    ])
    prg[NMI_OFF:NMI_OFF + len(h)] = h
    irq = bytes([0xE6, 0x15, 0x40])              # INC $15 ; RTI   (BRK / IRQ landing pad)
    prg[IRQ_OFF:IRQ_OFF + len(irq)] = irq
    prg[RTS_OFF] = 0x60                          # RTS stub used as the JSR target


def dump_block():
    """Store A/X/Y/P to $10-$13 so register state is visible in the compared RAM."""
    return bytes([0x85, 0x10,   # STA $10
                  0x86, 0x11,   # STX $11
                  0x84, 0x12,   # STY $12
                  0x08, 0x68,   # PHP / PLA
                  0x85, 0x13])  # STA $13


DUMP_LEN = len(dump_block())


def unit_setup(opc, target):
    """Bytes emitted before the opcode so that control flow continues at `target`."""
    lo, hi = target & 0xFF, (target >> 8) & 0xFF
    if opc == 0x60:              # RTS: push (target-1), it pops and adds 1
        lo, hi = (target - 1) & 0xFF, ((target - 1) >> 8) & 0xFF
        return bytes([0xA9, hi, 0x48, 0xA9, lo, 0x48])
    if opc == 0x40:              # RTI: stack = ... hi, lo, P(top)
        return bytes([0xA9, hi, 0x48, 0xA9, lo, 0x48, 0x08])
    if opc == 0x6C:              # JMP (indirect): point the pointer at target
        return bytes([0xA9, lo, 0x85, SCRATCH, 0xA9, hi, 0x85, SCRATCH + 1])
    m = MODE[opc]
    if m in ('ixr', 'ixw'):      # X=0 so the pointer address is exactly ZPTR
        return bytes([0xA2, 0x00, 0xA9, SAFE_ZP & 0xFF, 0x85, ZPTR,
                      0xA9, SAFE_ZP >> 8, 0x85, ZPTR + 1])
    if m in ('iyr', 'iyw', 'iym'):
        return bytes([0xA9, SAFE_ZP & 0xFF, 0x85, ZPTR, 0xA9, SAFE_ZP >> 8, 0x85, ZPTR + 1])
    return b''


def opcode_bytes(opc, target):
    """The opcode plus exactly the operand bytes its addressing mode consumes."""
    m = MODE[opc]
    n = MODE_SIZE[m] - 1
    if opc == 0x00:
        n = 1                    # BRK consumes a signature byte (`op_brk` does pc++)
    if opc == 0x4C:
        return bytes([opc, target & 0xFF, target >> 8])
    if opc == 0x6C:              # operand is the pointer address (SCRATCH), not the target
        return bytes([opc, SCRATCH, 0x00])
    if opc == 0x20:
        return bytes([opc, (0x8000 + RTS_OFF) & 0xFF, (0x8000 + RTS_OFF) >> 8])
    if m == 'rel':
        return bytes([opc, 0x00])     # offset 0: taken or not, we land on the next unit
    if n == 0:
        return bytes([opc])
    if n == 1:
        zp = ZPTR if m in ('ixr', 'ixw', 'iyr', 'iyw', 'iym') else 0x10
        return bytes([opc, zp])
    return bytes([opc, 0x10, 0x00])   # absolute forms: high byte 0 -> $00xx (zero page)


def gen_coverage_rom(seed, ops=None):
    """A ROM that executes one designed unit per (non-JAM) opcode, then halts."""
    if ops is None:
        rng = np.random.default_rng(seed)
        ops = [o for o in range(256) if o not in JAM]
        rng.shuffle(ops)
    ops = list(ops)
    # Pass 1: lengths (setup length is value-independent, so layout is deterministic).
    lens = []
    for o in ops:
        lens.append(len(unit_setup(o, 0)) + len(opcode_bytes(o, 0)) + DUMP_LEN)
    addrs, a = [], 0x8000 + CODE_OFF
    for L in lens:
        addrs.append(a)
        a += L
    halt = a
    # Pass 2: emit, now that every unit's "next instruction" address is known.
    prg = bytearray(b'\xEA' * 0x8000)
    blob = bytearray()
    for k, o in enumerate(ops):
        target = addrs[k] + len(unit_setup(o, 0)) + len(opcode_bytes(o, 0))
        blob += unit_setup(o, target)
        blob += opcode_bytes(o, target)
        assert len(blob) == (addrs[k] - 0x8000 - CODE_OFF + len(unit_setup(o, 0))
                             + len(opcode_bytes(o, target))), (hex(o), k)
        blob += dump_block()
    blob += bytes([0x4C, halt & 0xFF, halt >> 8])       # halt: JMP halt
    prg[CODE_OFF:CODE_OFF + len(blob)] = blob
    startup(prg, 0x8000 + CODE_OFF)
    nmi_handler(prg)
    vectors(prg)
    return build_rom(prg), ops


MARK_LEN = 10


def progress_marker(k):
    """`LDA #hi / STA $0181 / LDA #lo / STA $0180`: index of the unit that just retired.

    Stored in the middle of the stack page ($0180, never reached by the ~8 pushes a unit makes) so
    that a unit's random zero-page writes cannot clobber it.

    Both machines agree on RAM, so this locates an aborting/diverging unit exactly.
    """
    return bytes([0xA9, (k >> 8) & 0xFF, 0x8D, 0x81, 0x01, 0xA9, k & 0xFF, 0x8D, 0x80, 0x01])


def valued_unit(opc, target, rng):
    """Bytes for one opcode executed on *random data*, with control flow kept linear.

    Unlike `gen_coverage_rom` (fixed A/X/Y and fixed operands) this randomises the register file
    before every unit and every operand byte, so data-dependent semantics of the unofficial
    opcodes (``ANE``/``LXA``/``ARR``, ``SHA``/``SHX``/``SHY``/``TAS``, ``LAS``/``LAR``, decimal-mode
    ``ADC``/``SBC``, ...) are exercised on many different inputs. Effective addresses are pinned
    into `$0000-$07FF` (RAM) so a unit cannot poke PPU/APU registers or trigger OAM DMA; the
    wild/escaping behaviour of those buses is covered by the `chaos` family instead.
    """
    m = MODE[opc]
    # `LDX #$FF / TXS` first: `TXS` (0x9A) appears in the corpus itself and would otherwise leave
    # the stack pointer random, which breaks every later JSR/RTS/RTI/BRK unit.
    regs = bytes([0xA2, 0xFF, 0x9A,
                  0xA9, int(rng.integers(0, 256)),          # LDA #imm
                  0xA2, int(rng.integers(0, 256)),          # LDX #imm
                  0xA0, int(rng.integers(0, 256))])         # LDY #imm
    ram = lambda: int(rng.integers(0x200, 0x800))            # noqa: E731  ($0200-$07FF)
    if opc == 0x60:                                          # RTS: push (target-1), it pops + 1
        t = target - 1
        return regs + bytes([0xA9, (t >> 8) & 0xFF, 0x48, 0xA9, t & 0xFF, 0x48]), bytes([opc])
    if opc == 0x40:                                          # RTI: stack = ... hi, lo, P(top)
        return regs + bytes([0xA9, (target >> 8) & 0xFF, 0x48, 0xA9, target & 0xFF, 0x48, 0x08]),             bytes([opc])
    if opc == 0x4C:
        return regs, bytes([opc, target & 0xFF, target >> 8])
    if opc == 0x6C:                                          # pointer value *is* the jump target
        a = target
        return regs + bytes([0xA9, a & 0xFF, 0x85, SCRATCH, 0xA9, a >> 8, 0x85, SCRATCH + 1]), \
            bytes([opc, SCRATCH, 0x00])
    if opc == 0x20:
        return regs, bytes([opc, (0x8000 + RTS_OFF) & 0xFF, (0x8000 + RTS_OFF) >> 8])
    if m == 'rel':
        return regs, bytes([opc, 0x00])                      # offset 0: flow stays linear
    if opc == 0x00:
        return regs, bytes([opc, int(rng.integers(0, 256))])  # BRK + random signature byte
    if m == 'imm':
        return regs, bytes([opc, int(rng.integers(0, 256))])
    if m in ('zpr', 'zpw', 'zxr', 'zxw', 'zyr', 'zyw'):
        return regs, bytes([opc, ram() & 0xFF])
    if m in ('abr', 'abw', 'axr', 'axw', 'axm', 'ayr', 'ayw', 'aym'):
        return regs, bytes([opc, ram() & 0xFF, (ram() >> 8) & 0x07])
    if m in ('ixr', 'ixw'):
        # X=0 so the pointer address is exactly ZPTR; the pointer value points into RAM.
        a = ram()
        return regs[:-2] + bytes([0xA2, 0x00, 0xA9, a & 0xFF, 0x85, ZPTR,
                                  0xA9, a >> 8, 0x85, ZPTR + 1]), bytes([opc, ZPTR])
    if m in ('iyr', 'iyw', 'iym'):
        a = ram()
        return regs + bytes([0xA9, a & 0xFF, 0x85, ZPTR, 0xA9, a >> 8, 0x85, ZPTR + 1]), \
            bytes([opc, ZPTR])
    return regs, bytes([opc])                                # imp / acc


def gen_valued_rom(seed, reps=3, ops=None):
    """`reps` random-data units per (non-JAM) opcode, straight-line, then halt."""
    rng = np.random.default_rng(seed)
    if ops is None:
        ops = [o for o in range(256) if o not in JAM]
    units = [o for o in ops for _ in range(reps)]
    rng.shuffle(units)
    # Pass 1: layout (lengths do not depend on the random values, only on mode/opcode).
    lens = [len(valued_unit(o, 0, np.random.default_rng(0))[0])
            + len(valued_unit(o, 0, np.random.default_rng(0))[1]) + DUMP_LEN + MARK_LEN for o in units]
    addrs, a = [], 0x8000 + CODE_OFF
    for L in lens:
        addrs.append(a)
        a += L
    halt = a
    prg = bytearray(b'\xEA' * 0x8000)
    blob = bytearray()
    starts = []
    for k, o in enumerate(units):
        starts.append(0x8000 + CODE_OFF + len(blob))
        setup, code = valued_unit(o, addrs[k] + lens[k] - DUMP_LEN - MARK_LEN, rng)
        assert len(setup) + len(code) == lens[k] - DUMP_LEN - MARK_LEN, (hex(o), k)
        blob += setup + code + dump_block() + progress_marker(k)
    assert 0x8000 + CODE_OFF + len(blob) < 0xFFFA, 0x8000 + CODE_OFF + len(blob)
    blob += bytes([0x4C, halt & 0xFF, halt >> 8])
    prg[CODE_OFF:CODE_OFF + len(blob)] = blob
    startup(prg, 0x8000 + CODE_OFF)
    nmi_handler(prg)
    vectors(prg)
    return build_rom(prg), units, starts


RAM_MODES = ('imp', 'acc', 'imm', 'zpr', 'zpw', 'zxr', 'zxw', 'zyr', 'zyw', 'rel')


def gen_chaos_rom(seed, block=200, ram_only=True, halt=True):
    """Raw random bytes in a JMP-backed block: misaligned decode / wild control flow.

    `ram_only=True` restricts the pool to opcodes whose addressing mode stays inside RAM (no
    absolute/indirect forms), so the program cannot poke `$2000-$401F` (PPU/APU/joypad/OAM-DMA
    registers) while still decoding wildly.  `halt=True` ends the block with a self-JMP so the
    random stream is the *whole* program; `halt=False` lets execution fall through into the
    0xEA fill and wrap around, which is covered more directly by `gen_wild_rom`.
    """
    rng = np.random.default_rng(seed)
    pool = np.array([o for o in range(256) if o not in JAM
                     and (not ram_only or MODE[o] in RAM_MODES)], dtype=np.uint8)
    prg = bytearray(b'\xEA' * 0x8000)
    body = bytes(rng.choice(pool, size=block).astype(np.uint8))
    blob = bytearray(body)
    blob += dump_block()
    start = 0x8000 + CODE_OFF
    loop = start + (len(blob) if halt else 0)
    blob += bytes([0x4C, loop & 0xFF, loop >> 8])
    prg[CODE_OFF:CODE_OFF + len(blob)] = blob
    startup(prg, start)
    nmi_handler(prg)
    vectors(prg)
    return build_rom(prg)


def gen_wild_rom(seed, base=0x0300, nbytes=200):
    """Write random bytes into RAM, then `JMP` into them: execution from RAM (open-bus/ACE style).

    The CPU-side of this (opcode fetch from RAM, stack games, BRK/JAM chains) must match cynes
    exactly; escapees into `$2000-$401F` are what the remaining PPU-model difference affects.
    """
    rng = np.random.default_rng(seed)
    prg = bytearray(b'\xEA' * 0x8000)
    body = bytearray()
    for i in range(nbytes):
        body += bytes([0xA9, int(rng.integers(0, 256)), 0x8D,
                       (base + i) & 0xFF, (base + i) >> 8])
    body += bytes([0x4C, base & 0xFF, base >> 8])
    prg[CODE_OFF:CODE_OFF + len(body)] = body
    startup(prg, 0x8000 + CODE_OFF)
    nmi_handler(prg)
    vectors(prg)
    return build_rom(prg)


def gen_jam_rom(opc):
    prg = bytearray(b'\xEA' * 0x8000)
    blob = bytearray([0xEA, 0xEA, opc]) + bytearray(b'\xEA' * 16)
    prg[CODE_OFF:CODE_OFF + len(blob)] = blob
    startup(prg, 0x8000 + CODE_OFF)
    nmi_handler(prg)
    vectors(prg)
    return build_rom(prg)


# --- runners -----------------------------------------------------------------------------

def cynes_run(rom_bytes, pads, path):
    """-> (ram per frame, boot-frame frozen, frozen at end of the run).

    `nes.has_crashed` is *not* used: the wrapper latches it (`_crashed |= _nes.step(...)`,
    `src/wrapper.cpp:41`) from the very first `step`, so a ROM whose boot frame executes a JAM
    (any ROM that runs from uninitialised RAM, e.g. the `wild` family) reports `has_crashed` for
    the rest of the run even though `nes.reset()` unfroze the CPU. The CPU's `_frozen` flag is in
    the save state (`0 frozen`, see tools/replay.py), so it is read from there instead: once for
    the boot frame (before the reset) and once at the end of the run.
    """
    open(path, 'wb').write(rom_bytes)
    nes = cynes.NES(path)
    st = nes.save()
    st[24] = 0                      # deterministic boot (see tools/replay.py::boot)
    nes.load(st)
    nes.step(1)
    boot_crashed = bool(bytes(nes.save())[0])
    nes.reset()
    out = np.zeros((len(pads), 0x800), dtype=np.uint8)
    for i, p in enumerate(pads):
        nes.controller = int(p)
        nes.step()
        out[i] = [nes[a] for a in range(0x800)]
    return out, boot_crashed, bool(bytes(nes.save())[0])


def lean_run(rom_path, pads_path, out_path, model=None):
    pads = open(pads_path, 'rb').read()
    model = MODEL if model is None else model
    exe = [EXE, 'cover'] if model == 'exact' else [GEN_EXE, 'cover']
    r = subprocess.run(exe + [rom_path, pads_path, out_path],
                       capture_output=True, text=True)
    if r.returncode != 0:
        return None, None, (r.stdout + r.stderr).strip(), None
    hits = np.zeros(256, dtype=np.int64)
    crashed = None
    boot_crashed = None
    for line in r.stdout.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[0].isdigit():
            hits[int(parts[0])] = int(parts[1])
        elif parts[:1] == ['crashed']:
            crashed = parts[1] == '1'
        elif parts[:1] == ['bootcrashed']:
            boot_crashed = parts[1] == '1'
    ram = np.frombuffer(open(out_path, 'rb').read(), dtype=np.uint8).reshape(-1, 0x800)
    return ram, hits, crashed, boot_crashed


def compare(lean, cynes_ram, nframes):
    for i in range(min(len(lean), len(cynes_ram), nframes)):
        d = np.nonzero(lean[i] != cynes_ram[i])[0]
        if len(d):
            return i, d
    return None, None


def last_marker(ram):
    """Index of the last unit that retired (see `progress_marker`)."""
    return int(ram[0x180]) | int(ram[0x181]) << 8


def main():
    global MODEL
    ap = argparse.ArgumentParser()
    ap.add_argument('--roms', type=int, default=200)
    ap.add_argument('--frames', type=int, default=60)
    ap.add_argument('--seed', type=int, default=1234)
    ap.add_argument('--coverage-only', action='store_true')
    ap.add_argument('--valued', type=int, default=10, help='number of `valued` ROMs in the corpus')
    ap.add_argument('--wild', type=int, default=20, help='number of `wild` (RAM-execution) ROMs')
    ap.add_argument('--model', choices=('exact', 'gen'), default='exact',
                    help='which Lean model to compare against cynes: the cycle-exact one '
                         '(`nesmario cover`) or the code-generated one (`gentool cover`)')
    a = ap.parse_args()
    MODEL = a.model
    os.makedirs(CACHE, exist_ok=True)
    rng = np.random.default_rng(a.seed + 7)

    # Corpus, split by whether the program can leave the CPU/ROM domain:
    #   GATE families (control flow stays inside the ROM, so a divergence is attributable to
    #   opcode semantics and bus sequence rather than to the PPU model):
    #     cov   -- one fixed-value unit per opcode (A=$CC X=$DD Y=$EE, operand $00xx)
    #     val   -- one random-value unit per opcode, `--valued` ROMs
    #     chaos -- random opcode stream, RAM-only addressing modes, self-JMP halt
    #   DIAGNOSTIC family (execution from RAM, as ACE routes require):
    #     wild  -- random bytes written into RAM, then JMP into them
    # `wild` is reported separately: a wild program can decode a store to $2000-$401F, where the
    # Lean PPU model still differs from cynes (tools/ace_io_probe.py, notes/37 §5).
    n_cov = 2
    n_val = 0 if a.coverage_only else a.valued
    n_wild = 0 if a.coverage_only else a.wild
    n_chaos = 0 if a.coverage_only else max(0, a.roms - n_cov - n_val)
    runs = []
    for k in range(n_cov):
        rom, ops = gen_coverage_rom(a.seed + k)
        runs.append((f'cov{k}', rom))
    for k in range(n_val):
        rom, ops, _ = gen_valued_rom(a.seed + 50 + k)
        runs.append((f'val{k}', rom))
    for k in range(n_chaos):
        runs.append((f'chaos{k}', gen_chaos_rom(a.seed + 100 + k, ram_only=True, halt=True)))
    wild_runs = [(f'wild{k}', gen_wild_rom(a.seed + 300 + k)) for k in range(n_wild)]

    total_hits = np.zeros(256, dtype=np.int64)
    failures = []
    wild_failures = []
    markers = {}
    print(f'corpus: {len(runs)} gate ROMs + {len(wild_runs)} wild ROMs x {a.frames} frames '
          f'(model={MODEL})', flush=True)
    for k, (name, rom) in enumerate(runs + wild_runs):
        is_wild = name.startswith('wild')
        rp = os.path.join(CACHE, f'{name}.nes')
        pp = os.path.join(CACHE, f'{name}.pads')
        lp = os.path.join(CACHE, f'{name}.{MODEL}.ram')
        pads = rng.integers(0, 256, size=a.frames, dtype=np.uint8).tobytes()
        open(pp, 'wb').write(pads)
        open(rp, 'wb').write(rom)
        lean, hits, crashed, boot_crashed = lean_run(rp, pp, lp)
        if lean is None:
            tgt = wild_failures if is_wild else failures
            tgt.append((name, 'lean', crashed))
            print(f'{name}: LEAN FAILURE {crashed}', flush=True)
            continue
        ref, ref_boot_crashed, ref_crashed = cynes_run(rom, pads, rp)
        total_hits += hits
        if name.startswith('val'):
            # Marker in every frame on both sides: the unit that retired last, per frame.
            lm = [last_marker(lean[i]) for i in range(len(lean))]
            rm = [last_marker(ref[i]) for i in range(len(ref))]
            markers[name] = lm[-1]
            if lm != rm:
                failures.append((name, 'marker', [(i, lm[i], rm[i]) for i in range(len(lm))
                                                 if lm[i] != rm[i]][:4]))
                print(f'{name}: MARKER MISMATCH {failures[-1][2]}', flush=True)
        if boot_crashed != ref_boot_crashed:
            tgt = wild_failures if is_wild else failures
            tgt.append((name, 'boot freeze', f'lean={boot_crashed} cynes={ref_boot_crashed}'))
            print(f'{name}: BOOT FREEZE MISMATCH lean={boot_crashed} '
                  f'cynes={ref_boot_crashed}', flush=True)
        frame, diff = compare(lean, ref, a.frames)
        if frame is not None:
            det = [(hex(x), int(lean[frame][x]), int(ref[frame][x])) for x in diff[:8]]
            if is_wild:
                wild_failures.append((name, f'ram frame {frame}', det))
                print(f'{name}: RAM DIFF frame {frame}: {det}', flush=True)
            else:
                failures.append((name, f'ram frame {frame}', det))
                print(f'{name}: RAM DIFF frame {frame}: {det}', flush=True)
        elif crashed != ref_crashed:
            tgt = wild_failures if is_wild else failures
            tgt.append((name, 'freeze', f'lean={crashed} cynes={ref_crashed}'))
            print(f'{name}: FREEZE MISMATCH lean={crashed} cynes={ref_crashed}', flush=True)
        if (k + 1) % 20 == 0:
            print(f'  {k + 1}/{len(runs) + len(wild_runs)} ROMs done, {len(failures)} failures',
                  flush=True)

    # JAM ROMs: both machines must freeze at the same frame and stay identical.
    jam_results = []
    for opc in JAM:
        name = f'jam{opc:02x}'
        rom = gen_jam_rom(opc)
        rp = os.path.join(CACHE, f'{name}.nes')
        pp = os.path.join(CACHE, f'{name}.pads')
        lp = os.path.join(CACHE, f'{name}.{MODEL}.ram')
        pads = bytes(10)
        open(pp, 'wb').write(pads)
        open(rp, 'wb').write(rom)
        lean, hits, crashed, _ = lean_run(rp, pp, lp)
        ref, _, ref_crashed = cynes_run(rom, pads, rp)
        ok = lean is not None and crashed == ref_crashed == True            # noqa: E712
        frame, diff = compare(lean, ref, 10) if lean is not None else (None, None)
        jam_results.append((opc, crashed, ref_crashed, frame))
        if not ok or frame is not None:
            failures.append((name, 'jam', f'lean={crashed} cynes={ref_crashed} ramframe={frame}'))
        print(f'JAM ${opc:02X}: lean frozen={crashed} cynes crashed={ref_crashed} '
              f'ram_diff_frame={frame}', flush=True)

    # Coverage report. The 12 JAM opcodes are deliberately absent from the normal streams (they
    # kill the machine); they are exercised by their own ROMs above, where the gate is "both
    # machines freeze and stay RAM-identical", and are counted as covered when that holds.
    jam_ok = all(j[1] is True and j[2] is True and j[3] is None for j in jam_results)
    covered = [o for o in range(256) if total_hits[o] > 0 or (o in JAM and jam_ok)]
    missing = [o for o in range(256) if o not in covered]
    print(f'\nopcode coverage: {len(covered)}/256 executed '
          f'({len([o for o in range(256) if total_hits[o] > 0])} in normal streams + '
          f'{len(JAM)} JAM in dedicated ROMs, jam_ok={jam_ok})')
    print('missing:', ' '.join(f'{o:02X}' for o in missing) or '(none)')
    print('coverage table (opcode: count):')
    for row in range(32):
        print(' '.join(f'{o:02X}:{total_hits[o]:>7d}' for o in range(row * 8, row * 8 + 8)))

    with open(os.path.join(CACHE, f'report_{MODEL}.txt'), 'w', encoding='utf-8') as f:
        f.write(f'model {MODEL}\n')
        f.write(f'gate corpus {len(runs)} ROMs x {a.frames} frames, seed {a.seed}\n')
        f.write(f'gate failures: {len(failures)}\n')
        for fl in failures:
            f.write(f'  {fl}\n')
        f.write(f'wild corpus {len(wild_runs)} ROMs x {a.frames} frames\n')
        f.write(f'wild failures: {len(wild_failures)}\n')
        for fl in wild_failures:
            f.write(f'  {fl}\n')
        f.write(f'covered {len(covered)}/256, missing {missing}\n')
        for o in range(256):
            f.write(f'{o:02X} {OP[o]}/{MODE[o]} {total_hits[o]}\n')
        for j in jam_results:
            f.write(f'jam {j}\n')
    print(f'\nwild (RAM execution) corpus: {len(wild_runs) - len(wild_failures)}/{len(wild_runs)} '
          f'RAM-identical')
    print(f'{"PASS" if not failures and not missing else "FAIL"}: '
          f'{len(failures)} gate failures ({len(runs)} ROMs), {len(missing)} opcodes uncovered; '
          f'report in {os.path.join(CACHE, f"report_{MODEL}.txt")}')
    return 0 if not failures and not missing else 1


if __name__ == '__main__':
    sys.exit(main())


def gen_probe_rom(code):
    """Startup (`F.gen_probe_rom`), then arbitrary hand-written code at $8200."""
    prg = bytearray(b'\xEA' * 0x8000)
    prg[CODE_OFF:CODE_OFF + len(code)] = code
    startup(prg, 0x8000 + CODE_OFF)
    nmi_handler(prg)
    vectors(prg)
    return build_rom(prg)
