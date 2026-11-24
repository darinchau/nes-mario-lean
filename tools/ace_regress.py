"""Regression ROMs for the model-fidelity fixes in notes/41-model-fixes.md.

Each case is a tiny NROM image (`tools/ace_fuzz.py::gen_probe_rom`, i.e. the same startup block the
fuzz corpus uses) plus a Lean-vs-cynes frame-by-frame RAM diff. A case fails if any compared frame
differs, if the boot-frame freeze state or the end-of-run freeze state differs, or if a pinned
expectation does not hold.

Root cause 1 — `$6000-$7FFF` is 8 KiB of read/write PRG RAM in cynes' NROM mapper, pre-filled with
random bytes (`src/mapper.cpp:69-95`, `NROM::NROM`'s `map_bank_cpu_ram(0x18, 8, 0x0, false)`).
The Lean model used to return open bus there.
    * `prg_ram_rw`   — write/read-back at `$6000`, `$6001`, `$7FFF`, "not clobbered" across a
                       different address, three never-written fill bytes, and `$8000` (ROM) being
                       unwritable.
    * `prg_ram_fill` — copies two slices of the power-on fill into `$40-$7F`, so the exact random
                       bytes are pinned against `tools/cynes_trace/fill/cynes-0.1.2-wheel.fill`.

Root cause 2 — the fuzz harness compared cynes' *latched* `NES::has_crashed` (`_crashed |=
_nes.step`, `src/wrapper.cpp:41`) with the Lean model's end-of-run freeze flag, so a ROM that
executes a JAM in the boot frame (before `nes.reset()`) looked like a divergence for the rest of the
run. Note that `cynes` only zeroes `$0000-$07FF`; the random fill lives in `$6000-$7FFF`, so a
boot-frame marker in zero page is deterministic.
    * `boot_jam`     — writes a JAM opcode into RAM and jumps to it during the boot frame, then
                       takes a clean path after `reset()` (`$10` records that the boot frame ran,
                       and reset does not clear RAM). Boot-freeze flags must agree, and the frames
                       after the reset must stay identical.

Root cause 3 — `NesMario/Nes.lean::reset` did not clear `oddLatch`. cynes' `PPU::reset`
(`src/ppu.cpp:202-244`) clears `_latch_cycle`, and the boot frame always toggles it once, so the
odd-frame dot-339 skip of the pre-render line was one frame out of phase for the rest of the run
(with rendering on, the frame boundary then lands one dot late or early).
    * `ppu_latch`     — `STA $2001` with a rotating mask, i.e. rendering toggling mid-frame
                       (`tools/ace_io_probe.py`'s PPUMASK probe); diverged at frame 5 before the fix.
    * `ppu_nt_read`   — buffered `LDA $2007` reads out of the nametables plus a write/read-back
                       through the `$2800` mirror, which pins the nametable power-on fill *and*
                       vertical mirroring.

Usage:  python tools/ace_regress.py [-v]
"""
import argparse
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ace_fuzz as F                                          # noqa: E402
import ace_io_probe as P                                      # noqa: E402
import numpy as np                                            # noqa: E402

FILL = os.path.join(HERE, 'cynes_trace', 'fill', 'cynes-0.1.2-wheel.fill')
FRAMES = 6
ENTRY = 0x8200                    # `F.CODE_OFF` (0x200) + the $8000 PRG window


def self_jmp(prefix_len):
    """`JMP` to the address of the `JMP` itself (3 bytes at `prefix_len`)."""
    target = ENTRY + prefix_len
    return bytes([0x4C, target & 0xFF, target >> 8])


def prg_ram_rw_code():
    body = bytes([
        0xA9, 0xA5, 0x8D, 0x00, 0x60,        # LDA #$A5 / STA $6000
        0xAD, 0x00, 0x60, 0x85, 0x20,        # LDA $6000 / STA $20     expect $A5
        0xA9, 0x5A, 0x8D, 0x01, 0x60,        # LDA #$5A / STA $6001
        0xAD, 0x01, 0x60, 0x85, 0x21,        # LDA $6001 / STA $21     expect $5A
        0xA9, 0xC3, 0x8D, 0xFF, 0x7F,        # LDA #$C3 / STA $7FFF
        0xAD, 0xFF, 0x7F, 0x85, 0x22,        # LDA $7FFF / STA $22     expect $C3
        0xAD, 0x00, 0x60, 0x85, 0x23,        # LDA $6000 / STA $23     expect $A5
        0xAD, 0x10, 0x60, 0x85, 0x24,        # LDA $6010 / STA $24     expect fill[0x10]
        0xAD, 0x00, 0x7F, 0x85, 0x25,        # LDA $7F00 / STA $25     expect fill[0x1F00]
        0xAD, 0x00, 0x68, 0x85, 0x26,        # LDA $6800 / STA $26     expect fill[0x800]
        0xA9, 0x99, 0x8D, 0x00, 0x80,        # LDA #$99 / STA $8000    (ROM: ignored)
        0xAD, 0x00, 0x80, 0x85, 0x27,        # LDA $8000 / STA $27     expect the ROM byte
    ])
    return body + self_jmp(len(body))


def prg_ram_fill_code():
    """Copy `$6400-$641F` to `$40-$5F` and `$7FE0-$7FFF` to `$60-$7F`, then halt."""
    body = bytearray([
        0xA2, 0x00,                          # LDX #$00
    ])
    loop_a = len(body)
    body += bytes([0xBD, 0x00, 0x64,         # LDA $6400,X
                   0x9D, 0x40, 0x00,         # STA $0040,X
                   0xE8,                     # INX
                   0xE0, 0x20,               # CPX #$20
                   0xD0, 0x00])              # BNE loop_a      (patched)
    body[len(body) - 1] = (loop_a - len(body)) & 0xFF
    body += bytes([0xA2, 0x00])              # LDX #$00
    loop_b = len(body)
    body += bytes([0xBD, 0xE0, 0x7F,         # LDA $7FE0,X
                   0x9D, 0x60, 0x00,         # STA $0060,X
                   0xE8,                     # INX
                   0xE0, 0x20,               # CPX #$20
                   0xD0, 0x00])              # BNE loop_b      (patched)
    body[len(body) - 1] = (loop_b - len(body)) & 0xFF
    return bytes(body) + self_jmp(len(body))


def ppu_nt_read_code():
    """Buffered `LDA $2007` reads from `$2100`, then a write at `$2000` read back via `$2800`."""
    body = bytearray([
        0xA9, 0x21, 0x8D, 0x06, 0x20,   # LDA #$21 / STA $2006
        0xA9, 0x00, 0x8D, 0x06, 0x20,   # LDA #$00 / STA $2006   (v = $2100)
        0xA2, 0x00,                     # LDX #$00
    ])
    loop1 = len(body)
    body += bytes([
        0xAD, 0x07, 0x20,               # LDA $2007             (buffered)
        0x9D, 0x20, 0x00,               # STA $0020,X
        0xE8, 0xE0, 0x08,               # INX / CPX #$08
        0xD0, 0x00,                     # BNE loop1             (patched)
    ])
    body[len(body) - 1] = (loop1 - len(body)) & 0xFF
    body += bytes([
        0xA9, 0x20, 0x8D, 0x06, 0x20,   # LDA #$20 / STA $2006
        0xA9, 0x00, 0x8D, 0x06, 0x20,   # LDA #$00 / STA $2006   (v = $2000)
        0xA9, 0x5A, 0x8D, 0x07, 0x20,   # LDA #$5A / STA $2007
        0xA9, 0x28, 0x8D, 0x06, 0x20,   # LDA #$28 / STA $2006
        0xA9, 0x00, 0x8D, 0x06, 0x20,   # LDA #$00 / STA $2006   (v = $2800, mirror)
        0xAD, 0x07, 0x20, 0x85, 0x28,   # LDA $2007 / STA $28    (buffered)
        0xAD, 0x07, 0x20, 0x85, 0x29,   # LDA $2007 / STA $29    (-> $5A)
        0xA9, 0x20, 0x8D, 0x06, 0x20,   # LDA #$20 / STA $2006
        0xA9, 0x00, 0x8D, 0x06, 0x20,   # LDA #$00 / STA $2006   (v = $2000)
        0xAD, 0x07, 0x20, 0x85, 0x2A,   # LDA $2007 / STA $2A    (buffered)
        0xAD, 0x07, 0x20, 0x85, 0x2B,   # LDA $2007 / STA $2B    (-> $5A)
    ])
    return bytes(body) + self_jmp(len(body))


def boot_jam_code():
    """JAM during the boot frame, clean loop afterwards (reset does not clear RAM)."""
    body = bytearray([
        0xA5, 0x10,                          # LDA $10        (boot-frame marker)
        0xD0, 0x00,                          # BNE clean      (patched)
        0xE6, 0x10,                          # INC $10
        0xA9, 0x02,                          # LDA #$02       (JAM)
        0x85, 0x00,                          # STA $00
        0x4C, 0x00, 0x00,                    # JMP $0000      (executes the JAM)
    ])
    clean = len(body)
    body[3] = (clean - 4) & 0xFF             # BNE: PC after the branch is body[4]
    body += bytes([0xE6, 0x11])              # INC $11
    body += self_jmp(len(body))              # JMP clean
    return bytes(body)


CASES = [
    ('prg_ram_rw', prg_ram_rw_code(), FRAMES),
    ('prg_ram_fill', prg_ram_fill_code(), FRAMES),
    ('boot_jam', boot_jam_code(), FRAMES),
    ('ppu_nt_read', ppu_nt_read_code(), FRAMES),
    ('ppu_latch', None, 10),
]


def case_rom(name, code):
    if name == 'ppu_latch':
        values = [0x00, 0x01, 0x02, 0x08, 0x10, 0x20, 0x40, 0x80] * 6
        return P.probe_rom(0x8D, 0x2001, values)
    return F.gen_probe_rom(code)


def run_case(name, rom, pads, verbose=False):
    """-> (ok, message)."""
    rom_path = os.path.join(F.CACHE, f'regress_{name}.nes')
    pads_path = os.path.join(F.CACHE, f'regress_{name}.pads')
    lean_path = os.path.join(F.CACHE, f'regress_{name}.ram')
    pads = bytes(pads)
    open(pads_path, 'wb').write(pads)
    nframes = len(pads)

    ref, ref_boot, ref_frozen = F.cynes_run(rom, list(pads), rom_path)
    lean, _, frozen, boot = F.lean_run(rom_path, pads_path, lean_path)
    if lean is None:
        return False, f'lean failed: {frozen}'
    if boot != ref_boot:
        return False, f'boot-freeze mismatch: lean={boot} cynes={ref_boot}'
    if frozen != ref_frozen:
        return False, f'end-of-run freeze mismatch: lean={frozen} cynes={ref_frozen}'
    frame, diff = F.compare(lean, ref, nframes)
    if frame is not None:
        addrs = ' '.join(f'${a:03X}' for a in diff[:8])
        return False, f'frame {frame}: {len(diff)} bytes differ ({addrs})'
    if verbose:
        print('   $20-$27:', ' '.join(f'{b:02X}' for b in lean[0][0x20:0x28]))
        print('   $40-$7F:', ' '.join(f'{b:02X}' for b in lean[0][0x40:0x80]))
    return True, 'identical'


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('-v', '--verbose', action='store_true')
    a = ap.parse_args()
    os.makedirs(F.CACHE, exist_ok=True)
    pads = bytes(FRAMES)
    fill = open(FILL, 'rb').read()
    failed = 0

    for name, code, nframes in CASES:
        rom = case_rom(name, code)
        ok, msg = run_case(name, rom, bytes(nframes), a.verbose)
        print(f'{name}: {"PASS" if ok else "FAIL"} ({msg})', flush=True)
        failed += 0 if ok else 1

    # Pinned expectations, independent of cynes: the bytes the ROM dumps must be the reference
    # wheel's. Catches both models drifting together (e.g. a regenerated `MapperFill.lean`).
    lean_path = os.path.join(F.CACHE, 'regress_prg_ram_fill.ram')
    if os.path.exists(lean_path):
        ram = np.frombuffer(open(lean_path, 'rb').read(), np.uint8).reshape(-1, 0x800)
        for label, got, want in (('$6400-$641F', bytes(ram[0][0x40:0x60]), fill[0x400:0x420]),
                                 ('$7FE0-$7FFF', bytes(ram[0][0x60:0x80]), fill[0x1FE0:0x2000])):
            if got == want:
                print(f'prg_ram_fill {label}: PASS (matches cynes-0.1.2 wheel fill)')
            else:
                print(f'prg_ram_fill {label}: FAIL (got {got.hex()} want {want.hex()})')
                failed += 1

    print(f'{"PASS" if failed == 0 else "FAIL"}: {len(CASES)} regression ROMs, {failed} failures')
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
