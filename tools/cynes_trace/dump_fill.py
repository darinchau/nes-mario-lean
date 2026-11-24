"""Dump cynes' power-on random fill of the mapper memory (PRG RAM + nametables).

cynes fills mapper memory with random bytes at construction (src/mapper.cpp:69-95), so the *same*
ROM boots with a different fill in the pip wheel and in a from-source build. The fill is however
deterministic per binary, so it can be captured once and replayed (cynes_trace --fill) to make the
native instrumentation a faithful stand-in for the reference wheel.

Savestate layout (cynes v0.1.2, NROM/32K PRG, verified by byte-level probing):
    offset 0x0000  CPU (`src/cpu.cpp::CPU::stream_state`)
    offset 0x0xxx  PPU (`src/ppu.cpp::PPU::stream_state`)
    offset 0x0xxx  APU
    offset 0x03E2  mapper memory: 0x2000 bytes PRG RAM ($6000-$7FFF), then 0x800 bytes PPU RAM
    total 13574 bytes for a 32 KiB PRG + 8 KiB CHR NROM image.

Usage: python tools/cynes_trace/dump_fill.py [--out .cache/cynes-fill]
"""

import argparse
import os
import sys

import cynes

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import ace_ddmin  # noqa: E402

ROM = os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(
    os.path.abspath(__file__)))), 'super-mario.nes')

FILL_OFFSET = 0x3E2
FILL_SIZE = 0x2800
STATE_SIZE = 13574


def boot(rom_path):
    """Power on and reach the post-reset state, without any savestate load."""
    nes = cynes.NES(rom_path)
    state = nes.save()
    state[24] = 0   # cynes leaves this PPU-side flag uninitialised (tools/replay.py::boot)
    nes.load(state)
    nes.step(1)
    nes.reset()
    return nes


def mapper_fill(nes):
    state = nes.save()
    assert len(state) == STATE_SIZE, len(state)
    return [int(v) for v in state[FILL_OFFSET:FILL_OFFSET + FILL_SIZE]]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', default='.cache/cynes-fill')
    args = parser.parse_args()

    os.makedirs(args.out, exist_ok=True)
    members = ace_ddmin.corpus()
    print(f'corpus members: {len(members)}')

    fills = {}
    tmp_rom = os.path.join(args.out, 'dump.nes')
    for name, rom, _ in members:
        with open(tmp_rom, 'wb') as handle:
            handle.write(rom)
        nes = boot(tmp_rom)
        fill = bytes(mapper_fill(nes))
        fills.setdefault(fill, []).append(name)
        with open(os.path.join(args.out, name + '.fill'), 'wb') as handle:
            handle.write(fill)

    print(f'distinct fills: {len(fills)}')
    for fill, names in fills.items():
        print(f'  {len(names):3d} members  first32={fill[:32].hex()} '
              f'crc={sum(fill) & 0xFFFF:04X}')

    # The fill must be self-consistent: the first PRG RAM byte has to show up at $6000.
    fill = bytes(fills.keys().__iter__().__next__())
    nes = boot(ROM)
    print(f'$6000={nes[0x6000]:02X} fill[0]={fill[0]:02X}  '
          f'$6001={nes[0x6001]:02X} fill[1]={fill[1]:02X}')
    nes[0x6000] = 0x5A
    print(f'mapped writable: $6000={nes[0x6000]:02X}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
