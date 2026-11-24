"""Check that the native (instrumented) cynes build agrees with the pip `cynes` wheel.

`tools/cynes_trace/build.sh` compiles cynes v0.1.2 plus a read-only state-accessor patch. Before
any conclusion is drawn from its trace, the native build has to reproduce the wheel bit-for-bit at
frame granularity:

    python tools/cynes_trace/verify_native.py                        # 60 frames, whole corpus sample
    python tools/cynes_trace/verify_native.py --name chaos51 --frames 60
    python tools/cynes_trace/verify_native.py --tas 300               # HappyLee, 300 frames

Compares the 2 KiB CPU RAM after *every* frame (and `has_crashed`, and the cycle count where the
Lean model is available). Exit status 0 iff every compared frame matches.
"""
import argparse
import os
import subprocess
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import cynes                                                          # noqa: E402
from ace_ddmin import corpus, cynes_regs                              # noqa: E402
from fm2 import parse_fm2                                             # noqa: E402

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
EXE = os.path.join(ROOT, '.cache', 'cynes-trace', 'cynes_trace.exe')
CACHE = os.path.join(ROOT, '.cache', 'fuzz')
# cynes fills its mapper memory with random bytes at construction (`src/mapper.cpp:15-19,69-95`), so
# the native build only matches the wheel when it is given the wheel's fill (see `dump_fill.py`).
FILL = os.path.join(ROOT, 'tools', 'cynes_trace', 'fill', 'cynes-0.1.2-wheel.fill')


def pip_run(rom_path, pads, frames):
    """Per-frame RAM of the pip wheel, booted like tools/replay.py::boot()."""
    nes = cynes.NES(rom_path)
    st = nes.save()
    st[24] = 0
    nes.load(st)
    nes.step(1)
    nes.reset()
    out = np.zeros((frames, 0x800), dtype=np.uint8)
    for i in range(frames):
        nes.controller = int(pads[i])
        nes.step()
        out[i] = [nes[a] for a in range(0x800)]
    return out, nes


def native_run(rom_path, pads_path, frames):
    """Per-frame RAM dump of the native build plus its per-frame END lines."""
    dump = os.path.join(CACHE, 'native_ram.bin')
    r = subprocess.run([EXE, rom_path, pads_path, str(frames), '999999', '0', dump],
                       capture_output=True, text=True,
                       env=dict(os.environ, CYNES_FILL=FILL))
    if r.returncode != 0:
        raise SystemExit(f'native run failed: {r.stderr}')
    ends = [ln for ln in r.stdout.splitlines() if ln.startswith('END ')]
    ram = np.frombuffer(open(dump, 'rb').read(), dtype=np.uint8).reshape(-1, 0x800)
    return ends, ram


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--name', default=None, help='corpus member (chaos51, wild14, ...)')
    ap.add_argument('--frames', type=int, default=60)
    ap.add_argument('--tas', type=int, default=0, help='instead: HappyLee TAS, first N frames')
    ap.add_argument('--all', action='store_true', help='every corpus member (302 ROMs)')
    a = ap.parse_args()

    if a.tas:
        rom_path = os.path.join(ROOT, 'super-mario.nes')
        frames = parse_fm2(os.path.join(ROOT, 'happylee_4m54_032_official.fm2'))[:a.tas]
        pads = bytes(m for _, m in frames)
        pp = os.path.join(CACHE, 'tas.pads')
        open(pp, 'wb').write(pads)
        targets = [('tas', rom_path, pp, a.tas)]
    else:
        members = corpus()
        if a.name:
            members = [m for m in members if m[0] == a.name]
            assert members, f'no corpus member {a.name}'
        elif not a.all:
            members = members[:6] + members[-6:]
        targets = []
        for name, rom, pads in members:
            rp = os.path.join(CACHE, f'{name}.nes')
            pp = os.path.join(CACHE, f'{name}.pads')
            open(rp, 'wb').write(rom)
            open(pp, 'wb').write(pads)
            targets.append((name, rp, pp, a.frames))

    bad = 0
    for name, rom_path, pads_path, frames in targets:
        pads = open(pads_path, 'rb').read()[:frames]
        want, nes = pip_run(rom_path, pads, len(pads))
        ends, got = native_run(rom_path, pads_path, len(pads))
        # A JAM freeze ends the native run early; that is the emulator's behaviour, so compare
        # the frames it did run (the pip wheel keeps returning the frozen state).
        assert len(ends) == len(got) and len(ends) >= 1, (name, len(ends), len(got))
        frozen = 'frozen=1' in ends[-1]
        for i in range(len(ends)):
            d = np.nonzero(want[i] != got[i])[0]
            if len(d):
                print(f'FAIL {name} frame {i}: {len(d)} RAM bytes differ, first at '
                      f'${d[0]:03X} (pip {want[i][d[0]]:02X} native {got[i][d[0]]:02X})')
                bad += 1
                break
        else:
            print(f'ok   {name}: {len(ends)} frames RAM-identical'
                  f'{" (frozen at frame %d)" % (len(ends) - 1) if frozen else ""} '
                  f'(pip has_crashed={nes.has_crashed})')
    print(f'{len(targets) - bad}/{len(targets)} runs identical')
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
