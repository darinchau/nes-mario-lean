"""Differential test: Lean model vs cynes, RAM ($0000-$07FF) after every frame.

Usage: python tools/difftest.py [N_FRAMES]
Writes .cache/pads.bin (FM2 frames converted to game bit order: A B Sel St U D L R, MSB first),
.cache/cynes_ram.bin, runs .lake/build/bin/nesmario, compares, reports first divergence.

Boot alignment: cynes needs `step(1); reset()` before FM2 frame 0 (notes/30). The Lean model
boots directly from reset to EndlessLoop, so its frame k corresponds to the k-th NMI after
reset. Measured: Lean frame k == cynes step k+OFFSET with OFFSET=7 (cynes spends 7 frames in
power-on/pre-reset/VBlank1/VBlank2 before NMIs are enabled; the NMI raised at the end of cynes
step i runs during step i+1 with that step's pad).
"""
import os, sys, subprocess
import numpy as np
sys.path.insert(0, os.path.dirname(__file__))
from fm2 import parse_fm2
from replay import boot

ROOT = os.path.join(os.path.dirname(__file__), '..')
ROM = os.path.join(ROOT, 'super-mario.nes')
FM2 = os.path.join(ROOT, 'happylee_4m54_032_official.fm2')
CACHE = os.path.join(ROOT, '.cache')
EXE = os.path.join(ROOT, '.lake', 'build', 'bin', 'nesmario')


OFFSET = 0


def to_game_bits(m):
    """cynes mask (R=1,L=2,D=4,U=8,St=0x10,Sel=0x20,B=0x40,A=0x80) == game order already."""
    return m


def cynes_dump(pads, n):
    nes = boot()
    out = np.zeros((n, 0x800), dtype=np.uint8)
    for i in range(n):
        nes.controller = pads[i]
        nes.step()
        out[i] = [nes[a] for a in range(0x800)]
    return out


def main():
    fr = parse_fm2(FM2)
    n = int(sys.argv[1]) if len(sys.argv) > 1 else len(fr)
    fr = fr[:n]
    pads = bytes(to_game_bits(m) for _, m in fr)
    os.makedirs(CACHE, exist_ok=True)
    pp = os.path.join(CACHE, 'pads.bin'); open(pp, 'wb').write(pads[OFFSET:])
    lp = os.path.join(CACHE, 'lean_ram.bin')
    r = subprocess.run([EXE, 'replay', ROM, pp, lp], capture_output=True, text=True)
    print(r.stderr.strip())
    lean = np.frombuffer(open(lp, 'rb').read(), dtype=np.uint8).reshape(-1, 0x800)
    cp = os.path.join(CACHE, f'cynes_ram_{n}.npy')
    if os.path.exists(cp):
        ref = np.load(cp)
    else:
        ref = cynes_dump(pads, n); np.save(cp, ref)
    bad = 0
    for i in range(len(lean)):
        d = np.nonzero(lean[i] != ref[i + OFFSET])[0]
        if len(d):
            print(f'frame {i}: {len(d)} bytes differ; first:',
                  ', '.join(f'${a:03x} lean={lean[i][a]:02x} cynes={ref[i + OFFSET][a]:02x}' for a in d[:12]))
            bad += 1
            if bad >= 5:
                break
    if not bad:
        print(f'OK: {len(lean)} frames identical (Lean frame k == cynes frame k+{OFFSET})')


if __name__ == '__main__':
    main()
