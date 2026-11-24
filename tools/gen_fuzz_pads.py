#!/usr/bin/env python3
"""Generate the G3 fuzz inputs: .cache/fuzz_pads.bin and .cache/fuzz_starts.txt.

`fuzz_pads.bin` is a flat array of 30 cases x 300 frames; case k continues from TAS frame
`starts[k]`. Inputs are short holds (1-30 frames) of realistic SMB buttons or uniform random
bytes, which drives the models through arbitrary states rather than the TAS path only.

Usage: python tools/gen_fuzz_pads.py [SEED]
"""
import os
import sys
import numpy as np

CACHE = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '.cache')
NFRAMES, NCASES = 300, 30
# TAS frame boundaries spanning all worlds of the HappyLee run (last is the ending frame)
STARTS = [0, 60, 195, 300, 400, 700, 1000, 1500, 2000, 2600, 3200, 4000, 4600, 5200, 5800,
          6400, 7000, 7600, 8200, 8800, 9400, 10000, 10600, 11200, 12000, 13000, 14000, 15000,
          16000, 16800]
REALISTIC = [0x00, 0x01, 0x41, 0x81, 0x02, 0x03, 0x43, 0x83, 0x40, 0x80, 0x10, 0x11, 0x91, 0xC1]


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1234
    rng = np.random.default_rng(seed)
    pads = np.zeros((NCASES, NFRAMES), dtype=np.uint8)
    for c in range(NCASES):
        i = 0
        while i < NFRAMES:
            dur = int(rng.integers(1, 31))
            r = rng.random()
            if r < 0.55:
                v = REALISTIC[int(rng.integers(0, len(REALISTIC)))]
                if rng.random() < 0.3:                      # right + B/A held
                    v = 0x01 | (int(rng.integers(0, 4)) << 6)
            elif r < 0.9:
                v = int(rng.integers(0, 256))               # arbitrary byte
            else:
                v = 0
            pads[c, i:i + dur] = v
            i += dur
    os.makedirs(CACHE, exist_ok=True)
    pads.tofile(os.path.join(CACHE, 'fuzz_pads.bin'))
    with open(os.path.join(CACHE, 'fuzz_starts.txt'), 'w') as f:
        f.write(','.join(map(str, STARTS)))
    print(f'gen_fuzz_pads: {NCASES} cases x {NFRAMES} frames, seed {seed}, '
          f'starts {STARTS[0]}..{STARTS[-1]}')


if __name__ == '__main__':
    main()
