#!/usr/bin/env python3
"""G3 second half: the generated model vs cynes on TAS-prefix + random-input segments.

The Lean-vs-Lean half (RAM *and* per-frame cycle count, 30 cases) is `gentool fuzzmulti`; this
script covers the `>= 5 runs vs cynes` requirement by replaying whole segments
(TAS prefix + 300 random frames) through cynes and through `gentool replay` and comparing all
2 KiB of RAM after every frame.

Usage: python tools/fuzz_gen.py [NCASES]
Reads .cache/fuzz_starts.txt and .cache/fuzz_pads.bin (generate them with
`python tools/gen_fuzz_pads.py`).
"""
import os, subprocess, sys
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROM = os.path.join(ROOT, 'super-mario.nes')
CACHE = os.path.join(ROOT, '.cache')
EXE = os.path.join(ROOT, '.lake', 'build', 'bin', 'gentool.exe')
sys.path.insert(0, os.path.join(ROOT, 'tools'))
from replay import boot  # noqa: E402

N = 300


def main():
    ncases = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    starts = [int(x) for x in open(os.path.join(CACHE, 'fuzz_starts.txt')).read().strip().split(',')]
    fuzz = np.fromfile(os.path.join(CACHE, 'fuzz_pads.bin'), dtype=np.uint8).reshape(-1, N)
    tas = np.fromfile(os.path.join(CACHE, 'pads.bin'), dtype=np.uint8)
    # spread the cynes comparison over the whole run
    pick = [0, len(starts) // 4, len(starts) // 2, (3 * len(starts)) // 4, len(starts) - 1]
    pick = pick[:ncases]
    fails = 0
    for c in pick:
        st = starts[c]
        pads = np.concatenate([tas[:st], fuzz[c]]).astype(np.uint8)
        pf = os.path.join(CACHE, f'fuzz_c{c}.bin')
        pads.tofile(pf)
        out = os.path.join(CACHE, f'fuzz_c{c}_ram.bin')
        r = subprocess.run([EXE, 'replay', ROM, pf, out], capture_output=True, text=True)
        gen = np.fromfile(out, dtype=np.uint8).reshape(-1, 0x800)
        nes = boot()
        ref = np.zeros((len(pads), 0x800), dtype=np.uint8)
        for i in range(len(pads)):
            nes.controller = int(pads[i])
            nes.step()
            ref[i] = [nes[a] for a in range(0x800)]
        bad = (gen != ref).any(axis=1)
        nbad = int(bad.sum())
        first = int(np.argmax(bad)) if nbad else None
        print(f"case {c}: TAS frame {st:5d} + {N} fuzz frames -> "
              f"{'OK' if nbad == 0 else f'MISMATCH ({nbad} frames, first {first})'}"
              f"  [{r.stderr.strip().splitlines()[0] if r.stderr.strip() else ''}]")
        if nbad:
            fails += 1
            i = first
            d = np.nonzero(gen[i] != ref[i])[0][:8]
            print("   addr", d, "gen", gen[i][d], "cynes", ref[i][d])
    print(f"fuzz_gen: {len(pick) - fails}/{len(pick)} cynes comparisons identical")
    return 1 if fails else 0


if __name__ == '__main__':
    sys.exit(main())
