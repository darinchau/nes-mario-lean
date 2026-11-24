"""Delta-debug a failing fuzz ROM down to a minimal byte sequence.

`tools/ace_fuzz.py` regenerates its corpus deterministically from `--seed`; this tool rebuilds one
named member (`chaos51`, `wild14`, ...) together with *exactly* the pad stream it was fuzzed with,
then greedily replaces code bytes by `$EA` (NOP) while the Lean/cynes RAM divergence survives.

    python tools/ace_ddmin.py chaos51            # reduce and print the minimal block
    python tools/ace_ddmin.py chaos51 --dry      # just confirm the failure still reproduces

Pads are drawn from a single RNG stream in corpus order (see `ace_fuzz.main`), so a member's pads
depend on its position in the corpus; `corpus()` replays the stream without emulating anything.
"""
import argparse
import os
import sys

import numpy as np

import cynes

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ace_fuzz as F

PRG_OFF = 16            # iNES header is 16 bytes; PRG offset 0 == file offset 16
FRAMES = 60


def corpus(seed=1234, roms=200, valued=10, wild=20):
    """(name, rom, pads) in the order `ace_fuzz.main` runs them."""
    rng = np.random.default_rng(seed + 7)
    n_cov, n_val, n_chaos = 2, valued, max(0, roms - 2 - valued)
    out = []
    for k in range(n_cov):
        rom, _ = F.gen_coverage_rom(seed + k)
        out.append((f'cov{k}', rom))
    for k in range(n_val):
        rom, _, _ = F.gen_valued_rom(seed + 50 + k)
        out.append((f'val{k}', rom))
    for k in range(n_chaos):
        out.append((f'chaos{k}', F.gen_chaos_rom(seed + 100 + k, ram_only=True, halt=True)))
    for k in range(wild):
        out.append((f'wild{k}', F.gen_wild_rom(seed + 300 + k)))
    pads = {}
    for name, rom in out:
        pads[name] = rng.integers(0, 256, size=FRAMES, dtype=np.uint8).tobytes()
    return [(n, r, pads[n]) for n, r in out]


def cynes_regs(nes):
    """CPU state out of a cynes savestate.  `CPU::stream_state` streams `_program_counter` and
    `_target_address` as *two* bytes each, so the layout is
    frozen, a, x, y, m, sp, pc_lo, pc_hi, ta_lo, ta_hi, status (see notes/41-model-fixes.md section 1)."""
    st = nes.save()
    return {'frozen': int(st[0]), 'a': int(st[1]), 'x': int(st[2]), 'y': int(st[3]),
            'm': int(st[4]), 'sp': int(st[5]), 'pc': int(st[6]) | int(st[7]) << 8,
            'ta': int(st[8]) | int(st[9]) << 8, 'status': int(st[10])}


def diverges(rom, pads, frames=FRAMES, verbose=False):
    """True iff Lean and cynes RAM differ on some frame; also returns (frame, idx, pc/sp dump)."""
    p = os.path.join(F.CACHE, 'dd.nes')
    open(p, 'wb').write(rom)
    pp = os.path.join(F.CACHE, 'dd.pads')
    open(pp, 'wb').write(pads)
    lean, _, err, _ = F.lean_run(p, pp, os.path.join(F.CACHE, 'dd.ram'))
    if lean is None:
        return True, None, {'lean_error': err}
    ref, _, _ = F.cynes_run(rom, pads, p)
    frame, idx = F.compare(lean, ref, frames)
    info = {}
    if verbose:
        nes = cynes.NES(p)
        st = nes.save()
        st[24] = 0
        nes.load(st)
        nes.step(1)
        nes.reset()
        for i in range(frames):
            nes.controller = int(pads[i])
            nes.step()
        info = cynes_regs(nes)
    return frame is not None, (frame, idx), info


def patch(rom, i, val=0xEA):
    r = bytearray(rom)
    r[PRG_OFF + F.CODE_OFF + i] = val
    return bytes(r)


def ddmin(rom, pads, n, frames, off=F.CODE_OFF):
    """Greedy NOP-fill over the n code bytes; returns the surviving byte indices."""
    keep = list(range(n))
    base = bytearray(rom)
    grp = max(1, n // 2)
    while grp >= 1:
        i = 0
        while i < len(keep):
            cand = keep[:i] + keep[i + grp:]
            trial = bytearray(base)
            for j in range(n):
                if j not in cand:
                    trial[PRG_OFF + off + j] = 0xEA
            bad, _, _ = diverges(bytes(trial), pads, frames)
            if bad:
                keep = cand
                base = trial
                print(f'  grp={grp} -> {len(keep)} bytes kept', flush=True)
            else:
                i += grp
        grp //= 2
    return keep, bytes(base)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('name')
    ap.add_argument('--frames', type=int, default=FRAMES)
    ap.add_argument('--roms', type=int, default=200)
    ap.add_argument('--seed', type=int, default=1234)
    ap.add_argument('--dry', action='store_true')
    a = ap.parse_args()
    os.makedirs(F.CACHE, exist_ok=True)
    rom, pads = None, None
    for n, r, pd in corpus(a.seed, a.roms):
        if n == a.name:
            rom, pads = r, pd
            break
    if rom is None:
        sys.exit(f'{a.name}: not in corpus')
    bad, where, info = diverges(rom, pads, a.frames, verbose=True)
    print(f'{a.name}: diverges={bad} at {where}  cynes={info}')
    if not bad or a.dry:
        return
    off = F.CODE_OFF
    n = 200
    keep, red = ddmin(rom, pads, n, a.frames, off)
    blk = bytes(red[PRG_OFF + off + j] for j in keep)
    print(f'minimal block ({len(keep)} of {n} bytes kept): {blk.hex(" ")}')
    open(os.path.join(F.CACHE, f'{a.name}.min.nes'), 'wb').write(red)
    bad, where, info = diverges(red, pads, a.frames, verbose=True)
    print(f'reduced: diverges={bad} at {where}  cynes={info}')


if __name__ == '__main__':
    main()
