"""Shared helpers for the frame-abstraction experiments (notes/33).

* `write_pads()`   -> `.cache/pads.bin` (one controller byte per FM2 frame, game bit order)
* `read_csv()`     -> the `frametool frames` instrumentation CSV as numpy columns
* `cynes_ram()`    -> per-frame 2 KiB RAM from cynes (the independent oracle), cached
* `select_samples()` -> the G3 boundary list (spread + all lag frames' neighbourhoods +
  level-transition / pipe / flagpole frames)
"""
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

ROOT = os.path.join(HERE, '..')
ROM = os.path.join(ROOT, 'super-mario.nes')
FM2 = os.path.join(ROOT, 'happylee_4m54_032_official.fm2')
CACHE = os.path.join(ROOT, '.cache')
FRAMETOOL = os.path.join(ROOT, '.lake', 'build', 'bin', 'frametool')

FRAME_HZ = 60.0988


def fm2_frames():
    from fm2 import parse_fm2
    return parse_fm2(FM2)


def write_pads(path=None):
    path = path or os.path.join(CACHE, 'pads.bin')
    os.makedirs(CACHE, exist_ok=True)
    pads = bytes(m for _, m in fm2_frames())
    with open(path, 'wb') as f:
        f.write(pads)
    return path, pads


def read_csv(path):
    """Instrumentation CSV -> dict of numpy arrays (int columns)."""
    with open(path) as f:
        header = f.readline().strip().split(',')
    data = np.loadtxt(path, delimiter=',', skiprows=1, dtype=np.int64, ndmin=2)
    return {name: data[:, i] for i, name in enumerate(header)}


def cynes_ram(n=None, pads=None):
    """Per-frame RAM from cynes, the independent emulator oracle (cached)."""
    from replay import boot
    if pads is None:
        _, pads = write_pads()
    n = len(pads) if n is None else n
    path = os.path.join(CACHE, f'cynes_ram_{n}.npy')
    if os.path.exists(path):
        return np.load(path)
    nes = boot()
    out = np.zeros((n, 0x800), dtype=np.uint8)
    for i in range(n):
        nes.controller = pads[i]
        nes.step()
        out[i] = np.frombuffer(bytes(nes[a] for a in range(0x800)), dtype=np.uint8)
    np.save(path, out)
    return out


def lag_flags_from_ram(ram):
    """A frame is a lag frame iff FrameCounter ($09) did not advance during it."""
    return np.concatenate([[False], ram[1:, 9] == ram[:-1, 9]])


def game_state_cols(ram, k):
    """Human-readable game state used to recognise level transitions in the sample."""
    r = ram[k]
    return (int(r[0x75f]) + 1, int(r[0x75c]) + 1, int(r[0x760]), int(r[0x770]),
            int(r[0x772]), int(r[0x0e]))


def select_samples(csv, ram, n_spread=150, seed=20241124):
    """Boundary list for G3: evenly spread frames + lag frames + game-state change points."""
    n = len(ram) - 1                      # frames 0..n-1 are boundaries we can fork from
    lag = lag_flags_from_ram(ram)
    lag_idx = np.nonzero(lag[:n])[0]
    rng = np.random.default_rng(seed)

    # 1. spread over the whole movie
    spread = [(i * n) // n_spread for i in range(1, n_spread)]
    # 2. lag frames: first few after every transition into lag, plus a random sample
    sam = []
    prev = False
    for k in lag_idx:
        if not prev or rng.random() < 0.02:
            sam.append(int(k))
        prev = True
    # 3. game-state change points (level/area/oper-mode transitions)
    changes = [k for k in range(1, n) if game_state_cols(ram, k)[:5] != game_state_cols(ram, k - 1)[:5]]
    picks = list(rng.choice(changes, size=min(20, len(changes)), replace=False)) if changes else []
    out = sorted(set(int(k) for k in spread) | set(int(k) for k in picks) | set(sam))
    out = [k for k in out if 1 <= k <= n - 31]
    return out, lag, changes, lag_idx


def write_samples(path, samples, ram, tags=()):
    with open(path, 'w') as f:
        for k in samples:
            tag = ' '.join(t for t in tags if t and t[0] == k) or ''
            st = game_state_cols(ram, k) if k < len(ram) else ()
            f.write(f'{k} {st} {tag}\n'.rstrip() + '\n')
    return path
