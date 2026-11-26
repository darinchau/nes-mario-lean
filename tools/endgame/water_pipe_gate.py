"""Reference-movie check of the stable-window premise in WaterRoom.lean.

Run at repository root. The input is the post-step dump produced by tools/difftest.py;
row f-1 is the state *before* movie frame f. Not an all-input reachability check.
"""
import argparse
from collections import Counter

import numpy as np


def require(ok, frame, what):
    if not ok:
        raise ValueError(f"frame {frame}: {what}")


def check(path):
    states = np.load(path, mmap_mode='r', allow_pickle=False)
    if states.shape != (17868, 2048) or states.dtype != np.uint8:
        raise ValueError('expected the full 17868 x 2048 byte reference replay')
    cells = 0
    head_aliases = []
    contacts = Counter()
    margins = []
    positions = {}
    for f in range(16719, 17416):  # includes entry and first observed pipe state
        s = states[f - 1]
        cursor = 16 * int(s[0x725]) + int(s[0x726])
        px = 256 * int(s[0x6d]) + int(s[0x86])
        pos = px * 256 + int(s[0x400])
        positions[f] = pos
        require((int(s[0xe7]), int(s[0xe8])) == (0xc2, 0xae), f, 'not water area data')
        require(s[0x0e] == (8 if f < 17415 else 2), f, 'unexpected engine state')
        require(cursor % 32 == s[0x6a0], f, 'misaligned buffer cursor')
        if f > 16719:
            require(pos - positions[f-1] == 16 * int(s[0x57]), f, 'extra displacement')
        for adder in (2, 13):
            margin = cursor - (px + adder) // 16
            require(0 < margin < 32, f, f'side probe outside stable window: {margin}')
            margins.append(margin)
        for c in range(max(0, cursor - 32), cursor):
            base = 0x500 + 0xd0 * (c // 16 % 2) + c % 16
            for row, t in enumerate(s[base:base+208:16]):
                is_bottom = int(t) in (0x1f, 0x6c)
                expected = (c, row) == (68, 6)
                if cursor == c + 32:
                    if is_bottom != expected:
                        head_aliases.append((f, c, row, int(t)))
                    continue
                cells += 1
                require(is_bottom == expected, f, f'column {c}, row {row}, tile {t:02x}')
                if is_bottom:
                    contacts[c, row, int(t)] += 1
    require(positions[16719] == 14336 and positions[16749] == 19792 and
            positions[17414] == 275152 and positions[17415] == 275536, 17415, 'position landmarks')
    require(set(contacts) == {(68, 6, 0x6c)}, 17415, 'missing exit pipe')
    print(f'{len(positions)} snapshots; {cells} stable cells; pipe cells {dict(contacts)}')
    print(f'cursor minus side-probe column: {min(margins)}..{max(margins)}')
    print(f'excluded write-slot discrepancies (frame,col,row,tile): {head_aliases}')
    print('PASS')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('dump', nargs='?', default='.cache/cynes_ram_17868.npy')
    check(p.parse_args().dump)
