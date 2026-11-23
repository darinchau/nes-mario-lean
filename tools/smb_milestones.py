"""Milestone table + objective for a HappyLee run, from RAM snapshots.

Three sources of RAM are supported, all producing the same CSV table:

  --lean FILE     a raw RAM dump written by `nesmario replay` (2048 bytes/frame, concatenated)
  --cynes         replay the FM2 in cynes and read RAM out of the emulator
  --dump FILE     alias for --lean (any 2048-byte/frame dump)

`--write-cynes RAM.bin` also stores the cynes RAM as a dump, so the two tables can be compared
without re-running cynes.

Gate G3 of task T3 is: `python tools/smb_milestones.py --cynes` == `smbtool milestones LEAN.bin`
== `python tools/smb_milestones.py --lean LEAN.bin`, row for row.

Usage:
  python tools/smb_milestones.py --cynes [--write-cynes .cache/cynes_ram.bin] [--csv out.csv]
  python tools/smb_milestones.py --lean .cache/lean_ram.bin [--csv out.csv]
"""
import argparse
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import smb_ram

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
ROM = os.path.join(ROOT, 'super-mario.nes')
FM2 = os.path.join(ROOT, 'happylee_4m54_032_official.fm2')


def cynes_dump(pads):
    """Replay in cynes and return an (n, 2048) uint8 RAM array (one row per stepped frame)."""
    from replay import boot
    nes = boot()
    out = np.zeros((len(pads), smb_ram.RAM_SIZE), dtype=np.uint8)
    for i, m in enumerate(pads):
        nes.controller = int(m)
        nes.step()
        out[i] = [nes[a] for a in range(smb_ram.RAM_SIZE)]
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cynes', action='store_true', help='source RAM from a cynes replay of the FM2')
    ap.add_argument('--lean', metavar='DUMP', help='source RAM from a raw dump produced by nesmario replay')
    ap.add_argument('--dump', dest='lean', metavar='DUMP', help='alias for --lean')
    ap.add_argument('--movie', default=FM2)
    ap.add_argument('--frames', type=int, default=None, help='only the first N frames')
    ap.add_argument('--write-cynes', metavar='PATH', help='also write the cynes RAM as a dump')
    ap.add_argument('--csv', metavar='PATH', help='write the table here as well')
    a = ap.parse_args()

    if a.lean:
        frames = smb_ram.load_dump(a.lean, a.frames)
    elif a.cynes:
        pads = smb_ram.fm2_pads(a.movie)
        if a.frames:
            pads = pads[:a.frames]
        frames = cynes_dump(pads)
        if a.write_cynes:
            frames.tofile(a.write_cynes)
    else:
        ap.error('one of --lean/--dump/--cynes is required')

    rows = smb_ram.milestones(frames)
    text = smb_ram.csv_text(rows)
    sys.stdout.write(text)
    obj = smb_ram.objective(frames)
    if obj is None:
        sys.stdout.write('OBJ none\n')
    else:
        c, ax, n = obj
        sys.stdout.write(f'OBJ control={c} axe={ax} frames={n}\n')
    if a.csv:
        open(a.csv, 'w', encoding='utf-8', newline='\n').write(text)


if __name__ == '__main__':
    main()
