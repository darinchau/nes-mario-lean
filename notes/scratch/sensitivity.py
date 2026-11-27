"""Terrain sensitivity: which standable heights buy the 278 frame?

Baseline `bf` = {144, 176} everywhere -- the two heights that already give 279 (the TAS line).
Then add every 16-aligned `Player_Y` height `h` everywhere and see which ones move the answer:

    H(x) = {144, 176, h}   for all x

`Player_Y` = sprite top = foot - 32, so the room's real surfaces are {96, 112, 128, 144, 176}.
A height that is not in that set is a surface the room does not have, so it measures how much
the bound leans on the room's *height set* rather than on its column layout.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'tools', 'endgame'))
sys.path.insert(0, os.path.join(ROOT, 'tools'))

import accel_abs as A      # noqa: E402
import ramp                # noqa: E402
import floor_lab as FL     # noqa: E402

REAL = {96, 112, 128, 144, 176}


def run(heights, label):
    orig = FL.heights_of
    FL.heights_of = lambda model, entry: ((lambda x, hs=frozenset(heights): set(hs)),
                                          [(0, 1 << 40, y) for y in heights])
    try:
        rows = FL.rows_cached()
        traj, _ = FL.dp(rows, 'dummy')
        c12 = ramp.first_cross(traj, A.THRESH_X24)
        c13 = ramp.first_cross(traj, 1229568)
        print(f'{label:28s} col12={str(c12):5s} col13={str(c13):5s} final={traj[-1]}')
    finally:
        FL.heights_of = orig


def main():
    run({144, 176}, 'baseline {144,176}')
    for h in range(64, 240, 16):
        tag = 'real' if h in REAL else 'not in room'
        run({144, 176, h}, f'+ h={h:<3d} ({tag})')
    print()
    for hs in ({96}, {112}, {128}, {160}, {192}, {208}, {96, 112, 128}, REAL):
        run({144, 176} | hs, f'+ {sorted(hs)}')


if __name__ == '__main__':
    main()
