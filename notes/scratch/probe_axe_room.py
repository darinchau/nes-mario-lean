"""Dump the axe room (8-4.5) frame by frame: y, Player_State, speed.

Frames 17585..17867, plus a compact summary of the horizontal schedule.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.dirname(ROOT))
sys.path.insert(0, os.path.join(ROOT, 'tools', 'endgame'))

from common import pads, Emu  # noqa: E402

A = dict(ges=0x000E, state=0x001D, facing=0x0033, movingdir=0x0045, speed=0x0057,
         page=0x006D, xpos=0x0086, xsub=0x0400, y=0x00CE, yspeed=0x009F,
         ysub=0x0433, xsubv=0x0705, collide=0x0490, opm=0x0770, crouch=0x0714)


def main():
    ps = pads()
    lo, hi = 17585, 17867
    emu = Emu()
    rows = []
    for i in range(hi + 1):
        if i >= lo:
            st = {k: emu.nes[a] for k, a in A.items()}
            rows.append((i, ps[i], st))
        if i < hi:
            emu.step(ps[i])
    print('frame pad  ges  x24     y  st spd   mf  ys ymf yd fc md  xab  opm  phase')
    prev = None
    for i, pad, st in rows:
        x24 = st['page'] * 65536 + st['xpos'] * 256 + st['xsub']
        ph = ''
        if prev is not None:
            if prev['state'] != st['state']:
                ph += f"ST{prev['state']}->{st['state']} "
            if prev['y'] != st['y']:
                ph += f"dy{st['y']-prev['y']:+d} "
            if prev['facing'] != st['facing']:
                ph += f"face{prev['facing']}->{st['facing']} "
        print(f'{i:5d} {pad:02x} {st["ges"]:4d} {x24:8d} {st["y"]:4d} {st["state"]:3d} {st["speed"]:4d} '
              f'{st["xsub"]:4d} {st["yspeed"]:4d} {st["ysub"]:3d} {st["xsubv"]:3d} {st["facing"]:2d} '
              f'{st["movingdir"]:2d} {st["crouch"]:4d} {st["opm"]:3d}  {ph}')
        prev = st


if __name__ == '__main__':
    main()
