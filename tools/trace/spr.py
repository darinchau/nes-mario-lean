"""Dump the 6 sprite-object slots (slot 0 = player) at chosen movie frames.

Addresses from `.cache/smb.asm` equates ({addr/6} = one byte per object, slot 0 is the player):
  Enemy_Flag $0f, Enemy_ID $16, Enemy_State $1e, Enemy_PageLoc $6e,
  Enemy_X_Position $87, Enemy_Y_Position $cf, plus the per-object motion fields
  SprObject_X_Speed $57, SprObject_Y_Speed $9f, SprObject_Y_HighPos $b5.

Purpose: name the sprite that blocks Mario at 4-2 underground frame 6785 (the 58-frame stall),
and see whether it is a lift/platform whose phase could be changed by arriving earlier.

Usage: python tools/trace/spr.py --frames 6780 6784 6788 6792 6800
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from replay import boot, ROM  # noqa: E402
from fm2 import parse_fm2  # noqa: E402

A = dict(Flag=0x0f, ID=0x16, State=0x1e, Page=0x6e, X=0x87, Y=0xcf,
         XSpd=0x57, YSpd=0x9f, YHigh=0xb5, XMF=0x0400, YMF=0x0433,
         SideTimer=0x0785, CollBits=0x0490, XPrev=0x0705, XAbs=0x0700)
# Player-side shadow copies (written by PlayerCtrlRoutine before/after physics).
P = dict(state=0x001d, x=0x0086, y=0x00ce, page=0x006d, xspd=0x0057, yspd=0x009f)


def s8(v):
    return v - 256 if v >= 128 else v


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--movie', default=os.path.join(ROM, '..', 'happylee_4m54_032_official.fm2'))
    ap.add_argument('--frames', type=int, nargs='+', default=[6780, 6784, 6788, 6792, 6800])
    args = ap.parse_args()
    want = set(args.frames)
    fr = parse_fm2(args.movie)
    nes = boot()
    for i, (_, m) in enumerate(fr):
        f = i + 1
        nes.controller = m
        nes.step()
        if f not in want:
            continue
        print(f'=== frame {f} pads=0x{m:02x} player: state={nes[P["state"]]} '
              f'x24={(nes[P["page"]] << 16) | (nes[P["x"]] << 8) | nes[0x0400]} '
              f'y24={(nes[0x00b5] << 16) | (nes[P["y"]] << 8) | nes[0x0433]} '
              f'v={s8(nes[P["xspd"]])} vy={s8(nes[P["yspd"]])} '
              f'sidetimer={nes[A["SideTimer"]]} collbits=0x{nes[A["CollBits"]]:02x}')
        for s in range(6):
            flag = nes[A['Flag'] + s]
            if s and flag == 0:
                continue
            print(f'  slot {s}: flag={flag} id=0x{nes[A["ID"] + s]:02x} '
                  f'state={nes[A["State"] + s]:3d} '
                  f'x24={(nes[A["Page"] + s] << 16) | (nes[A["X"] + s] << 8) | nes[A["XMF"] + s]} '
                  f'y24={(nes[A["YHigh"] + s] << 16) | (nes[A["Y"] + s] << 8) | nes[A["YMF"] + s]} '
                  f'v={s8(nes[A["XSpd"] + s]):4d} vy={s8(nes[A["YSpd"] + s]):4d} '
                  f'vabs={nes[A["XAbs"] + s]}')
        if f >= max(want):
            break


if __name__ == '__main__':
    main()
