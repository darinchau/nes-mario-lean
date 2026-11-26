"""Per-frame trace of the TAS through the 4-2 segment (and its two pipe hand-offs).

Purpose: ground truth for a lower bound on "4-2 level start -> entering the 8-1 warp pipe".
Emits a CSV plus a phase decomposition (which frames advance x, which are frozen, which are
jump/vertical frames), so the bound work can budget frames per phase instead of globally.

Addresses from decompiled.html equates (see `.cache/smb.asm`):
  x24      = Player_PageLoc $006d : Player_X_Position $0086 : SprObject_X_MoveForce $0400
  speed    = SprObject_X_Speed $0057 (signed; advance = 16*speed subpixels/frame, MoveObjectHorizontally $bf0f)
  y        = Player_Y_HighPos $00b5 : Player_Y_Position $00ce : Player_Y_MoveForce $0433
  key      = (WorldNumber $075f, LevelNumber $075c, AreaNumber $0760)

Usage: python tools/route/trace42.py [--f0 6400] [--f1 7800] [--csv .cache/trace42.csv]
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from replay import boot, ROM  # noqa: E402
from fm2 import parse_fm2  # noqa: E402

A = dict(
    GES=0x000e, Player_State=0x001d, FacingDir=0x0033, MovingDir=0x0045, X_Speed=0x0057,
    X_Page=0x006d, X_Pos=0x0086, Y_Speed=0x009f, Y_High=0x00b5, Y_Pos=0x00ce,
    X_MoveForce=0x0400, Y_MoveForce=0x0433, CollisionBits=0x0490, ChangeAreaTimer=0x06de,
    WarpZoneControl=0x06d6, SavedPad=0x06fc, XSpeedAbs=0x0700, X_MoveForce2=0x0705,
    VerticalForce=0x0709, Crouch=0x0714, ScrollLock=0x0723, ScreenLeft=0x071a,
    VScroll=0x0740, AreaType=0x074e, AltEntrance=0x0752, LevelNumber=0x075c,
    WorldNumber=0x075f, AreaNumber=0x0760, OperMode=0x0770, OperMode_Task=0x0772,
    IntervalTimerControl=0x077f, ScreenTimer=0x07a0, PlayerEntranceCtrl=0x0710,
    JumpSwimTimer=0x0704 if False else 0x0704,
)

FIELDS = [
    'label', 'pad', 'W', 'L', 'A', 'OperMode', 'Task', 'GES', 'x24', 'xpg', 'xpos', 'xmf',
    'speed', 'xabs', 'state', 'yspd', 'yhigh', 'ypos', 'ymf', 'y24', 'chg', 'scroll',
    'screenleft', 'vscroll', 'areatype', 'alt', 'crouch', 'face', 'move', 'warpctrl',
    'savedpad', 'itc', 'screentimer', 'entrance',
]


def s8(v):
    return v - 256 if v >= 128 else v


def trace(path, f0, f1):
    fr = parse_fm2(path)
    nes = boot()
    rows = []
    for i, (_, m) in enumerate(fr):
        nes.controller = m
        nes.step()
        if i + 1 < f0 or i + 1 > f1:
            continue
        xpg, xpos, xmf = nes[A['X_Page']], nes[A['X_Pos']], nes[A['X_MoveForce']]
        x24 = (xpg << 16) | (xpos << 8) | xmf
        y24 = (nes[A['Y_High']] << 16) | (nes[A['Y_Pos']] << 8) | nes[A['Y_MoveForce']]
        rows.append(dict(
            label=i + 1, pad=m, W=nes[A['WorldNumber']], L=nes[A['LevelNumber']],
            A=nes[A['AreaNumber']], OperMode=nes[A['OperMode']],
            Task=nes[A['OperMode_Task']], GES=nes[A['GES']], x24=x24, xpg=xpg, xpos=xpos,
            xmf=xmf, speed=s8(nes[A['X_Speed']]), xabs=nes[A['XSpeedAbs']],
            state=nes[A['Player_State']], yspd=s8(nes[A['Y_Speed']]),
            yhigh=nes[A['Y_High']], ypos=nes[A['Y_Pos']], ymf=nes[A['Y_MoveForce']],
            y24=y24, chg=nes[A['ChangeAreaTimer']], scroll=nes[A['ScrollLock']],
            screenleft=nes[A['ScreenLeft']], vscroll=nes[A['VScroll']],
            areatype=nes[A['AreaType']], alt=nes[A['AltEntrance']],
            crouch=nes[A['Crouch']], face=nes[A['FacingDir']], move=nes[A['MovingDir']],
            warpctrl=nes[A['WarpZoneControl']], savedpad=nes[A['SavedPad']],
            itc=nes[A['IntervalTimerControl']], screentimer=nes[A['ScreenTimer']],
            entrance=nes[A['PlayerEntranceCtrl']],
        ))
    return rows


def phases(rows):
    """Split the trace at every (key, entrance-mode) change and report per-phase budget."""
    out = []
    cur = None
    prev = None
    for r in rows:
        key = (r['W'], r['L'], r['A'], r['OperMode'])
        if key != cur:
            out.append(dict(key=key, first=r['label'], rows=[]))
            cur = key
        out[-1]['rows'].append(r)
    return out


def report(rows):
    ps = phases(rows)
    print(f"{'key(W,L,A,mode)':>18} {'labels':>15} {'n':>4} {'x24 start':>10} {'x24 end':>10} "
          f"{'d px':>7} {'sum spd':>8} {'flat':>5} {'jump':>5} {'frozen':>6} {'back':>5}")
    for p in ps:
        rs = p['rows']
        n = len(rs)
        xs = [r['x24'] for r in rs]
        dx = xs[-1] - xs[0]
        sums = sum(r['speed'] for r in rs)
        flat = sum(1 for a, b in zip(xs, xs[1:]) if b == a)
        jump = sum(1 for r in rs if r['state'] != 0)
        back = sum(1 for a, b in zip(xs, xs[1:]) if b < a)
        frozen = sum(1 for r in rs if r['GES'] == 3 or r['OperMode'] != 1)
        print(f"{str(p['key']):>18} {str((p['first'], rs[-1]['label'])):>15} {n:>4} "
              f"{xs[0]:>10} {xs[-1]:>10} {dx / 256:>7.2f} {sums:>8} {flat:>5} {jump:>5} "
              f"{frozen:>6} {back:>5}")
    t0, t1 = rows[0]['label'], rows[-1]['label']
    print(f"total frames {t1 - t0 + 1} (labels {t0}..{t1})")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--movie', default=os.path.join(ROM, '..', 'happylee_4m54_032_official.fm2'))
    ap.add_argument('--f0', type=int, default=6400)
    ap.add_argument('--f1', type=int, default=7800)
    ap.add_argument('--csv', default=os.path.join(ROM, '..', '.cache', 'trace42.csv'))
    args = ap.parse_args()
    rows = trace(args.movie, args.f0, args.f1)
    os.makedirs(os.path.dirname(args.csv), exist_ok=True)
    with open(args.csv, 'w', encoding='utf-8', newline='\n') as fh:
        fh.write(','.join(FIELDS) + '\n')
        for r in rows:
            fh.write(','.join(str(r[k]) for k in FIELDS) + '\n')
    report(rows)
    print('csv ->', args.csv)


if __name__ == '__main__':
    main()
