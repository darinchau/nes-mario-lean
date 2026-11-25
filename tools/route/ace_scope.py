"""Replay the BizHawk game-end/ACE movie and find which level the glitch is triggered in.

Why: the 4-2 lower bound is only meaningful if the ACE route is out of scope, so we need to know
where the game-end glitch actually fires and what it needs. `SMB_GameEndGlitch_ACE_TAS.bk2` is a
BizHawk v2.0.0 movie (NesHawk core) whose Input Log uses the columns
`LogKey|Power|P1 Up|P1 Down|P1 Left|P1 Right|P1 Start|P1 Select|P1 B|P1 A|...`.

Usage: python tools/route/ace_scope.py [--every 60]
"""
import argparse
import os
import sys
import zipfile

sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..'))
from replay import boot, ROM  # noqa: E402

A = dict(GES=0x000e, OperMode=0x0770, WorldNumber=0x075f, LevelNumber=0x075c,
         AreaNumber=0x0760, Y_Pos=0x00ce, X_Pos=0x0086, X_Page=0x006d,
         OperMode_Task=0x0772, ScreenRight_X=0x071e, Vine_Flag=0x073a,
         Enemy_ID=0x0016, Player_State=0x001d)

# BizHawk column order after LogKey/Power: Up Down Left Right Start Select B A
BIT = dict(UP=0x08, DOWN=0x04, LEFT=0x02, RIGHT=0x01, START=0x10, SELECT=0x20, B=0x40, A=0x80)
COLS = ['Up', 'Down', 'Left', 'Right', 'Start', 'Select', 'B', 'A']


def load(path):
    z = zipfile.ZipFile(path)
    txt = z.read('Input Log.txt').decode('utf-8', 'replace').splitlines()
    hi = txt.index(next(l for l in txt if l.startswith('LogKey:')))
    rows = [l.split('|') for l in txt[hi + 1:] if l.strip()]
    pads = []
    for r in rows:
        m = 0
        # row layout: '' | 2-char LogKey flags | 8-char P1 buttons | 8-char P2 buttons
        p1 = r[2] if len(r) > 2 else '........'
        for i, name in enumerate(COLS):
            v = p1[i] if i < len(p1) else '.'
            if v not in ('.', '', ' '):
                m |= BIT[name.upper()]
        pads.append(m)
    return pads


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--movie', default=os.path.join(ROM, '..', 'SMB_GameEndGlitch_ACE_TAS.bk2'))
    ap.add_argument('--every', type=int, default=60)
    args = ap.parse_args()
    pads = load(args.movie)
    print(f'{len(pads)} movie frames')
    nes = boot()
    prev = None
    last = 0
    for i, m in enumerate(pads):
        nes.controller = m
        nes.step()
        st = (nes[A['OperMode']], nes[A['WorldNumber']], nes[A['LevelNumber']], nes[A['AreaNumber']],
              nes[A['GES']])
        if st != prev:
            print(f'{i + 1:>6} op={st[0]} W{st[1] + 1}-{st[2] + 1} A{st[3]} ges={st[4]:>2} '
                  f'x={nes[A["X_Page"]] * 256 + nes[A["X_Pos"]]} y={nes[A["Y_Pos"]]}')
            prev = st
            last = i + 1
    print(f'last state change at frame {last}; total {len(pads)}')


if __name__ == '__main__':
    main()
