"""Per-frame dump of the six sprite-object slots of the enemy object buffer.

Written to identify the sprite that sits on Mario during the 4-2 stall
(movie frames ~6785-6842) and to classify it.  Everything is read straight out of
RAM through cynes; no assumptions about the ROM beyond the arrays below.

Slot geometry, from the equates in `.cache/smb.asm`:

  The six enemy slots are indexed by `ObjectOffset` ($08, 0..5) and are *separate*
  from the player object; the ROM simply aliases every SprObject array one byte
  higher for enemies (SprObject_* = 7 entries, index 0 = player, indices 1..6 =
  enemy slots 0..5):

    SprObject_PageLoc   $6d   Enemy_PageLoc   $6e  -> slot s at $006e+s
    SprObject_X_Pos     $86   Enemy_X_Position $87 -> slot s at $0087+s
    SprObject_X_Speed   $57   Enemy_X_Speed    $58 -> slot s at $0058+s
    SprObject_Y_HighPos $b5   Enemy_Y_HighPos  $b6 -> slot s at $00b6+s
    SprObject_Y_Pos     $ce   Enemy_Y_Position $cf -> slot s at $00cf+s
    SprObject_Y_Speed   $9f   Enemy_Y_Speed    $a0 -> slot s at $00a0+s
    SprObject_MovingDir $45   Enemy_MovingDir  $46 -> slot s at $0046+s
    SprObject_Rel_XPos  $03ad Enemy_Rel_XPos   $03ae -> slot s at $03ae+s
    SprObject_Rel_YPos  $03b8 Enemy_Rel_YPos   $03b9 -> slot s at $03b9+s
    SprObject_X_MoveForce $0400 Enemy_X_MoveForce $0401 -> slot s at $0401+s
    SprObject_Y_MoveForce $0433 Enemy_Y_MoveForce $0434 -> slot s at $0434+s
    Enemy_Flag $0f+s, Enemy_ID $16+s, Enemy_State $1e+s, Enemy_BoundBoxCtrl $049a+s,
    Enemy_SprAttrib $03c5+s, EnemyOffscrBitsMasked $03d8+s, Enemy_SprDataOffset $06e5+s

  Verified by hand at frame 6856, when a 3-goomba group occupies slots 0-2:
  flags $0f-$11 = 01 01 01, IDs $16-$18 = 06 06 06, SprObject_X $87-$89 =
  178/201/225, SprObject_X_MoveForce $0401-$0403 = $80 on the frames the goombas
  step left, while the player object (SprObject index 0) reads x=$86, X_Speed=$57,
  X_MoveForce=$0400 -- so slot 0 is the player's *neighbour*, not the player.

  Move forces are ONE byte per object (a 1/256-pixel fraction, stride 1, offsets as
  above); position is `page<<16 | x<<8 | force`, a 24-bit fixed point.  Witness: the
  three goombas above all step 0.5 px/frame with force $80, and the walking player
  alternates $20/$a0 at $0400.

  globals
    ObjectOffset $08, Player_State $1d, PlayerFacingDir $33, CrouchingFlag $0714,
    PowerUpType $39, EnemyData $e9/$ea, EnemyDataOffset $0739,
    EnemyObjectPageLoc $073a, EnemyObjectPageSel $073b, AreaPointer $0750,
    AreaType $074e, AreaNumber $0760, WorldNumber $075f, LevelNumber $075c,
    CurrentPageLoc $0725, ScreenLeft_X_Pos $071c, ScreenRight_X_Pos $071d,
    ScreenRight_PageLoc $071b, PrimaryHardMode $076a, SecondaryHardMode $06cc,
    SideCollisionTimer $0785, Player_CollisionBits $0490,
    GameEngineSubroutine $0e, OperMode $0770, AltEntranceControl $0752,
    PlatformCollisionFlag $03a2, Block_ResidualCounter $03f0

Cell conventions: positions are printed as 24-bit fixed point, 1/256 pixel.  x24 =
page<<16 | x<<8 | subpixel, so 114688 = page 1, x 192, subpixel 0 = world x 448.000.
y24 = y<<8 | subpixel (Y_HighPos is a separate 0/1 flag, printed as `yhi`).  Speeds
are signed bytes (1/16 pixel per frame); SPR is the OAM data offset.

Usage
  python tools/trace/sprite_trace.py --f0 6600 --f1 7150 --spawns
  python tools/trace/sprite_trace.py --f0 6770 --f1 6860            # table
  python tools/trace/sprite_trace.py --f0 6600 --f1 7150 --csv .cache/sprites42.csv
"""
import argparse
import io
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from replay import boot, ROM  # noqa: E402
from fm2 import parse_fm2  # noqa: E402

NSLOT = 6
# byte-per-slot arrays, bases are the Enemy_* equates: `Enemy_X,x` = base + x.
# The player is slot 0 and has its own aliases one byte BELOW the enemy ones
# (Player_PageLoc $6d vs Enemy_PageLoc $6e, Player_X_Position $86 vs $87, ...).
SLOT_BASES = dict(
    flag=0x0f, id=0x16, state=0x1e, page=0x6e, x=0x87, xs=0x58,
    yhi=0xb6, y=0xcf, ys=0xa0, dir=0x46, bbox=0x049a, attrib=0x03c5,
    offscr=0x03d8, spr=0x06e5, rx=0x03ae, ry=0x03b9,
)
# the player object is index 0 of the same SprObject arrays: one byte lower
PLAYER_BASES = dict(page=0x6d, x=0x86, xs=0x57, yhi=0xb5, y=0xce, ys=0x9f,
                    dir=0x45, state=0x1d, attrib=0x03c4, rx=0x03ad, ry=0x03b8,
                    walk=0x0700, xmf=0x0400, ymf=0x0433)
# one byte per object (1/256 px): enemy slot s -> $0401+s / $0434+s
SLOT_WIDE = dict(xmf=0x0401, ymf=0x0434)

GLOBALS = dict(
    AreaPointer=0x0750, AreaType=0x074e, AreaNumber=0x0760, WorldNumber=0x075f,
    LevelNumber=0x075c, CurrentPageLoc=0x0725, EnemyDataOffset=0x0739,
    EnemyObjectPageLoc=0x073a, EnemyObjectPageSel=0x073b,
    ScreenLeft_X_Pos=0x071c, ScreenRight_X_Pos=0x071d,
    ScreenRight_PageLoc=0x071b, PrimaryHardMode=0x076a,
    SecondaryHardMode=0x06cc, PowerUpType=0x39, SideCollisionTimer=0x0785,
    CollisionBits=0x0490, GES=0x0e, OperMode=0x0770, ObjectOffset=0x08,
    PlatformCollisionFlag=0x03a2, AltEntranceControl=0x0752,
    Player_State=0x1d, Player_MovingDir=0x45, PlayerFacingDir=0x33,
    CrouchingFlag=0x0714, Block_ResidualCounter=0x03f0,
    EnemyDataL=0x0e9, EnemyDataH=0x0ea,
)


def s8(v):
    return v - 256 if v >= 128 else v


def slot_fields(nes, s):
    out = {k: nes[base + s] for k, base in SLOT_BASES.items()}
    out['xmf'] = nes[SLOT_WIDE['xmf'] + s]
    out['ymf'] = nes[SLOT_WIDE['ymf'] + s]
    return out


def player_fields(nes):
    out = {k: nes[a] for k, a in PLAYER_BASES.items()}
    out['flag'] = 1               # the player always "exists"
    out['id'] = 0
    return out


def x24(f):
    """page<<16 | x<<8 | subpixel -- 114688 = page 1, x 192, subpixel 0 (world 448.000)."""
    return (f['page'] << 16) | (f['x'] << 8) | f['xmf']


def y24(f):
    """y<<8 | subpixel -- the vertical position inside the playfield, 1/256 px.

    SprObject_Y_HighPos ($b5/$b6) is NOT a high byte of this value: it is a 0/1 flag
    ("above the top of the screen" / on-screen) and is printed separately as `yhi`.
    """
    return (f['y'] << 8) | f['ymf']


def ctx(nes):
    return {k: nes[a] for k, a in GLOBALS.items()}


TAB_COLS = ['frame', 'pad', 'AreaPtr', 'AreaType', 'PwrUp', 'EnemyData', 'EDOfs',
            'EOPage', 'EOSel', 'ObjOfs', 'ScrLeft', 'ScrRight', 'ScrRightPg',
            'MarX24', 'MarY24', 'MarYHi', 'MarXS', 'MarYS', 'MarState', 'ScT', 'CollBits',
            'GES', 'PlatFlag']
SLOT_COLS = ['flag', 'id', 'state', 'x24', 'y24', 'yhi', 'xs', 'ys', 'dir',
             'bbox', 'attr', 'spr', 'off']


def table_row(f, m, c, pl, slots, interest):
    mar = pl
    cells = ['%d' % f, '0x%02x' % m, '0x%02x' % c['AreaPointer'], '%d' % c['AreaType'],
             '%d' % c['PowerUpType'],
             '%04x' % ((c['EnemyDataH'] << 8) | c['EnemyDataL']),
             '%d' % c['EnemyDataOffset'], '%d' % c['EnemyObjectPageLoc'],
             '%d' % c['EnemyObjectPageSel'], '%d' % c['ObjectOffset'],
             '%d' % c['ScreenLeft_X_Pos'], '%d' % c['ScreenRight_X_Pos'],
             '%d' % c['ScreenRight_PageLoc'], '%d' % x24(mar), '%d' % y24(mar),
             '%d' % mar['yhi'],
             '%d' % s8(mar['xs']), '%d' % s8(mar['ys']), '%d' % mar['state'],
             '0x%02x' % c['SideCollisionTimer'], '0x%02x' % c['CollisionBits'],
             '%d' % c['GES'], '0x%02x' % c['PlatformCollisionFlag']]
    for s in interest:
        fl = slots[s]
        cells += ['%d' % fl['flag'], '0x%02x' % fl['id'], '%d' % fl['state'],
                  '%d' % x24(fl), '%d' % y24(fl), '%d' % fl['yhi'], '%d' % s8(fl['xs']),
                  '%d' % s8(fl['ys']), '%d' % fl['dir'], '%d' % fl['bbox'],
                  '0x%02x' % fl['attrib'], '0x%02x' % fl['spr'], '0x%02x' % fl['offscr']]
    return cells


def run(f0, f1, movie):
    frames = parse_fm2(movie)
    nes = boot()
    prev = [0] * NSLOT
    prevf = [None] * NSLOT
    rows, spawns = [], []
    for i, (_, m) in enumerate(frames):
        f = i + 1
        nes.controller = m
        nes.step()
        if f > f1:
            break
        if f < f0:
            continue
        c = ctx(nes)
        pl = player_fields(nes)
        slots = [slot_fields(nes, s) for s in range(NSLOT)]
        for s in range(NSLOT):
            now = slots[s]['flag']
            if now and not prev[s]:
                fl = slots[s]
                spawns.append(dict(frame=f, slot=s, what='SPAWN', id=fl['id'],
                                   page=fl['page'], x=fl['x'], x24=x24(fl),
                                   yhi=fl['yhi'], y=fl['y'], y24=y24(fl),
                                   state=fl['state'], attrib=fl['attrib']))
            elif prev[s] and not now:
                spawns.append(dict(frame=f, slot=s, what='DESPAWN',
                                   id=prevf[s]['id'], page=prevf[s]['page'],
                                   x=prevf[s]['x'], x24=x24(prevf[s]),
                                   y24=y24(prevf[s]), state=prevf[s]['state']))
            prev[s] = now
            prevf[s] = slots[s]
        rows.append((f, m, c, pl, slots))
    return rows, spawns


def main():
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    ap = argparse.ArgumentParser()
    ap.add_argument('--movie',
                    default=os.path.join(root, 'happylee_4m54_032_official.fm2'))
    ap.add_argument('--f0', type=int, default=6740)
    ap.add_argument('--f1', type=int, default=6920)
    ap.add_argument('--slots', type=int, nargs='+', default=list(range(NSLOT)),
                    help='enemy slots to print (default all 6); the player is Mar*')
    ap.add_argument('--spawns', action='store_true', help='spawn/despawn log only')
    ap.add_argument('--csv', default=None, help='also write the table as UTF-8 CSV')
    a = ap.parse_args()

    rows, spawns = run(a.f0, a.f1, a.movie)

    if a.spawns:
        for e in spawns:
            if e['what'] == 'SPAWN':
                print("frame %5d slot %d SPAWN   id=0x%02x page=%d x=%3d "
                      "world_x=%.3f yhi=%d y=%3d world_y=%.3f state=%d attrib=0x%02x"
                      % (e['frame'], e['slot'], e['id'], e['page'], e['x'],
                         e['x24'] / 256.0, e['yhi'], e['y'],
                         e['y24'] / 256.0, e['state'], e['attrib']))
            else:
                print("frame %5d slot %d DESPAWN was id=0x%02x page=%d x=%3d "
                      "state=%d y=%d"
                      % (e['frame'], e['slot'], e['id'], e['page'], e['x'],
                         e['state'], e['y24'] >> 8))
        return 0

    header = TAB_COLS + ['s%d_%s' % (s, c) for s in a.slots for c in SLOT_COLS]
    width = [9] * len(header)
    print(' '.join(h.rjust(w) for h, w in zip(header, width)))
    print(' '.join('-' * w for w in width))
    out = []
    for f, m, c, pl, slots in rows:
        cells = table_row(f, m, c, pl, slots, a.slots)
        print(' '.join(x.rjust(w) for x, w in zip(cells, width)))
        out.append(cells)

    if a.csv:
        with io.open(a.csv, 'w', encoding='utf-8', newline='') as fh:
            fh.write(','.join(header) + '\n')
            for r in out:
                fh.write(','.join(r) + '\n')
        print('\nwrote %s (%d frames)' % (a.csv, len(out)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
