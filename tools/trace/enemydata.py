"""Static decoder for an SMB enemy-object stream (the table pointed at by EnemyDataAddrLO/HI).

This is a hand translation of `ProcessEnemyData $c144` .. `Inc2B $c25e` in
`.cache/smb.asm`, including the two special rows:

  row $0e  (`ParseRow0e $c231`)  checkpoint record, 3 bytes:
             (col<<4|$0e, AreaPointer, (WorldNumber<<5)|EntrancePage)
             only used when (b2>>5) == WorldNumber  (WorldNumber is 0-based: W1 = 0)
  row $0f  (page control)       3 bytes: (col<<4|$0f, page & $3f, unused)
             skipped when bit7 of the 2nd byte already set the page-select flag;
             in that case the byte IS an object (id = b1 & $3f) on the incremented page.
             Width 3 is measured, not assumed: `$c19f`/`$c1a2` do two `inc EnemyDataOffset`
             and `ProcLoopCommand` one more, and the emulator's `EnemyDataOffset` rests on
             ODD offsets from `$a105` (5, 7, 9, 11 for the four spawns of notes/57b §4).

Everything else is a 2-byte object: x = b0 & $f0, y = (b0 & $0f) << 4, id = b1 & $3f,
bit6 of b1 = "secondary hard mode only".

The ROM is an iNES image: PRG byte for CPU address A is file[16 + A - 0x8000].

Usage:
  python tools/trace/enemydata.py --addr 0xa105            # dump + decode
  python tools/trace/enemydata.py --addr 0xa105 --raw 24   # just the hex
"""
import argparse
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
ROM_PATH = os.path.join(ROOT, 'super-mario.nes')

# names straight out of the InitEnemyRoutines jump table at $c282 (+ HandleGroupEnemies $c71b)
NAMES = {
    0x00: 'Goomba/GreenKoopa? (NormalEnemy)',  # table entry 0 -> InitNormalEnemy
    0x01: 'GreenKoopa (NormalEnemy)',
    0x02: 'BuzzyBeetle (NormalEnemy)',
    0x03: 'RedKoopa',
    0x04: 'NoInitCode (inert)',
    0x05: 'HammerBro',
    0x06: 'Goomba (InitGoomba)',
    0x07: 'Bloober',
    0x08: 'BulletBill',
    0x09: 'NoInitCode (inert)',
    0x0a: 'CheepCheep',
    0x0b: 'CheepCheep(grey)',
    0x0c: 'Podoboo',
    0x0d: 'PiranhaPlant',
    0x0e: 'JumpingGPTroopa',
    0x0f: 'RedParatroopa',
    0x10: 'HorizFlySwimEnemy',
    0x11: 'Lakitu',
    0x12: 'EnemyFrenzy',
    0x13: 'NoInitCode (inert)',
    0x14: 'EnemyFrenzy',
    0x15: 'EnemyFrenzy',
    0x16: 'EnemyFrenzy',
    0x17: 'EnemyFrenzy',
    0x18: 'EndFrenzy',
    0x19: 'NoInitCode (inert)',
    0x1a: 'NoInitCode (inert)',
    0x1b: 'ShortFirebar',
    0x1c: 'ShortFirebar',
    0x1d: 'ShortFirebar',
    0x1e: 'ShortFirebar',
    0x1f: 'LongFirebar',
    0x20: 'NoInitCode (inert)',
    0x21: 'NoInitCode (inert)',
    0x22: 'NoInitCode (inert)',
    0x23: 'NoInitCode (inert)',
    0x24: 'InitBalPlatform  (lift)',
    0x25: 'InitVertPlatform (lift)',
    0x26: 'LargeLiftUp      (lift)',
    0x27: 'LargeLiftDown    (lift)',
    0x28: 'InitHoriPlatform (lift)',
    0x29: 'InitDropPlatform (lift)',
    0x2a: 'InitHoriPlatform (lift)',
    0x2b: 'PlatLiftUp       (lift)',
    0x2c: 'PlatLiftDown     (lift)',
    0x2d: 'InitBowser',
    0x2e: 'PwrUpJmp         (power-up object, idle until spawned)',
    0x2f: 'Setup_Vine',
    0x30: 'NoInitCode (inert)',
    0x31: 'NoInitCode (inert)',
    0x32: 'NoInitCode (inert)',
    0x33: 'NoInitCode (inert)',
    0x34: 'NoInitCode (inert)',
    0x35: 'InitRetainerObj',
    0x36: 'EndOFEnemyInitCode',
}

# group objects $37-$3e, HandleGroupEnemies $c71b
GROUP_NAMES = {
    0x37: 'Group Goomba x2', 0x38: 'Group Goomba x2 (high)',
    0x39: 'Group Goomba x3', 0x3a: 'Group Goomba x3 (high)',
    0x3b: 'Group GreenKoopaTroopa x2', 0x3c: 'Group GreenKoopaTroopa x2',
    0x3d: 'Group GreenKoopaTroopa x3', 0x3e: 'Group GreenKoopaTroopa x3',
}


def prg(rom, addr):
    return rom[16 + addr - 0x8000]


def name(eid):
    if eid in GROUP_NAMES:
        return GROUP_NAMES[eid]
    return NAMES.get(eid, '??')


def hexdump(rom, addr, n):
    out = []
    for i in range(0, n, 16):
        chunk = [prg(rom, addr + i + j) for j in range(min(16, n - i))]
        out.append('%04x: ' % (addr + i) + ' '.join('%02x' % b for b in chunk))
    return '\n'.join(out)


def decode(rom, addr, world=None):
    """Yield dicts describing every static record, exactly as ProcessEnemyData reads them."""
    p = addr
    page = 0
    page_sel = 0
    recs = []
    for _ in range(4096):
        b0 = prg(rom, p)
        if b0 == 0xff:
            recs.append(dict(off=p, kind='end', bytes=[0xff]))
            break
        row = b0 & 0x0f
        if row == 0x0e:
            b1, b2 = prg(rom, p + 1), prg(rom, p + 2)
            w = b2 >> 5
            recs.append(dict(off=p, kind='checkpoint', bytes=[b0, b1, b2],
                             area_ptr=b1, entrance_page=b2 & 0x1f, world=w,
                             active=(world is None or w == world)))
            p += 3
            page_sel = 0
            continue
        b1 = prg(rom, p + 1)
        if (b1 & 0x80) and not page_sel:
            page_sel = 1
            page = (page + 1) & 0xff
        if row == 0x0f and not page_sel:
            page = b1 & 0x3f
            page_sel = 1
            b2 = prg(rom, p + 2)
            recs.append(dict(off=p, kind='page', bytes=[b0, b1, b2], page=page))
            p += 3
            continue
        eid = b1 & 0x3f
        recs.append(dict(off=p, kind='object', bytes=[b0, b1], page=page,
                         x=b0 & 0xf0, y=(b0 & 0x0f) << 4, id=eid,
                         hard_only=bool(b1 & 0x40), name=name(eid),
                         is_lift=(0x24 <= eid <= 0x2c)))
        p += 2
        page_sel = 0
    return recs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--rom', default=ROM_PATH)
    ap.add_argument('--addr', type=lambda s: int(s, 0), default=0xa105)
    ap.add_argument('--world', type=int, default=3,
                    help='0-based WorldNumber, for checkpoint filtering (W4 = 3)')
    ap.add_argument('--raw', type=int, default=0, help='only hexdump this many bytes')
    a = ap.parse_args()
    with open(a.rom, 'rb') as fh:
        rom = fh.read()
    print('ROM %s  PRG bytes %d (addr $8000 maps to file offset 16)' % (a.rom, len(rom) - 16))
    if a.raw:
        print(hexdump(rom, a.addr, a.raw))
        return 0
    print(hexdump(rom, a.addr, 27))
    print()
    hdr = ('%-7s %-13s %-9s %4s %4s %4s %4s %-5s' %
           ('offset', 'raw', 'page', 'x', 'y', 'id', 'col', 'flag') + ' name')
    print(hdr)
    print('-' * len(hdr))
    for r in decode(rom, a.addr, a.world):
        raw = ' '.join('%02x' % b for b in r['bytes'])
        if r['kind'] == 'end':
            print('%-7s %-13s END OF DATA (terminator)' % ('$%04x' % r['off'], raw))
        elif r['kind'] == 'page':
            print('%-7s %-13s page control -> page %d (%d)' %
                  ('$%04x' % r['off'], raw, r['page'], 16 * r['page']))
        elif r['kind'] == 'checkpoint':
            print('%-7s %-13s CHECKPOINT area_ptr=$%02x entrance_page=%d world=%d %s' %
                  ('$%04x' % r['off'], raw, r['area_ptr'], r['entrance_page'],
                   r['world'], '' if r['active'] else '(other world, ignored)'))
        else:
            print('%-7s %-13s %4d %4d %4d  $%02x %4d %-5s %s' %
                  ('$%04x' % r['off'], raw, r['page'], r['x'], r['y'], r['id'],
                   r['x'] // 16, 'hard' if r['hard_only'] else '',
                   r['name']))
    objs = [r for r in decode(rom, a.addr, a.world) if r['kind'] == 'object']
    lifts = [r for r in objs if r['is_lift']]
    print('\n%d object records; %d with lift/platform id ($24-$2c); %d hard-mode-only' %
          (len(objs), len(lifts), sum(1 for r in objs if r['hard_only'])))
    for r in lifts:
        print('  lift at $%04x x=%d page=%d id=$%02x %s' %
              (r['off'], r['x'], r['page'], r['id'], r['name']))
    return 0


if __name__ == '__main__':
    sys.exit(main())
