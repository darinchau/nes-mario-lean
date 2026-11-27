"""Dump the block buffers of 8-4.5 at a few frames, to read off the world-column mapping."""
import sys, os
sys.path.insert(0, os.path.join(os.getcwd(), 'tools/endgame'))
from common import pads, Emu, RAM as R

emu = Emu(); ps = pads()
SRx = R['ScreenRight_X_Pos']
want = {17595, 17650, 17700, 17760, 17820, 17860}
for i in range(17870):
    if i in want:
        page, px, mf = emu.nes[0x6d], emu.nes[0x86], emu.nes[0x400]
        print('--- frame', i, 'page', page, 'px', px, 'mf', mf, 'y', emu.nes[0xce],
              'state', emu.nes[0x1d], 'ScreenRight', emu.nes[SRx],
              'x24', page*65536+px*256+mf)
        for name, base in (('B1', 0x500), ('B2', 0x5d0)):
            for row in (9, 10, 11, 12):
                cells = [emu.nes[base + c + row*16] for c in range(16)]
                print(' ', name, 'row', row, ':', ' '.join('%02x' % v for v in cells))
    emu.step(ps[i])
