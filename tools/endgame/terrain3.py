"""Per-frame terrain check: is the block buffer consistent with the physics?

The block buffers are *streamed* by the area parser as the screen scrolls, so a single dump is
stale for every frame whose page has changed -- comparing a frame-`17600` dump against a frame
`17800` standing position reports "no floor" for terrain that is genuinely there.  Dumping the
active buffer **per frame** fixes that, and turns the terrain question into a closed-loop test:

    the foot cell is solid  <=>  the game says the player is grounded

`DoFootCheck` (`$dcf6`) tests the cell at `(x + X_Adder, y + Y_Adder)`; `LandPlyr` snaps
`y &= $f0` and sets `Player_State := 0`.  So on every frame whose *previous* frame ended
grounded, that cell must be non-zero, and on frames spent airborne it generally is zero.
"""

import json
import os

import accel_abs as A
import terrain2 as T

CACHE = os.path.join(os.path.dirname(__file__), '..', '..', '.cache', 'endgame')
PER_FRAME = os.path.join(CACHE, 'terrain_frames.json')


def per_frame():
    from common import Emu, pads
    ps = pads()
    emu = Emu()
    out = []
    for f in range(len(ps)):
        page = int(emu.nes[0x6D])
        active = T.BUF1 if (page & 1) == 0 else T.BUF2
        buf = [int(emu.nes[active + i]) for i in range(208)]
        out.append({'frame': f, 'page': page, 'x': int(emu.nes[0x86]),
                    'y': int(emu.nes[0xCE]), 'state': int(emu.nes[0x1D]),
                    'buf': buf})
        emu.step(ps[f])
    json.dump(out, open(PER_FRAME, 'w'))
    return out


def load_frames():
    return json.load(open(PER_FRAME))


def main():
    frames = load_frames() if os.path.exists(PER_FRAME) else per_frame()
    rows = A.load_csv()
    f0 = 17587            # frame the room entry state is read on
    solid_grounded = solid_air = zero_grounded = zero_air = 0
    bad = []
    for i, r in enumerate(rows):
        fr = frames[f0 + i]
        m, row, col = T.cell(fr['buf'], fr['x'], fr['y'] + 13)
        grounded = r['state'] == 0
        if m:
            solid_grounded += grounded
            solid_air += (not grounded)
        else:
            zero_grounded += grounded
            zero_air += (not grounded)
        if grounded and not m:
            bad.append((i, 17587 + i, r['x24'], r['ypos'], row, col))
    print(f'grounded frames with solid foot cell : {solid_grounded}')
    print(f'grounded frames with empty foot cell : {zero_grounded}')
    print(f'airborne frames with solid foot cell : {solid_air}')
    print(f'airborne frames with empty foot cell : {zero_air}')
    print(f'violations (grounded && empty): {len(bad)}')
    for b in bad[:12]:
        print('   idx', b)


if __name__ == '__main__':
    main()
