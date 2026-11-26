"""Generate projected normal-room transitions for the Lean WaterPathGate, plus a scope check.
Usage: python tools/vram/room4_water_paths.py .cache/room4-paths.txt
       lake env lean --run tools/vram/WaterPathGate.lean .cache/room4-paths.txt
"""
import sys
from room4_frame_bounds import C, R4_ENTRY, entry_emu


def project(r):
    return (256 * int(r[0x57]) + int(r[0x705]), r[0x700], r[0x33], r[0x45], r[0x703])


def main(path):
    emu, movie = entry_emu(), C.pads()
    assert project(emu.ram()) == (0, 0, 1, 0, 0)
    rows = set()

    def move(before, pad):
        emu.step(pad)
        r = emu.ram()
        rows.add((*before, pad, int(r[0x6fc]), *project(r)))

    for t in range(696):
        r = emu.ram()
        assert r[0x74e] == 0 and r[0xe] == 8
        before = project(r)
        if t < 30:
            state = emu.save()
            for pad in range(256):
                emu.load(state)
                move(before, pad)
            emu.load(state)
        move(before, movie[R4_ENTRY + t])
    assert emu.ram()[0xe] == 2
    with open(path, 'w', encoding='ascii') as out:
        for row in sorted(rows):
            print(*row, file=out)
    print(len(rows), 'distinct input/output observations')

    # Literal unrestricted prefix theorem is false; no RAM pokes or resets.
    for n in range(697, 899):
        emu.step(0x41)
        r = emu.ram()
        if 24 < r[0x57] < 128:
            print(f'first post-exit cap violation n={n}, AreaType={r[0x74e]}, speed={r[0x57]}')
            assert (n, r[0x74e], r[0x57]) == (898, 3, 25)
            break
    else:
        raise AssertionError('expected cap violation')


if __name__ == '__main__':
    main(sys.argv[1])
