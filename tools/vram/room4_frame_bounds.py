"""Check Room4Simulation.FrameBounds using all one-byte alternatives from each movie
ramp prefix, then check the unmodified movie through the pipe. No projected-state merges.
Also replay a regression for fractional speed and seeded random ramp branches.
These are falsification tests, not a proof for unvisited prefixes.
"""
import random

from room4_probe import C, R4_ENTRY, entry_emu


def motion(r):
    s = int(r[0x57])
    vel = 256*s + int(r[0x705]) if s < 128 else 0
    return vel, 152 * (r[0x33] != r[0x45])


def check(t, before, pad, after):
    v, c = before
    w, d = after
    if (w // 256 > 24 or (t < 29 and w > max(304, v + c + 152)) or
            (t < 17 and v < 2816 and d and w > max(min(559, 152*(t+2)), v))):
        raise ValueError(f't={t} pad={pad:02x} (velocity, credit): {before} -> {after}')


def main():
    emu, pads = entry_emu(), C.pads()
    entry = emu.save()
    assert motion(emu.ram())[0] == 0
    for t in range(696):
        before = motion(emu.ram())
        if t < 30:
            saved = emu.save()
            for pad in range(256):
                emu.load(saved)
                emu.step(pad)
                check(t, before, pad, motion(emu.ram()))
            emu.load(saved)
        pad = pads[R4_ENTRY + t]
        emu.step(pad)
        check(t, before, pad, motion(emu.ram()))
    def branch(seq):
        emu.load(entry)
        before = motion(emu.ram())
        for t, pad in enumerate(seq):
            emu.step(pad)
            after = motion(emu.ram())
            try:
                check(t, before, pad, after)
            except ValueError as err:
                raise ValueError(f'{err}; prefix={bytes(seq[:t+1]).hex()}') from err
            before = after
        return before

    # Mismatch persists as speed rises above 304: regression for the old skid bound.
    assert branch(bytes.fromhex('018203c00107')) == (456, 152)
    rng = random.Random(843)
    for _ in range(1200):
        branch([rng.choice((1,1,1,1,1,1,2,3,0)) |
                rng.choice((0,0,0,128,64,192,rng.randrange(256) & 252)) for _ in range(30)])
    print('FrameBounds passed: 30 x 256 one-frame alternatives, 696 movie frames, '
          'fraction regression, 1200 x 30 random ramp frames (seed 843)')


if __name__ == '__main__':
    main()
