"""Cross-check the Python horizontal model against the Lean transcription.

`NesMario/Endgame/Horizontal.lean` transcribes `X_Physics`, `ImposeFriction` and
`MoveObjectHorizontally` and prints a checksum over the room's finite domain
(`#eval crossCheck`, currently 791582306).  This script walks the same domain in the
same order through the model the DP actually uses (`accel_abs.latch` + `accel_abs.apply`)
and prints its checksum.  Equal checksums mean the DP's step function and the Lean
transcription agree on every state in the domain.  If either side changes, the numbers
diverge and this check fails loudly.
"""

from accel_abs import latch, apply, sign8, GROUND, AIR

B = 0x40
PADS = [0x00, 0x01, 0x02, 0x03, 0x40, 0x41, 0x42, 0x43]
MOD = 2147483647


def step_rom(spd, mf, state, facing, md, pad, rtmr):
    """`stepRom` without the facing/moving-dir updates, on the fixed-point pair."""
    V = ((spd & 0xFF) << 8) | mf
    lr = pad & 0x03
    xabs = abs(sign8(spd))
    mode = GROUND if state == 0 else AIR
    maxR, maxL, add, _ = latch(mode, lr, pad & B, rtmr, xabs, 0, facing, md, 8, 3)
    return apply(V, lr & 0x0F, add, maxR, maxL)


def domain():
    for sp in range(-40, 41):
        for mf in (0, 64, 128, 192, 240):
            for state in (0, 1):
                for facing in (1, 2):
                    for md in (1, 2):
                        for pad in PADS:
                            for rtmr in (0, 10):
                                if not ((pad & 0x03 == md) or state == 1):
                                    continue
                                if state == 0 and (pad & 0x0F) == 0:
                                    continue
                                yield sp, mf, state, facing, md, pad, rtmr


def main():
    acc = 1
    n = 0
    for sp, mf, state, facing, md, pad, rtmr in domain():
        V = step_rom(sp, mf, state, facing, md, pad, rtmr)
        acc = (acc * 31 + (16 * sign8(V >> 8) + (V & 0xFF)) + 7) % MOD
        n += 1
    print(f"states: {n}")
    print(f"checksum: {acc}")
    print("lean:     791582306")
    print("MATCH" if acc == 791582306 else "MISMATCH")


if __name__ == '__main__':
    main()
