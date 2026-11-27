"""The §7 two-regime profile, python side: same numbers as `NesMario/Endgame/Prof.lean`.

`speed += add` and `x += 16*(speed // 256)` with (cap 24*256, add 304) for the first `pre` frames,
then (cap 40*256, add 456).  No moveforce => the +1/+2 carry ramp is lost (note 98).
"""
GATE = 166656
PRE = (24 * 256, 304)
POST = (40 * 256, 456)


def dist(pre, n):
    v = x = 0
    for k in range(n):
        cap, add = PRE if k < pre else POST
        v = min(cap, v + add)
        x += 16 * (v // 256)
    return x


def first_cross(pre, cap_t=400):
    for t in range(cap_t + 1):
        if dist(pre, t) >= GATE:
            return t
    return None


if __name__ == '__main__':
    for pre in (0, 20, 21, 22, 23, 24, 25, 26, 30):
        print(f'prefix {pre:2d}: t277={dist(pre,277):6d} t278={dist(pre,278):6d} '
              f't279={dist(pre,279):6d}  first crossing {first_cross(pre)}')
