"""Reachability probe for the extracted vertical physics (scratch; see lemmodel.py)."""
JS = [0x20, 0x20, 0x1e, 0x28, 0x28, 0x0d, 0x04]
FS = [0x70, 0x70, 0x60, 0x90, 0x90, 0x0a, 0x09]
SP = [0xfc, 0xfc, 0xfc, 0xfb, 0xfb, 0xfe, 0xff]
MF0 = [0, 0, 0, 0, 0, 0x80, 0]


def signed(b):
    return b - 256 if b >= 128 else b


def step(S, M, D, down):
    t = D + M
    D2 = t % 256
    c = t // 256
    dPix = signed(S) + c
    M2 = (M + down) % 256
    c2 = (M + down) // 256
    S2 = (S + c2) % 256
    if signed(S2) >= 4 and M2 >= 128:
        S2, M2 = 4, 0
    return S2, M2, D2, dPix


def reach(y, down, n=2000):
    S, M, D = SP[y], MF0[y], 0
    seen = set()
    mx = mn = dmx = dmn = 0
    for _ in range(n):
        if (S, M, D) in seen:
            break
        seen.add((S, M, D))
        S, M, D, d = step(S, M, D, down)
        mx = max(mx, signed(S))
        mn = min(mn, signed(S))
        dmx = max(dmx, d)
        dmn = min(dmn, d)
    return mx, mn, dmn, dmx, len(seen)


for y in range(5):
    for f, name in ((JS[y], 'jump'), (FS[y], 'fall')):
        print(y, name, 'maxS minS dPix dPix states =', reach(y, f))

# exact apex for a held-A jump: start at (SP[y], MF0[y], 0) with down = JS[y]
# velocity model v = S + M/256 grows by down/256 each frame.
print()
print('apex (held A, jump force), frames until v>=0, rise px:')
for y in range(5):
    S, M, D = SP[y], MF0[y], 0
    rise = 0
    n = 0
    while signed(S) < 0 or (signed(S) == 0 and M == 0):
        S, M, D, d = step(S, M, D, JS[y])
        rise -= d
        n += 1
    print(y, 'v0=%d.%03d' % (signed(SP[y]), MF0[y]), 'down', JS[y],
          'frames', n, 'rise', rise, 'endS,M', signed(S), M)
