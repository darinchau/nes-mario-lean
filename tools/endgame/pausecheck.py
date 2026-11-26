"""Is a pause span a gameplay no-op?

For random unpaused sequences S1, S2 and a pause span [0x10] + (idle|same) ... + [0x10]
(unpause), compare the PROBE registers (player motion, mode, timers that gate logic)
after ``S1+S2`` with ``S1+pause+S2+unpause``.  Pause only *delays* game frames, so the
gameplay registers must agree; the NMI-level counters ($0002-$0003, sound, OAM shadow,
PPU) may differ, which is why they are not in PROBE.

Also checks that no pause-only trajectory reaches the end-game goal from a state that
does not already satisfy it.
"""
import random
import sys

sys.path.insert(0, 'tools')
from endgame import common as C
from search import nes as N
from search.nes import Emu

w = C.window(17835, 17867)
emu = Emu()
START = 0x10
NOPAUSE = [p for p in range(256) if not (p & 0x30)]
rng = random.Random(1)


def probe(st):
    return {k: st[N.RAM_OFF + a] for k, a in C.PROBE.items()}


def play(st, pads):
    emu.load(st)
    for p in pads:
        emu.step(p)
    return emu.save()


def cmp(st, pads_a, pads_b):
    a, b = probe(play(st, pads_a)), probe(play(st, pads_b))
    return {k: (a[k], b[k]) for k in a if a[k] != b[k]}


bad = 0
trials = 0
for _ in range(150):
    f = rng.choice([x for x in range(17835, 17866)])
    s1 = [rng.choice(NOPAUSE) for _ in range(rng.randint(1, 3))]
    s2 = [rng.choice(NOPAUSE) for _ in range(rng.randint(1, 3))]
    plain = s1 + s2
    hold = rng.randint(0, 4)
    cycle = [START] + [0x00] * hold + [START]          # pause, hold, unpause
    d = cmp(w[f], plain, s1 + cycle + s2)
    trials += 1
    if d:
        bad += 1
        if bad <= 5:
            print('f%d %-28s +%d idle -> %s' % (f, plain, hold, d))

print('pause+unpause inserted: %d/%d sequences differ in PROBE' % (bad, trials))

ng = 0
for f in range(17835, 17866):
    st = w[f]
    if C.is_axe_end(st):
        continue
    for p in range(256):
        if not (p & 0x30):
            continue
        if C.is_axe_end(play(st, [p, 0x00] + [p] * 6)):
            ng += 1
print('pause-only trajectories reaching the goal: %d' % ng)
