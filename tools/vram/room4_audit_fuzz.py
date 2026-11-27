"""Fuzz the ROM against `Room4WaterStep.update`: hunt for a frame where NO `Input`
(exhaustive 160-class domain) explains the projected 5-byte transition.

Every violation is a concrete controller replay that breaks the `bounds_of_paths`
hypothesis `paths`.  Each hit reports the pad, the 5-byte transition, the model's
reachable set, and a full RAM diff (which names the omitted writer by address).

Read-only for tracked files.  Usage (repo root):
    PYTHONUTF8=1 python .cache/audit_fuzz.py --policy hold_left --frames 695
    PYTHONUTF8=1 python .cache/audit_fuzz.py --policy random --episodes 40 --seed 1
"""
import argparse
import os
import random
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'tools'))

from search.nes import Emu, R, L, A, B, START   # noqa: E402
from endgame import common as C                # noqa: E402

ENTRY = 16719
ENTRY_STATE = os.path.join(ROOT, '.cache', 'r4_entry.npy')

X_SPEED, X_MOVEFORCE, XABS, FACE, MDIR, RUNSPD = 0x57, 0x0705, 0x0700, 0x33, 0x45, 0x0703


def hi(w):
    return (w >> 8) & 0xFF


def frac(w):
    return w & 0xFF


def abs8(b):
    return (256 - b) & 0xFF if b & 0x80 else b


def update(a, pad, collision, ground, suppress, arrest):
    sf, ab, face, direc, running = a
    single = 208 if (running != 0 or ab >= 33) else 152
    adder = single if face == direc else single + single
    raw = pad & 3
    lr = 0 if suppress else raw
    skid = (pad & 127) != 0 and raw != direc and ab < 11
    old = 0 if skid else sf
    f = lr if lr != 0 else face
    d = face if skid else direc
    mask = lr & collision
    impose = ground or lr != 0
    right = (mask & 1) != 0 or (mask == 0 and (old & 0x8000) != 0)
    if (not impose) or (mask == 0 and hi(old) == 0):
        moved = old
    else:
        w = (old + adder) & 0xFFFF if right else (old - adder) & 0xFFFF
        cap = 16 if ground else 24
        if right:
            s = hi(w) if ((hi(w) - cap) & 0xFF) & 0x80 else cap
        else:
            s = ((-cap) & 0xFF) if (((hi(w) + cap) & 0xFF) & 0x80) else hi(w)
        moved = (s << 8) | frac(w)
    speed = hi(moved)
    absp = abs8(speed) if impose else ab
    direc2 = d if speed == 0 else (2 if speed & 0x80 else 1)
    running2 = ab if ab >= 28 else (0 if (pad & 127) != 0 and raw == direc else running)
    return ((frac(moved) if arrest else moved), absp, f, direc2, running2)


def all_inputs():
    """Every reachable-class argument tuple: (pad, collision, ground, suppress, arrest)."""
    out = []
    for raw in (0, 1, 2, 3):
        pads = (raw,) if raw == 0 else (raw, raw | 0x04, raw | 0x40, raw | 0x80, raw | 0xC4)
        for pad in pads:
            for collision in range(4):
                if collision & ~raw:
                    continue
                for ground in (0, 1):
                    for suppress in (0, 1):
                        for arrest in (0, 1):
                            out.append((pad, collision, ground, suppress, arrest))
    return out


INPUTS = all_inputs()


def reachable(a):
    out = {a}
    for args in INPUTS:
        out.add(update(a, *args))
    return out


def proj(ram):
    return ((ram[X_SPEED] << 8) | ram[X_MOVEFORCE], ram[XABS], ram[FACE], ram[MDIR], ram[RUNSPD])


POLICIES = {
    'hold_left': lambda t: L,
    'hold_right': lambda t: R,
    'hold_left_a': lambda t: L | A,
    'hold_right_b': lambda t: R | B,
    'hold_both': lambda t: L | R,
    'pump_left': lambda t: L if (t // 8) % 2 == 0 else 0,
    'pump_right': lambda t: R if (t // 8) % 2 == 0 else 0,
}


def random_pad(rng):
    return rng.choice([0, R, L, R | L, A, R | A, L | A, B, R | B, L | B,
                       A | B, R | A | B, L | A | B, R | L | A])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--policy', default='hold_left')
    ap.add_argument('--episodes', type=int, default=1)
    ap.add_argument('--frames', type=int, default=695)
    ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--max-report', type=int, default=6)
    ap.add_argument('--stop-on-first', action='store_true')
    args = ap.parse_args()

    ps = C.pads()
    entry = np.load(ENTRY_STATE)
    emu = Emu()
    emu.load(entry)
    rng = random.Random(args.seed)
    total_hits = 0
    for ep in range(args.episodes):
        emu.load(entry)
        pads = []
        hold, cur_pad = 1, 0
        for t in range(args.frames):
            if args.policy in POLICIES:
                p = POLICIES[args.policy](t)
            elif args.policy == 'blockrandom':
                if t % max(1, hold) == 0:
                    hold = rng.randint(4, 24)
                    cur_pad = random_pad(rng)
                p = cur_pad
            else:
                p = random_pad(rng)
            pads.append(p)
        hits = 0
        ges_seen, st_seen = set(), set()
        ab_max = sp_max = 0
        prev_ram = emu.ram()
        prev = proj(prev_ram)
        for t, p in enumerate(pads):
            emu.step(p)
            cur_ram = emu.ram()
            cur = proj(cur_ram)
            ges_seen.add(cur_ram[0x0E])
            st_seen.add(cur_ram[0x1D])
            ab_max = max(ab_max, cur[1])
            sp_max = max(sp_max, cur[0] >> 8 if not cur[0] & 0x8000 else 256 - (cur[0] >> 8))
            if cur not in reachable(prev):
                hits += 1
                total_hits += 1
                if hits <= args.max_report:
                    ges = cur_ram[0x0E]
                    st = cur_ram[0x1D]
                    print('ep=%d t=%d frame=%d pad=%#04x  %s -> %s  (GES=%d Player_State=%d $0704=%d)'
                          % (ep, t, ENTRY + t, p, prev, cur, ges, st, cur_ram[0x0704]))
                    diff = [(i, prev_ram[i], cur_ram[i]) for i in range(0x800)
                            if prev_ram[i] != cur_ram[i]]
                    interesting = [(hex(i), a, b) for i, a, b in diff
                                   if i in (0x57, 0x0700, 0x0703, 0x0705, 0x33, 0x45, 0x1D,
                                            0x0704, 0x06FF, 0x071D, 0x0723, 0x074A, 0x0E,
                                            0x0433, 0x009F, 0x00CE, 0x00B5, 0x0714)
                                   or 0x0400 <= i < 0x0500]
                    print('    watch:', interesting)
                    if args.stop_on_first:
                        return 0 if total_hits else 1
            prev_ram, prev = cur_ram, cur
        print('ep=%d policy=%s hits=%d  GES=%s Player_State=%s max$0700=%d max|speed|=%d'
              % (ep, args.policy, hits, sorted(ges_seen), sorted(st_seen), ab_max, sp_max))
    print('TOTAL hits: %d over %d episode(s) x %d frames'
          % (total_hits, args.episodes, args.frames))
    return 0


if __name__ == '__main__':
    sys.exit(main())
