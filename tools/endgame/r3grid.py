"""8-4 room 3: map the "jump off the floor, land on the exit-pipe lip" family.

Family: from the canonical state at frame L (TAS pads before L), hold
A+Right+Down (`--jump`, default 0x85) for `hold` frames, then hold `--post`
(default 0x05) until LIMIT.  Reported per (L, hold):

    number  = frame on which GES ($0E) becomes 3 (the pipe trigger)  [TAS 16549]
    'L'     = landed on the lip (state 0 with a $10/$11 foot cell) but never
              triggered before LIMIT
    'D'     = died (GES = 11) before the trigger
    '.'     = neither (landed past the pipe / still airborne)

Usage
    python tools/endgame/r3grid.py --lo 16449 --hi 16476 --holds 6:29
"""
import argparse
import os
import sys
from multiprocessing import Pool

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, _HERE)
sys.path.insert(0, os.path.dirname(_HERE))

from endgame import common as C  # noqa: E402
from search.nes import Emu       # noqa: E402

LIMIT = 16560
LIPS = (0x10, 0x11)
BUF1, BUF2 = 0x0500, 0x05D0


def feet(emu):
    """(on_lip, metatiles) using BlockBuffer_X_Adder 1/2 and the $20 foot adder."""
    page = int(emu.nes[0x6D])
    buf = BUF1 if (page & 1) == 0 else BUF2
    x, y = int(emu.nes[0x86]), int(emu.nes[0xCE])
    row = (((y + 0x20) & 0xF0) - 0x20) >> 4
    mets = [int(emu.nes[buf + row * 16 + (((x + a) & 0xF0) >> 4)]) for a in (0x03, 0x0C)]
    return any(m in LIPS for m in mets), mets


def run_one(task):
    L, hold, jump, post, st = task
    emu = Emu()
    emu.load(st)
    lip = None
    for f in range(L, LIMIT):
        ges = int(emu.nes[0x0E])
        if ges == 3:
            return L, hold, f, lip
        if ges == 11:
            return L, hold, 'D', lip
        if lip is None and int(emu.nes[0x1D]) == 0 and feet(emu)[0]:
            lip = f
        emu.step(jump if f < L + hold else post)
    return L, hold, ('L' if lip else '.'), lip


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--lo', type=int, default=16449)
    ap.add_argument('--hi', type=int, default=16476)
    ap.add_argument('--holds', default='6:29')
    ap.add_argument('--jump', default='85')
    ap.add_argument('--post', default='05')
    ap.add_argument('--jobs', type=int, default=os.cpu_count() or 4)
    args = ap.parse_args()

    C.PADS = C.pads()
    a, b = (int(v) for v in args.holds.split(':'))
    holds = list(range(a, b))
    jump, post = int(args.jump, 16), int(args.post, 16)
    win = C.window(args.lo, LIMIT)
    tasks = [(L, h, jump, post, win[L]) for L in range(args.lo, args.hi) for h in holds]

    res = {}
    with Pool(args.jobs) as pool:
        for L, h, r, lip in pool.imap_unordered(run_one, tasks, chunksize=2):
            res[(L, h)] = (r, lip)

    w = max(len(str(v[0])) for v in res.values())
    print(f"jump={jump:02x} post={post:02x}   rows = L (jump frame), cols = A-hold frames")
    print("      " + " ".join(f"{h:>{w}d}" for h in holds))
    for L in range(args.lo, args.hi):
        cells = []
        for h in holds:
            r, lip = res[(L, h)]
            cells.append(f"{r:>{w}}" if isinstance(r, int) else f"{r:>{w}}")
        print(f"  {L} " + " ".join(cells))

    trig = [(v[0], L, h) for (L, h), v in res.items() if isinstance(v[0], int)]
    print(f"\ntriggers: {len(trig)}/{len(res)}")
    if trig:
        trig.sort()
        for t, L, h in trig[:6]:
            print(f"  earliest trigger {t} (play {t - 16354}) at L={L} hold={h}")
    died = sum(1 for v in res.values() if v[0] == 'D')
    print(f"deaths: {died}, landed-on-lip-but-no-trigger: "
          f"{sum(1 for v in res.values() if v[0] == 'L')}")


if __name__ == "__main__":
    main()
