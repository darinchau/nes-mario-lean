"""8-4 room 3: single-frame (or window) pad mutation sweep over the TAS route.

Branches from the canonical state at each frame of the window, substitutes one
pad value (held for `--width` frames), then resumes the canonical pads and
measures the frame on which `GameEngineSubroutine ($000E)` first becomes 3
(the vertical-pipe trigger; TAS = 16549 => 195 play frames from frame 16354).

A mutation that triggers *earlier* than 16549 is a real time save; anything that
dies (GES = 11) or times out is reported as a count only.

Usage
    python tools/endgame/r3mut.py                     # frames 16449..16549, width 1
    python tools/endgame/r3mut.py --lo 16455 --hi 16500 --width 3 --opts 0405,41,81
"""
import argparse
import os
import sys
from multiprocessing import Pool

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'tools'))
sys.path.insert(0, _HERE)
sys.path.insert(0, os.path.dirname(_HERE))

from endgame import common as C  # noqa: E402
from search.nes import Emu       # noqa: E402

START = 16354        # first control frame in room 3
TAS_TRIG = 16549     # first GES = 3 frame in the TAS
LIMIT = 16560        # give up on a candidate after this frame

DEFAULT_OPTS = [0x00, 0x01, 0x02, 0x04, 0x05, 0x40, 0x41, 0x42, 0x45,
                0x80, 0x81, 0x82, 0x85, 0xC1]


_BASE = None


def base_pads():
    global _BASE
    if _BASE is None:
        _BASE = C.pads()
    return _BASE


def run_one(task):
    """task = (frame, pad, width, state) -> (frame, pad, trigger, ges, death)."""
    f, pad, width, st = task
    base = base_pads()
    emu = Emu()
    emu.load(st)
    for g in range(f, LIMIT):
        ges = int(emu.nes[0x0E])
        if ges == 3:
            return f, pad, g, ges, False
        if ges == 11:
            return f, pad, None, ges, True
        emu.step(pad if g < f + width else base[g])
    return f, pad, None, int(emu.nes[0x0E]), False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--lo', type=int, default=16449)
    ap.add_argument('--hi', type=int, default=TAS_TRIG)
    ap.add_argument('--width', type=int, default=1)
    ap.add_argument('--opts', default=None, help='comma separated hex pads')
    ap.add_argument('--jobs', type=int, default=os.cpu_count() or 4)
    args = ap.parse_args()

    base = base_pads()
    opts = ([int(v, 16) for v in args.opts.split(',')] if args.opts else DEFAULT_OPTS)
    win = C.window(args.lo, min(args.hi + args.width, LIMIT))
    tasks = [(f, p, args.width, win[f])
             for f in range(args.lo, args.hi)
             for p in opts
             if p != base[f]]
    print(f"mutations: {len(tasks)} (frames {args.lo}..{args.hi - 1}, width "
          f"{args.width}, {len(opts)} pads, {args.jobs} jobs)", flush=True)

    best = []
    dead = alive = 0
    with Pool(args.jobs) as pool:
        for i, (f, pad, trig, ges, died) in enumerate(pool.imap_unordered(run_one, tasks, chunksize=4), 1):
            if trig is not None:
                alive += 1
                if trig < TAS_TRIG:
                    best.append((trig, f, pad))
                    print(f"  BETTER frame {f} pad {pad:02x} -> trigger {trig} "
                          f"({trig - START} play frames, -{TAS_TRIG - trig})", flush=True)
            elif died:
                dead += 1
            if i % 200 == 0:
                print(f"  ... {i}/{len(tasks)} best={min(best) if best else None}", flush=True)

    print(f"\ntriggered: {alive}, died: {dead}, other: {len(tasks) - alive - dead}")
    if best:
        best.sort()
        print("best mutations (trigger, frame, pad):")
        for b in best[:20]:
            print(f"  {b}")
    else:
        print("no single-pad mutation beats the TAS route")


if __name__ == "__main__":
    main()
