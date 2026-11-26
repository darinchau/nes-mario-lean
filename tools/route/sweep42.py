"""4-2 slack detector: exhaustive / randomized input mutations on the true objective.

Objective (the one the route actually cares about): the first movie frame on which
`WorldNumber` ($075f) becomes 7 -- the frame at which `HandlePipeEntry` commits the warp out of
the 4-2 warp room into 8-1.  Measured on the TAS: frame 7723 (input index 7722).

Method
  * replay the TAS once, keeping a savestate for every frame in the search window;
  * for frame t in [start, end] and pad p in the alphabet: reload the savestate *before* t,
    force p on frame t (all other frames keep the TAS input, including after `end`), and run
    until WorldNumber == 7 or the horizon expires; record the absolute commit frame;
  * a mutation that commits earlier than the TAS is a genuine frame saving (replay from a
    savestate is bit-identical to power-on replay, notes/30).

A miss is *not* a proof of optimality: it only rules out single-frame changes in the window.

Usage
    python tools/route/sweep42.py --start 7247 --end 7722              # warp-room leg
    python tools/route/sweep42.py --start 6760 --end 6900 --pads 16    # underground window
    python tools/route/sweep42.py --start 7560 --end 7722 --pair 2     # all 2-frame changes
"""
import argparse
import itertools
import multiprocessing as mp
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

from fm2 import parse_fm2              # noqa: E402
import cynes                           # noqa: E402

ROOT = os.path.dirname(os.path.dirname(_HERE))
ROM = os.path.join(ROOT, 'super-mario.nes')
FM2 = os.path.join(ROOT, 'happylee_4m54_032_official.fm2')
TAS_COMMIT = 7723
WORLDNUM = 0x075F

# cynes pad bits: A=0x80 B=0x40 U=0x08 D=0x04 L=0x02 R=0x01 START=0x10 SELECT=0x20
PADS_WIDE = [0x00, 0x01, 0x02, 0x04, 0x08, 0x80, 0x40, 0x81, 0x41, 0xC1, 0x85, 0x45,
             0x82, 0x42, 0x03, 0x05]
PADS_SMALL = [0x00, 0x01, 0x02, 0x04, 0x80, 0x40, 0x81, 0x41, 0xC1, 0x85, 0x45, 0x05]

_E = None
_W = {}            # window savestates, filled by the pool initializer
_BASE = None       # window pads (list, index 0 == frame `start`)


def boot():
    nes = cynes.NES(ROM)
    st = nes.save()
    st[24] = 0
    nes.load(st)
    nes.step(1)
    nes.reset()
    return nes


def _init(states, base):
    global _E, _W, _BASE
    _E = boot()
    _W = states
    _BASE = base


def _commit_from(frame, pads, horizon):
    """Apply `pads` starting at movie frame `frame`; return absolute commit frame or None."""
    nes = _E
    nes.load(_W[frame])
    for i, p in enumerate(pads):
        if i >= horizon:
            return None
        nes.controller = p
        nes.step()
        if nes[WORLDNUM] == 7:
            return frame + i
    return None


def _task(job):
    t, mut, horizon = job
    return t, _commit_from(t, mut, horizon)


def load_window(start, end):
    fr = parse_fm2(FM2)
    pads = [m for _, m in fr]
    nes = boot()
    states = {}
    for i, p in enumerate(pads):
        f = i + 1
        if start <= f <= end:
            states[f] = nes.save()
        nes.controller = p
        nes.step()
    return pads, states


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--start', type=int, default=7247)
    ap.add_argument('--end', type=int, default=7722)
    ap.add_argument('--pads', type=int, default=0, help='alphabet size, 0 = small (12)')
    ap.add_argument('--slack', type=int, default=60, help='frames past the TAS commit to keep running')
    ap.add_argument('--jobs', type=int, default=0)
    ap.add_argument('--top', type=int, default=8)
    ap.add_argument('--pair', type=int, default=0, help='mutate this many frames at once')
    ap.add_argument('--only', type=int, nargs='*', default=None,
                    help='restrict mutated frames to this explicit list')
    ap.add_argument('--baseline', action='store_true')
    args = ap.parse_args()

    alphabet = PADS_WIDE[:args.pads] if args.pads else PADS_SMALL
    pads, states = load_window(args.start, args.end)
    # base must reach the commit frame itself: frames start..TAS_COMMIT
    base = pads[args.start - 1:TAS_COMMIT]
    frames = args.only if args.only else list(range(args.start, args.end + 1))
    print(f'window {args.start}..{args.end} ({len(states)} savestates, {len(frames)} mutable '
          f'frames), |alphabet|={len(alphabet)}, TAS commit {TAS_COMMIT}')

    jobs = []
    if args.pair <= 1:
        for t in frames:
            for p in alphabet:
                mut = list(base)
                mut[t - args.start] = p
                jobs.append((t, tuple(mut), TAS_COMMIT - t + 1 + args.slack))
    else:
        for combo in itertools.combinations(frames, args.pair):
            for ps in itertools.product(alphabet, repeat=args.pair):
                mut = list(base)
                for t, p in zip(combo, ps):
                    mut[t - args.start] = p
                jobs.append((combo[0], tuple(mut), TAS_COMMIT - combo[0] + 1 + args.slack))
        print(f'{len(jobs)} jobs ({args.pair} frames each)')
    jobs.sort(key=lambda j: j[2])

    if args.baseline:
        _init(states, base)
        print('baseline commit:', _commit_from(args.start, base, len(base) + args.slack))
        return

    njobs = args.jobs or (os.cpu_count() or 4)
    print(f'{len(jobs)} jobs on {njobs} workers')
    results = []
    with mp.Pool(njobs, initializer=_init, initargs=(states, base)) as pool:
        for t, c in pool.imap_unordered(_task, jobs, chunksize=8):
            results.append((t, c))
    keep = [(t, c) for t, c in results if c is not None and c < TAS_COMMIT]
    print(f'{len(results)} runs, {sum(1 for _, c in results if c is not None)} committed, '
          f'{len(keep)} beat the TAS')
    if keep:
        print('improvements (mutable frame -> commit). NOTE: for pair mode the frame is the first')
        for t, c in sorted(keep, key=lambda x: x[1])[:args.top]:
            print(f'  mutate @{t}: commit {c}  (-{TAS_COMMIT - c})')


if __name__ == '__main__':
    main()
