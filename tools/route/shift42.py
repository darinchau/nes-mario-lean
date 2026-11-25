"""Timing-shift sweep: can the 4-2 underground stall at x~470 be dodged by arriving differently?

Context.  The underground leg (frames 6584-7171) has one 58-frame stall at 6785-6842: Mario runs
right at v=40 into the terrain band that starts at x=480 (`notes/57`: metatile `$52` from
`TerrainRenderBits[TerrainControl $0b]`, rows r07-r12 = y 144..223, free above at r04-r06)
and `ImpedePlayerMove $df4b` stops him once at the face, then pushes him out 1 px/frame
(`SideCollisionTimer = $10`) until he is inside the band, which he then wall-clips at v=40.
A wall cannot be dodged, but the *approach* can be changed: which row he is in when he crosses
x=480, i.e. whether he lands on top of the band (surface y=144) instead of walking into it.
Single-frame pad mutations are already ruled out (`sweep42.py`, 2256 runs on 6760-6900), so this
tool does sequence-level operations that stay on the TAS's own trajectory:

  delay k   insert k frames of pad 0 at t (everything after t shifts later)
  adv k     delete k frames starting at t (everything after t shifts earlier)
  holdA k   extend the A press at t by k frames (t..t+k forced to A+the TAS's direction pad)
  jump k    force A+RIGHT on frames t..t+k-1 (a fresh jump of controllable height)
  nojump k  clear A on frames t..t+k-1 (suppress a jump)

Objective: the true one -- first frame with `WorldNumber ($075f) == 7` (TAS: 7723).

Usage
    python tools/route/shift42.py --start 6700 --end 6790 --k 1 8 --mode delay
    python tools/route/shift42.py --start 6700 --end 6790 --k 1 8 --mode adv
    python tools/route/shift42.py --start 6700 --end 6790 --k 1 8 --mode holdA
    # does any timing clear the wall at x 480-511 (TAS reaches x>=512 on frame 6843)?
    python tools/route/shift42.py --start 6720 --end 6800 --k 1 24 --mode jump         --metric reach --reach 512
"""
import argparse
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
WORLDNUM, GES = 0x075F, 0x000E
XPG, XPOS, XMF = 0x006D, 0x0086, 0x0400
YPOS = 0x00CE
YHIGH = 0x00B5
METRIC, REACH, REACHY, AT = 'commit', 512, 255, 7171

_E = None
_W = {}
_BASE = None


def boot():
    nes = cynes.NES(ROM)
    st = nes.save()
    st[24] = 0
    nes.load(st)
    nes.step(1)
    nes.reset()
    return nes


def _init(states, base, metric='commit', reach=512, reachy=255, at=7171):
    global _E, _W, _BASE, METRIC, REACH, REACHY, AT
    _E = boot()
    _W = states
    _BASE = base
    METRIC, REACH, REACHY, AT = metric, reach, reachy, at


def _run(frame, pads, horizon):
    nes = _E
    nes.load(_W[frame])
    for i, p in enumerate(pads):
        if i >= horizon:
            return None
        nes.controller = p
        nes.step()
        if nes[GES] in (6, 11):            # life lost / dying
            return None
        if METRIC == 'arrive':                 # progress at a fixed frame, if alive
            if frame + i >= AT:                # frame + i is the frame just completed
                if nes[YHIGH] >= 2:
                    return None                # fell out of the level (y > 2 screens)
                return (nes[XPG] << 16) | (nes[XPOS] << 8) | nes[XMF]
        elif METRIC == 'reach':
            if (((nes[XPG] << 16) | (nes[XPOS] << 8) | nes[XMF]) >= REACH * 256
                    and nes[YPOS] <= REACHY and nes[YHIGH] < 2):
                return frame + i
        elif nes[WORLDNUM] == 7:
            return frame + i
    return None


def _task(job):
    t, k, mode, mut, horizon = job
    return t, k, mode, _run(t, mut, horizon)


def build(base, offset, k, mode):
    """Apply the operation at `offset` inside `base`; return the new pad list."""
    if mode == 'delay':
        return tuple(base[:offset]) + (0,) * k + tuple(base[offset:])
    if mode == 'adv':
        return tuple(base[:offset]) + tuple(base[offset + k:])
    if mode == 'holdA':
        head = list(base[:offset + 1])
        for i in range(offset + 1, min(offset + 1 + k, len(base))):
            head.append(base[i] | 0x80)
        return tuple(head) + tuple(base[offset + 1 + k:])
    if mode == 'jump':       # force a *fresh* A+RIGHT jump over frames offset..offset+k-1
        head = list(base[:offset])
        if head:
            head[-1] &= 0x7F          # release A on t-1 so the press at t is an edge
        return tuple(head) + (0x81,) * k + tuple(base[offset + k:])
    if mode == 'nojump':     # suppress A (no jump) over frames offset..offset+k-1
        return (tuple(base[:offset]) + tuple(p & 0x7F for p in base[offset:offset + k])
                + tuple(base[offset + k:]))
    raise SystemExit(f'bad mode {mode}')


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
    ap.add_argument('--start', type=int, default=6700)
    ap.add_argument('--end', type=int, default=6790)
    ap.add_argument('--k', type=int, nargs=2, default=[1, 8], metavar=('KMIN', 'KMAX'))
    ap.add_argument('--mode', default='delay',
                    choices=['delay', 'adv', 'holdA', 'jump', 'nojump'])
    ap.add_argument('--slack', type=int, default=60)
    ap.add_argument('--jobs', type=int, default=0)
    ap.add_argument('--metric', default='commit', choices=['commit', 'reach', 'arrive'])
    ap.add_argument('--at', type=int, default=7171,
                    help='with --metric arrive: the frame at which progress is measured')
    ap.add_argument('--reach', type=int, default=512,
                    help='with --metric reach: first frame with x_px >= this')
    ap.add_argument('--reachY', type=int, default=255,
                    help='with --metric reach: ... and Y_Position <= this (127 = clear a 144-ledge)')
    ap.add_argument('--top', type=int, default=10)
    args = ap.parse_args()

    pads, states = load_window(args.start, args.end)
    base = pads[args.start - 1:TAS_COMMIT]
    jobs = []
    for t in range(args.start, args.end + 1):
        for k in range(args.k[0], args.k[1] + 1):
            mut = build(base, t - args.start, k, args.mode)
            horizon = TAS_COMMIT - t + 1 + args.slack + k
            jobs.append((t, k, args.mode, mut, horizon))
    njobs = args.jobs or (os.cpu_count() or 4)
    print(f'{args.mode}: window {args.start}..{args.end}, k={args.k[0]}..{args.k[1]}, '
          f'{len(jobs)} jobs on {njobs} workers, TAS commit {TAS_COMMIT}')
    _init(states, base, args.metric, args.reach, args.reachY, args.at)
    if args.metric == 'reach':
        print('baseline reach frame:', _run(args.start, base, len(base) + args.slack))
    elif args.metric == 'arrive':
        v = _run(args.start, base, args.at - args.start + 2)
        print(f'baseline x24 at frame {args.at}:', v, f'({v / 256:.2f} px)' if v else '')
    else:
        print('baseline commit:', _run(args.start, base, len(base) + args.slack))
    results = []
    with mp.Pool(njobs, initializer=_init,
                 initargs=(states, base, args.metric, args.reach, args.reachY, args.at)) as pool:
        for r in pool.imap_unordered(_task, jobs, chunksize=2):
            results.append(r)
    if args.metric == 'arrive':
        got = [r for r in results if r[3] is not None]
        base_v = _run(args.start, base, args.at - args.start + 2)
        print(f'{len(results)} runs, {len(got)} alive at frame {args.at}')
        for t, k, mode, c in sorted(got, key=lambda r: -r[3])[:args.top]:
            print(f'  {mode} @{t} k={k}: x24 {c} ({c / 256:.2f} px, '
                  f'{c - base_v:+d} subpx vs TAS)')
        return
    if args.metric == 'reach':
        got = [r for r in results if r[3] is not None]
        print(f'{len(results)} runs, {len(got)} reached x>={args.reach} with Y<={args.reachY}')
        for t, k, mode, c in sorted(got, key=lambda r: r[3])[:args.top]:
            print(f'  {mode} @{t} k={k}: x>={args.reach},Y<={args.reachY} at frame {c}')
        return
    keep = [r for r in results if r[3] is not None and r[3] < TAS_COMMIT]
    print(f'{len(results)} runs, {sum(1 for r in results if r[3] is not None)} committed, '
          f'{len(keep)} beat the TAS')
    for t, k, mode, c in sorted(keep, key=lambda r: r[3])[:args.top]:
        print(f'  {mode} @{t} k={k}: commit {c}  (-{TAS_COMMIT - c})')
    if not keep:
        best = sorted((r for r in results if r[3] is not None), key=lambda r: r[3])[:args.top]
        for t, k, mode, c in best:
            print(f'  closest: {mode} @{t} k={k}: commit {c} (+{c - TAS_COMMIT})')


if __name__ == '__main__':
    main()
