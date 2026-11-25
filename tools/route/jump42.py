"""Is the 4-2 underground wall face (x = 480, rows 7..10, metatile $52) clearable from the ground?

The face exists from x=480 (page 1 col 14) because `TerrainControl $0727` = $0b from the row-14
`AlterAreaAttributes` object at x=464, and `TerrainRenderBits[$0b]` fills buffer rows 0..3 and
7..12 (`notes/57`).  The only thing that stops forward motion is the right-edge side probe
(`BlockBufferAdderData+5` = X_Adder $0d, Y_Adder $08): sideC hits when (Y_Position+8) is still in
row 7 (Y 144..159), i.e. it stops when Y_Position >= 136.

So "can it be jumped" reduces to: can any jump put the player at X >= 480 *and* Y <= 135?

This tool replays the TAS up to a window, then for each (t, k) applies a fresh A+RIGHT jump for
frames t..t+k-1 (or suppresses A) and reports, for every run, the first frame with X >= --x and the
player's Y at that frame.  Runs are cut at the first X >= --x (cheap) or after --frames steps.

Usage
  python tools/route/jump42.py --mode jump  --start 6700 --end 6790 --k 2 20
  python tools/route/jump42.py --mode nojump --start 6786 --end 6804 --k 1 1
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
GES, XPG, XPOS, XMF, YPOS, YHIGH, VX, TMR = (0x000E, 0x006D, 0x0086, 0x0400, 0x00CE,
                                             0x00B5, 0x0057, 0x0785)
_E = None
_W = {}
_BASE = None
_ARGS = None


def boot():
    nes = cynes.NES(ROM)
    st = nes.save()
    st[24] = 0
    nes.load(st)
    nes.step(1)
    nes.reset()
    return nes


def _init(states, base, args):
    global _E, _W, _BASE, _ARGS
    _E = boot()
    _W = states
    _BASE = base
    _ARGS = args


def build(base, offset, k, mode):
    if mode == 'jump':
        head = list(base[:offset])
        if head:
            head[-1] &= 0x7F
        return tuple(head) + (0x81,) * k + tuple(base[offset + k:])
    if mode == 'nojump':
        return (tuple(base[:offset]) + tuple(p & 0x7F for p in base[offset:offset + k])
                + tuple(base[offset + k:]))
    if mode == 'holdA':
        head = list(base[:offset + 1])
        for i in range(offset + 1, min(offset + 1 + k, len(base))):
            head.append(base[i] | 0x80)
        return tuple(head) + tuple(base[offset + 1 + k:])
    raise SystemExit(mode)


def _task(job):
    t, k, mode, mut = job
    a = _ARGS
    nes = _E
    nes.load(_W[t])
    rec = None
    for i, p in enumerate(mut):
        if i >= a.frames:
            return (t, k, mode, rec, None)
        nes.controller = p
        nes.step()
        f = t + i
        if nes[GES] in (6, 11):
            return (t, k, mode, rec, ('dead',))
        xx = (nes[XPG] << 16) | (nes[XPOS] << 8) | nes[XMF]
        if not rec and xx >= a.x * 256:
            rec = (f, nes[YPOS], nes[YHIGH], nes[VX], nes[TMR])
        if rec and xx >= a.x2 * 256:
            return (t, k, mode, rec, (f, nes[YPOS], nes[YHIGH], nes[VX], nes[TMR]))
    return (t, k, mode, rec, None)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--start', type=int, default=6700)
    ap.add_argument('--end', type=int, default=6790)
    ap.add_argument('--k', type=int, nargs=2, default=[2, 20], metavar=('KMIN', 'KMAX'))
    ap.add_argument('--mode', default='jump', choices=['jump', 'nojump', 'holdA'])
    ap.add_argument('--x', type=int, default=480, help='crossing x to report on')
    ap.add_argument('--x2', type=int, default=540, help='second crossing x (leg-time proxy)')
    ap.add_argument('--frames', type=int, default=200)
    ap.add_argument('--ymax', type=int, default=135, help='a crossing Y at or below this clears the face')
    ap.add_argument('--top', type=int, default=14)
    args = ap.parse_args()

    fr = parse_fm2(FM2)
    pads = [m for _, m in fr]
    nes = boot()
    states = {}
    for i, p in enumerate(pads):
        f = i + 1
        if args.start <= f <= args.end:
            states[f] = nes.save()
        nes.controller = p
        nes.step()
    base = pads[args.start - 1:TAS_COMMIT]

    jobs = []
    for t in range(args.start, args.end + 1):
        for k in range(args.k[0], args.k[1] + 1):
            jobs.append((t, k, args.mode, build(base, t - args.start, k, args.mode)))

    njobs = os.cpu_count() or 4
    print(f'{args.mode}: {len(jobs)} runs, x>={args.x}, cut at {args.frames} frames, on {njobs} workers')
    bl = _task((args.start, 0, 'baseline', tuple(base))) if False else None
    res = []
    with mp.Pool(njobs, initializer=_init, initargs=(states, base, args)) as pool:
        for r in pool.imap_unordered(_task, jobs, chunksize=4):
            res.append(r)

    def fmt(rec):
        if rec is None:
            return 'no x-crossing'
        if len(rec) == 1:
            return 'DEAD'
        f, ys, yh, v, tmr = rec
        return f'f={f} y={ys}(h{yh}) v={v} tmr={tmr}'
    ok = [r for r in res if r[3] is not None and len(r[3]) > 1 and r[3][2] == 1
          and r[3][1] <= args.ymax]
    print(f'runs crossing x>={args.x}: {sum(1 for r in res if r[3] is not None and len(r[3]) > 1)}'
          f' / {len(res)}; of those with on-screen Y<={args.ymax}: {len(ok)}')
    print(f'  cleared high (Y<={args.ymax} at x>={args.x}), ranked by x>={args.x2} frame:')
    for t, k, mode, r1, r2 in sorted(ok, key=lambda r: (r[4] or (9999,))[0])[:args.top]:
        print(f'    {mode} @{t} k={k}: [x{args.x}: {fmt(r1)}]  [x{args.x2}: {fmt(r2)}]')
    print('  earliest crossings of x>=%d regardless of Y:' % args.x)
    for t, k, mode, r1, r2 in sorted((r for r in res if r[3] is not None and len(r[3]) > 1),
                                     key=lambda r: r[3][0])[:args.top]:
        print(f'    {mode} @{t} k={k}: [x{args.x}: {fmt(r1)}]  [x{args.x2}: {fmt(r2)}]')


if __name__ == '__main__':
    main()
