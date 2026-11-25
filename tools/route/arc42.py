"""Jump-arc planner for the 4-2 door: can a *different arc shape* cross the tile column?

Why (context: `notes/57-obstruction.md`, `notes/61-l3-door-lean.md`).  The underground leg of 4-2 has
one obstruction: a tile column whose top is `y = 144`, so the passable lane above it is
`Player_Y_Position <= 127` (box top `<= 127`, feet `<= 143`).  Mario runs in on a terrace at
`Y_Pos = 176` (feet 192), i.e. **below** the lane, and the TAS arrives at the column **descending**:

    frame 6780  x 456.94  vx 40  Y_Pos 141   (feet 157 -- already too low)
    frame 6785  x 468.44  vx  0  Y_Pos 151   contact: `ImpedePlayerMove $df4b` zeroes the speed
    6786..6802  14 push frames, +1 px each, Y_Pos 151 -> 176
    6803..6842  re-acceleration 0 -> 38      (cap 40 at 6843, x = 527)

That is the ~55-frame door cost.  The certified floor for the same crossing is 33 frames
(`NesMario/Bounds/Door.lean`: 13-frame measured crawl + 20-frame re-acceleration,
`crawlMeasured_floor` / `door_reaccel`; `doorMinLocal_eq` says 33 for the rise-and-cross family
too), so at most **22 frames** of the 55 are recoverable without changing the route shape.
Earlier searches (all negative, all keeping the TAS's own trajectory): `sweep42.py` single-frame
mutations, `shift42.py` delay/advance/holdA/nojump, `resync42.py` 13 202 tail re-anchorings,
`control42.py` a 256-pad beam.

This tool changes the *shape* of the arc.  Four families:

A, the specified 2-parameter grid (`--family a`) --
      for t0 in [--t0], hold in [--hold]:
          pad[t0 .. t0+hold]      := $81  (A+RIGHT: a fresh jump)
          pad[t0+hold+1 .. t0+64] := pad & $7f  (A released, the TAS's other bits kept)
          everything else         := the TAS
   plus the optional 3-parameter extension `--third`: a *second* jump at `t0+off2` with its own hold.

B, the runway family (`--family b`, `--ta`) -- needed because family A cannot express the arc that
   matters.  The TAS starts its own jump at 6771 and is airborne through 6785, where it contacts the
   column, so any `A+RIGHT` press in 6775..6784 is a *re-press in mid-air* and does nothing.  To jump
   from the *ground* at the column, the TAS's jump has to be suppressed first:
          pad[ta .. t0-1]         := pad & $7f  (kill the TAS's jumps in the run-up)
          pad[t0 .. t0+hold]      := $81
          pad[t0+hold+1 .. t0+64] := pad & $7f

C, the same as B but the run-up and the recovery keep `RIGHT+B` held (`--family c`, `--runpad 65`),
   because in B the run-up inherits the TAS's empty pads (0) and friction takes 40 -> 25 before the
   jump.  NB: C ORs `B` into the jump pad too and that *truncates the arc* -- hold `$c1`
   (A+B+RIGHT) and the rise stops at `Y_Pos = 140` after 7 frames (a short hop), while `$81`
   (A+RIGHT) keeps rising to 93.  So C is a negative control, not the fast arc.

D, the fast arc (`--family d`): C's run-up and recovery (`RIGHT+B`, so the run-up holds 40) but the
   jump itself is `$81` (`A+RIGHT`, no B) so the arc keeps its full height:
          pad[ta .. t0-1]         := pad & $7f | $41   (RIGHT+B: no friction, cap stays 40)
          pad[t0 .. t0+hold]      := $81               (A+RIGHT: a full-height jump at 40)
          pad[t0+hold+1 .. t0+64] := pad & $7f | $41

Metrics per run (one pass from the savestate at `T = 6740`, stop at commit / death):

  commit   first frame with `WorldNumber $075f == 7`       TAS 7723   <- the real objective
  cross480 first frame with `x >= 480 px` (past the face)  TAS 6803   <- the door, raw speed
  lane     first frame with `x >= 480 px` and `Y_Pos <= 127`  TAS 6995  <- *how* it crossed
  door     first frame with `x >= 736 px` and `Y_Pos <= 127`  TAS 6995
  cap512   first frame with `x >= 512 px` and `X_Speed >= 40` TAS 6843
  maxx6900 greatest x by frame 6900                        TAS 677.125
  x6900    x on frame 6900                                 TAS 677.125
  minYy    least `Y_Pos` while `465 <= x <= 490` (the face)  TAS 151
  wedge    frames with `455 <= x <= 500` and `|X_Speed| <= 9`  TAS 28  <- the crawl
  fault    (frame, GES, OperMode) when `GES in {6,11}` or `OperMode != 1`   TAS none

What it found (`notes/63-l3-door-arc.md`): the lane sits at `Y_Pos <= 127` but the approach corridor
has a ceiling at `Y_Pos = 140` whose right edge is `x ~ 457`, ten px (four frames at 40 px/frame)
before the face at `466.75`.  So the in-lane shot has sub-pixel horizontal margin, the contact at
`Y = 126` is resolved *upwards* (Mario climbs the column top at `Y = 112`, a different route), and no
arc is clean: minimum `wedge` over 12,915 runs is 12.  The best fast arc crosses the door line 75
frames early (`door` 6920 vs 6995) and is then 79 px and one acceleration behind by 7005, because
the high corridor dead-ends at `x ~ 788` and drops the player back to the terrace at speed 0.
Zero commits.

Stated up front: the tail from 6900 on is position-sensitive, so a faster crossing is expected to
desync rather than save; `resync42.py` (13 202 re-anchorings, 0 commits) is the same failure mode.
The planner's value is that it changes the arc *shape*, not only the phase.  If every arc desyncs,
`lane`/`door`/`maxx6900` still answer "how much of the 55 is reachable at all" and the tail is
declared the blocker.

Usage
    python tools/route/arc42.py --bench                 # baseline = the untouched TAS from 6740
    python tools/route/arc42.py                         # family A, the 2-parameter grid
    python tools/route/arc42.py --third                 # family A + the 3-parameter extension
    python tools/route/arc42.py --family b              # the runway family
    python tools/route/arc42.py --family d              # the fast arc (run-up on B, jump on A+RIGHT)
    python tools/route/arc42.py --arcs                  # group runs by face arc, look for divergence
    python tools/route/arc42.py --trace 6778 20 --family b --ta 6771   # per-frame dump
"""
from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))          # tools/ (fm2.py lives there)

import cynes                                        # noqa: E402
from fm2 import parse_fm2, mask_str                 # noqa: E402

ROOT = os.path.dirname(os.path.dirname(_HERE))
ROM = os.path.join(ROOT, 'super-mario.nes')
FM2 = os.path.join(ROOT, 'happylee_4m54_032_official.fm2')

TAS_COMMIT = 7723           # the frame after which WorldNumber == 7 (trace `label = i + 1`)
AREA_END = 7171             # 4-2 area 2 -> warp zone; per-frame metrics only counted before this
T = 6740                    # savestate frame: every mutation starts at or after it
TAS_LANE, TAS_DOOR, TAS_CAP512, TAS_X6900 = 6995, 6995, 6843, 677.125
TAS_CROSS480 = 6803

A_RIGHT = 0x81              # FM2/pad byte: bit7 = A, bit0 = RIGHT (cynes takes the same byte)
A_BIT = 0x80
A_WINDOW = 64               # "clear A for 64 frames after the press starts"

WORLDNUM, GES, OPERMODE = 0x075F, 0x000E, 0x0770
XPG, XPOS, XMF, XSPEED = 0x006D, 0x0086, 0x0400, 0x0057
YPOS, YHIGH = 0x00CE, 0x00B5

_E = None
_S = None                   # one savestate, at frame T
_PADS = None                # pads[T-1 .. TAS_COMMIT+400], index 0 = frame T


def boot():
    """Deterministic power-on (`tools/replay.py`): cynes leaves byte 24 of the state random."""
    nes = cynes.NES(ROM)
    st = nes.save()
    st[24] = 0
    nes.load(st)
    nes.step(1)
    nes.reset()
    return nes


def load_state(t=T):
    """Replay the untouched TAS and save the state just before frame `t` is fed."""
    pads = [m for _, m in parse_fm2(FM2)]
    nes = boot()
    for i, p in enumerate(pads):
        f = i + 1
        if f == t:
            return nes.save(), tuple(pads[t - 1:TAS_COMMIT + 400])
        nes.controller = p
        nes.step()
    raise SystemExit(f'frame {t} beyond the movie')


# --------------------------------------------------------------------------- the movie families

def build(t0, hold, second=None, ta=None, runpad=0, jumppad=A_RIGHT):
    """Mutated pad tuple (index 0 = frame T).

    `second=(off2, hold2)` adds a second jump at `t0 + off2` (family A's third parameter); the later
    A-window wins where two windows overlap.  `ta` switches on the runway families: A is cleared on
    every frame in `[ta, t0-1]` first and `runpad` (0, or `$41` = RIGHT+B) is OR'd in, so the jump at
    `t0` starts from the ground at the speed the run-up is allowed to hold.  `jumppad` is what the
    press frames get (`$81` = A+RIGHT for a full-height arc, `$c1` = A+B+RIGHT which truncates it).
    """
    out = list(_PADS)
    if ta is not None:
        for i in range(ta - T, t0 - T):
            if 0 <= i < len(out):
                out[i] = (out[i] & ~A_BIT) | runpad
    jumps = [(t0, hold)] + ([(t0 + second[0], second[1])] if second else [])
    for start, h in jumps:
        lo, hi = start - T, start - T + A_WINDOW
        for i in range(lo, hi):
            if not (0 <= i < len(out)):
                continue
            out[i] = jumppad if i < lo + h else (out[i] & ~A_BIT) | runpad
    return tuple(out)


# --------------------------------------------------------------------------- one run

def run(movie, horizon, nes=None):
    """Replay `movie` from the state at T.  `commit is None` means no commit within `horizon`."""
    nes = nes or _E
    nes.load(_S)
    m = dict(commit=None, cross480=None, lane=None, door=None, cap512=None, maxx6900=-1.0,
             x6900=None, minYy=255, minYf=None, fault=None, arc=[], wedge=0, y480=None,
             st480=None, vy480=None)
    for i, p in enumerate(movie):
        f = T + i
        if i >= horizon:
            break
        nes.controller = p
        nes.step()
        if nes[WORLDNUM] == 7:
            m['commit'] = f
            return m
        if nes[GES] in (6, 11) or nes[OPERMODE] != 1:
            m['fault'] = (f, nes[GES], nes[OPERMODE])
            return m
        x24 = (nes[XPG] << 16) | (nes[XPOS] << 8) | nes[XMF]
        x = x24 / 256.0
        y = nes[YPOS]
        spd = nes[XSPEED]
        spd = spd - 256 if spd > 127 else spd
        vy = nes[0x009F]
        vy = vy - 256 if vy > 127 else vy
        if f <= 6900 and x > m['maxx6900']:
            m['maxx6900'] = x
        if f == 6900:
            m['x6900'] = x
        if f < AREA_END:
            if 455 <= x <= 489 and len(m['arc']) < 40:
                m['arc'].append((round(x, 2), y, spd, nes[0x001D]))
            if 465 <= x <= 490 and y < m['minYy']:
                m['minYy'], m['minYf'] = y, f
            if m['cross480'] is None and x >= 480:
                m['cross480'] = f
                m['y480'], m['st480'], m['vy480'] = y, nes[0x001D], vy
            # the crawl: on the ground (or in the air) with the horizontal speed crushed, inside
            # the face window.  A clean pass has wedge == 0.
            if 455 <= x <= 500 and abs(spd) <= 9:
                m['wedge'] += 1
            if m['lane'] is None and x >= 480 and y <= 127 and nes[YHIGH] < 2:
                m['lane'] = f
            if m['door'] is None and x >= 736 and y <= 127 and nes[YHIGH] < 2:
                m['door'] = f
            if m['cap512'] is None and x >= 512 and spd >= 40:
                m['cap512'] = f
    return m


def _init(state, pads):
    global _E, _S, _PADS
    _E = boot()
    _S = state
    _PADS = pads


def _task(job):
    t0, hold, second, horizon, ta, runpad, jumppad = job
    return (t0, hold, second, ta, runpad, jumppad), run(
        build(t0, hold, second, ta, runpad, jumppad), horizon)


# --------------------------------------------------------------------------- trace (one run)

def trace(t0, hold, second=None, ta=None, lo=6760, hi=6900, runpad=0, jumppad=A_RIGHT):
    """Per-frame dump of one run, columns as in `.cache/trace42_full.csv`."""
    movie = build(t0, hold, second, ta, runpad, jumppad)
    nes = boot()
    nes.load(_S)
    print(f'family ta={ta} runpad={runpad} jumppad={jumppad}  t0={t0} hold={hold} '
          f'second={second}  (jump {t0}..{t0 + hold - 1})')
    print(f"{'f':>6} {'pad':>4} {'x':>10} {'vx':>4} {'Y':>4} {'vy':>4} {'st':>2} {'GES':>3} {'W':>2}")
    for i, p in enumerate(movie):
        f = T + i
        nes.controller = p
        nes.step()
        if lo <= f <= hi:
            spd = nes[XSPEED]
            spd = spd - 256 if spd > 127 else spd
            vy = nes[0x009F]
            vy = vy - 256 if vy > 127 else vy
            x24 = (nes[XPG] << 16) | (nes[XPOS] << 8) | nes[XMF]
            print(f'{f:6d} {p:4d} {x24 / 256:10.4f} {spd:4d} {nes[YPOS]:4d} {vy:4d} '
                  f'{nes[0x001D]:2d} {nes[GES]:3d} {nes[WORLDNUM]:2d}')
        if nes[WORLDNUM] == 7 or nes[GES] in (6, 11) or f >= hi:
            print(f'  stop at {f}: W={nes[WORLDNUM]} GES={nes[GES]} OperMode={nes[OPERMODE]}')
            break


# --------------------------------------------------------------------------- reporting

def _key(key):
    t0, hold, second, ta, runpad, jumppad = key
    s = f't0={t0} hold={hold}'
    if second:
        s += f' +jump@+{second[0]} hold={second[1]}'
    if ta is not None:
        s = f'ta={ta} runpad={runpad} jumppad={jumppad} ' + s
    return s


def _row(m):
    f = m['fault']
    return (f'commit {m["commit"]}  cross480 {m["cross480"]}(y{m["y480"]},st{m["st480"]})  '
            f'lane {m["lane"]}  door {m["door"]}'
            f'  cap512 {m["cap512"]}  wedge {m["wedge"]}  maxx6900 {m["maxx6900"]:.2f}  '
            f'minYy {m["minYy"]}@{m["minYf"]}  fault {f[0] if f else "-"}')


def report(results, top=12, tag=''):
    got = [r for r in results if r[1]['commit'] is not None]
    beat = [r for r in got if r[1]['commit'] < TAS_COMMIT]
    lanes = [r for r in results if r[1]['lane'] is not None]
    print(f'\n== {tag}: {len(results)} runs | {len(got)} committed | {len(beat)} beat {TAS_COMMIT} | '
          f'{len(lanes)} flew over the face (lane) | {len(lanes) and sum(1 for r in lanes if r[1]["commit"])} '
          f'of those committed | {sum(1 for r in results if r[1]["fault"])} faults')
    if got:
        print('-- best commits')
        for key, m in sorted(got, key=lambda r: r[1]['commit'])[:top]:
            print(f'  {_key(key)}: commit {m["commit"]} ({m["commit"] - TAS_COMMIT:+d})  {_row(m)}')
    if lanes:
        print('-- earliest lane entry (x >= 480 with Y <= 127; the TAS never flies over: 6995)')
        for key, m in sorted(lanes, key=lambda r: r[1]['lane'])[:top]:
            print(f'  {_key(key)}: lane {m["lane"]} ({m["lane"] - TAS_LANE:+d})  {_row(m)}')
    print('-- earliest crossing of the face (x >= 480, any Y; TAS 6803)')
    for key, m in sorted((r for r in results if r[1]['cross480'] is not None),
                         key=lambda r: r[1]['cross480'])[:top]:
        print(f'  {_key(key)}: cross480 {m["cross480"]} ({m["cross480"] - TAS_CROSS480:+d})  {_row(m)}')
    print('-- deepest approach clearance (least Y while 465 <= x <= 490; TAS 151, lane = <= 127)')
    for key, m in sorted(results, key=lambda r: r[1]['minYy'])[:top]:
        print(f'  {_key(key)}: minYy {m["minYy"]}@{m["minYf"]}  {_row(m)}')
    print('-- furthest by 6900 (TAS 677.125)')
    for key, m in sorted(results, key=lambda r: -r[1]['maxx6900'])[:top]:
        print(f'  {_key(key)}: maxx6900 {m["maxx6900"]:.2f}  {_row(m)}')
    return beat


def sweep(jobs, njobs, state, pads):
    """Run every job on `njobs` workers; returns [(key, metrics)]."""
    out = []
    with mp.Pool(njobs, initializer=_init, initargs=(state, pads)) as pool:
        for r in pool.imap_unordered(_task, jobs, chunksize=2):
            out.append(r)
    return out


def arc_groups(results, top=12):
    """Group runs by their *arc footprint* in the face window (the `arc` rows) and flag groups
    whose members diverge afterwards.

    The point of the grouping: two runs that produce identical rows from 455 to 489 px (same x, same
    Y, same speed) have the same interaction with the column, so any difference in the tail is a
    pure time-phase effect against the rest of the room -- exactly the asymmetry that makes a faster
    arc useless.  A group with one distinct tail means the arc does not matter from there on.
    """
    groups = {}
    for key, m in results:
        groups.setdefault(tuple(m['arc']), []).append((key, m))
    multi = [(sig, g) for sig, g in groups.items() if len(g) > 1]
    print(f'\n== arc groups: {len(results)} runs -> {len(groups)} distinct face arcs, '
          f'{len(multi)} of them produced by more than one run')
    same = 0
    for sig, g in sorted(multi, key=lambda sg: -len(sg[1]))[:top]:
        tails = {(m['commit'], m['fault'] and m['fault'][0], round(m['maxx6900'], 2),
                  m['lane']) for _, m in g}
        if len(tails) == 1:
            same += 1
            continue
        print(f'-- arc {len(sig)} rows, {len(g)} runs, {len(tails)} distinct tails  (same shape, '
              f'different outcome)')
        for key, m in g[:top]:
            print(f'   {_key(key)}: {_row(m)}')
    print(f'   ({same} multi-run arcs had a single, identical tail)')
    return groups


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument('--family', default='a', choices=['a', 'b', 'c', 'd'])
    ap.add_argument('--runpad', type=int, default=None,
                    help='raw pad bits OR-ed into the run-up and recovery pads of families b/c/d '
                         '(default 0 for b, 65 = RIGHT+B for c and d)')
    ap.add_argument('--jumppad', type=int, default=A_RIGHT,
                    help='pad used on the press frames (default 129 = A+RIGHT; 193 = A+B+RIGHT '
                         'truncates the arc at Y=140)')
    ap.add_argument('--t0', type=int, nargs=2, default=[6740, 6790], metavar=('T0MIN', 'T0MAX'))
    ap.add_argument('--hold', type=int, nargs=2, default=[1, 40], metavar=('HMIN', 'HMAX'))
    ap.add_argument('--ta', type=int, nargs='+', default=[6771],
                    help='family B: clear A from this frame to t0-1 (kill the TAS jump)')
    ap.add_argument('--third', action='store_true', help='family A + the 3-parameter extension')
    ap.add_argument('--off2', type=int, nargs='+', default=[24, 28, 32, 36, 40])
    ap.add_argument('--hold2', type=int, nargs='+', default=[4, 8, 16, 24])
    ap.add_argument('--hold1', type=int, nargs='+', default=[8, 16, 24],
                    help='with --third: the coarse first-jump holds')
    ap.add_argument('--slack', type=int, default=120, help='frames past the TAS commit before giving up')
    ap.add_argument('--jobs', type=int, default=24)
    ap.add_argument('--top', type=int, default=12)
    ap.add_argument('--out', default='', help='write every result as JSON')
    ap.add_argument('--bench', action='store_true', help='only the baseline (the untouched TAS)')
    ap.add_argument('--trace', type=int, nargs=2, metavar=('T0', 'HOLD'),
                    help='dump one run per-frame instead of sweeping')
    ap.add_argument('--lo', type=int, default=6760, help='with --trace: first frame printed')
    ap.add_argument('--hi', type=int, default=6900, help='with --trace: last frame printed')
    ap.add_argument('--arcs', action='store_true',
                    help='group the sweep by face-arc footprint and look for tail divergence '
                         '(implies --family d; use --arc-to to shorten the horizon)')
    ap.add_argument('--arc-to', type=int, default=6900,
                    help='with --arcs: last frame emulated (the grouping only needs the tail start)')
    ap.add_argument('--trace-second', type=int, nargs=2, metavar=('OFF2', 'HOLD2'))
    args = ap.parse_args(argv)

    state, pads = load_state()
    _init(state, pads)
    runpad = args.runpad if args.runpad is not None else (65 if args.family in ('c', 'd') else 0)
    if args.trace:
        ta = args.ta[0] if args.family in ('b', 'c', 'd') else None
        jp = args.jumppad if args.family != 'c' else args.jumppad
        trace(args.trace[0], args.trace[1],
              tuple(args.trace_second) if args.trace_second else None, ta,
              lo=args.lo, hi=args.hi, runpad=runpad, jumppad=jp)
        print('baseline:', run(pads, TAS_COMMIT - T + args.slack))
        return
    if args.bench:
        b = run(pads, TAS_COMMIT - T + args.slack)
        print('baseline (untouched TAS from the state at %d): %s' % (T, b))
        print(f'expect commit {TAS_COMMIT}, cross480 {TAS_CROSS480}, lane {TAS_LANE}, door {TAS_DOOR}, '
              f'cap512 {TAS_CAP512}, maxx6900 {TAS_X6900}, minYy 148')
        return

    horizon = TAS_COMMIT - T + args.slack
    jobs = []
    tag = 'family A, 2-param'
    if args.family == 'a':
        for t0 in range(args.t0[0], args.t0[1] + 1):
            for hold in range(args.hold[0], args.hold[1] + 1):
                jobs.append((t0, hold, None, horizon, None, 0, A_RIGHT))
    else:
        for ta in args.ta:
            for t0 in range(args.t0[0], args.t0[1] + 1):
                for hold in range(args.hold[0], args.hold[1] + 1):
                    jobs.append((t0, hold, None, horizon, ta, runpad, args.jumppad))
        tag = f'family {args.family.upper()} (ta={args.ta}, runpad={runpad}), 2-param'
    njobs = args.jobs or (os.cpu_count() or 4)
    if args.arcs:
        args.family = 'd'
        runpad = 65 if args.runpad is None else args.runpad
        jobs = [(t0, hold, None, args.arc_to - T, ta, runpad, args.jumppad)
                for ta in args.ta
                for t0 in range(args.t0[0], args.t0[1] + 1)
                for hold in range(args.hold[0], args.hold[1] + 1)]
        print(f'arc grouping: t0 {args.t0[0]}..{args.t0[1]}, hold {args.hold[0]}..{args.hold[1]}, '
              f'{len(jobs)} runs to frame {args.arc_to} on {njobs} workers')
        results = sweep(jobs, njobs, state, pads)
        report(results, args.top, 'arcs')
        groups = arc_groups(results, args.top)
        if args.out:
            with open(args.out, 'w') as fh:
                json.dump([{'t0': k[0], 'hold': k[1], 'second': list(k[2]) if k[2] else None,
                            'ta': k[3], 'runpad': k[4], 'jumppad': k[5], 'arc': [list(r) for r in m['arc']],
                            **{kk: vv for kk, vv in m.items() if kk != 'arc'}} for k, m in results], fh)
            print(f'wrote {len(results)} rows to {args.out}')
        return
    print(f'{tag}: t0 {args.t0[0]}..{args.t0[1]}, hold {args.hold[0]}..{args.hold[1]}, '
          f'{len(jobs)} runs on {njobs} workers (state {T}, objective {TAS_COMMIT})')
    results = sweep(jobs, njobs, state, pads)
    report(results, args.top, tag)

    if args.third:
        jobs3 = [(t0, h1, (off2, h2), horizon,
                  (args.ta[0] if args.family in ('b', 'c', 'd') else None), runpad, args.jumppad)
                 for t0 in range(args.t0[0], args.t0[1] + 1)
                 for h1 in args.hold1 for off2 in args.off2 for h2 in args.hold2]
        print(f'\n3-param extension: {len(jobs3)} runs on {njobs} workers')
        res3 = sweep(jobs3, njobs, state, pads)
        report(res3, args.top, tag + ', 3-param')
        results += res3

    if args.out:
        with open(args.out, 'w') as fh:
            json.dump([{'t0': k[0], 'hold': k[1], 'second': list(k[2]) if k[2] else None,
                        'ta': k[3], 'runpad': k[4], 'jumppad': k[5], **m} for k, m in results], fh)
        print(f'\nwrote {len(results)} rows to {args.out}')


if __name__ == '__main__':
    main()
