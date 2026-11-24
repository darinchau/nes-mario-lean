"""R3: route/trick-level input search with a *transition-level* objective.

Why this tool exists (see notes/36 T4 + notes/35 T3):

  A level's contribution to the run time is not its duration but the frame at
  which the NEXT level reaches `controlStart`, and that hand-off is a staircase
  with period 21 (one step of +21 frames per period, flat runs `s` wide).  So the
  only thing worth searching is

      "does some input change move the next controlStart EARLIER?"

  and a change only pays when it moves the hand-off event earlier by at least
  `need = 21 - s` frames (margin.py computes s and need per hand-off).  Existing
  tools (tools/search) optimise x-position/short-horizon scores, which produces
  the 1-mutation local optima reported in notes/36; this tool optimises the
  hand-off frame itself.

Search strategy
  exhaustive single-frame (optionally 2-frame) mutations over a window of the
  TAS, three stages, cheapest first:
    stage 0  divergence prune: replay the mutation for H frames; if the 2 KiB RAM
             is bit-identical to the TAS reference at the same frame, the futures
             are identical and the mutation cannot help (exact, no heuristic).
    stage 1  local objective: the segment's end *event* (flagpole grab = first
             GES 4/5 frame, or the area change for a pipe), which is a good
             proxy for the hand-off when the hand-off is razor.
    stage 2  true objective: the next `controlStart` frame (needs the full
             level-end sequence, ~700 frames), run only for candidates that beat
             the baseline event frame.

CLI
    python tools/route/explore.py --bucket 195:563 --event area --need 1 --budget 1800
    python tools/route/explore.py --bucket 951:1287 --event grab --need 1 \
        --ctrl-target 1942 --budget 1800 --jobs 6
"""
import argparse
import json
import os
import sys
import time

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

from search import harness as H          # noqa: E402
from search import movie as M            # noqa: E402
from search import nes as N              # noqa: E402
from search.nes import Emu, RAM          # noqa: E402

CACHE = os.path.join(N.ROOT, '.cache')
RAM_NPY = os.path.join(CACHE, 'route_tas_ram.npy')

# pads worth trying in a single frame (dirs + A/B + the common combos)
ALPHABET = [0x00, 0x01, 0x02, 0x03, 0x80, 0x81, 0x82, 0x83,
            0x40, 0x41, 0x84, 0x44, 0xC0, 0xC1]

_X = RAM['Player_X_Position']
_Y = RAM['Player_Y_Position']
_W = RAM['WorldNumber']
_L = RAM['LevelNumber']
_A = RAM['AreaNumber']


# ---------------------------------------------------------------------------
# reference RAM trace (shared with workers through a memmap)
# ---------------------------------------------------------------------------

def tas_ram(rebuild=False):
    if os.path.exists(RAM_NPY) and not rebuild:
        return np.load(RAM_NPY, mmap_mode='r')
    pads = M.tas_pads()
    emu = Emu(N.ROM)
    out = np.zeros((len(pads), 2048), np.uint8)
    for i, p in enumerate(pads):
        emu.step(p)
        out[i] = np.frombuffer(emu.ram(), dtype=np.uint8)
    np.save(RAM_NPY, out)
    return np.load(RAM_NPY, mmap_mode='r')


# ---------------------------------------------------------------------------
# objectives
# ---------------------------------------------------------------------------

def key(n):
    return (int(n[_W]), int(n[_L]), int(n[_A]))


def obj_event(mode, key0):
    """Predicate for the segment's end event."""
    if mode == 'axe':
        # 8-4 only: the run ends when the axe is touched (OperMode 2).  There is
        # no frame rule at the axe, so a 1-frame gain here is a 1-frame gain.
        def f(n, i):
            return int(n[RAM['OperMode']]) == 2
        return f

    if mode == 'grab':
        def f(n, i):
            return int(n[RAM['GameEngineSubroutine']]) in (4, 5)
        return f

    def f(n, i):
        return key(n) != key0
    return f


def obj_ctrl(n, i):
    return (int(n[RAM['OperMode']]) == 1 and int(n[RAM['OperMode_Task']]) == 3
            and int(n[RAM['GameEngineSubroutine']]) == 8)


def fullx(n):
    """Level-absolute x: Player_X_Position wraps at 256, Player_PageLoc carries."""
    return int(n[RAM['Player_PageLoc']]) * 256 + int(n[_X])


def invalid(n, prev_x):
    """Death / pit heuristic: level-absolute x jumped backwards (level reload) or he fell."""
    x = fullx(n)
    if x + 40 < prev_x:
        return True
    return int(n[_Y]) > 0xE8


# ---------------------------------------------------------------------------
# one mutation: stage 0 prune -> stage 1 event -> (stage 2) ctrl
# ---------------------------------------------------------------------------

def run_mutation(state, pads, f, alt, horizon, event_pred, ctrl_target, ref,
                 use_invalid=True, cap=None):
    """Returns dict(event=..., ctrl=..., pruned=bool)."""
    emu = Emu(N.ROM)
    emu.load(state)
    n = emu.nes
    key0 = key(n)
    prev_x = fullx(n)
    alt = tuple(alt) if not isinstance(alt, int) else (alt,)
    # stage 0: divergence prune over `horizon` frames
    for i in range(horizon):
        emu.step(alt[i] if i < len(alt) else pads[f + i])
        if np.array_equal(np.frombuffer(emu.ram(), dtype=np.uint8), ref[f + i]):
            # RAM-identical to the TAS at the same frame => the futures are
            # identical (RAM suffices, see notes/33), so the mutation cannot help.
            return dict(event=None, ctrl=None, pruned=True, div_at=None)
        prev_x = fullx(n)
    ev = None
    t = f + horizon
    limit = len(pads) if cap is None else min(cap, len(pads))
    while t < limit:
        emu.step(pads[t])
        t += 1
        if use_invalid and invalid(n, prev_x):
            break
        prev_x = fullx(n)
        if event_pred(n, t):
            ev = t
            break
    if ev is None or ctrl_target is None:
        return dict(event=ev, ctrl=None, pruned=False, div_at=None)
    # stage 2: continue with TAS pads until the next controlStart
    while t < len(pads) and t < ctrl_target + 200:
        emu.step(pads[t])
        t += 1
        if obj_ctrl(n, t):
            return dict(event=ev, ctrl=t, pruned=False, div_at=None)
    return dict(event=ev, ctrl=None, pruned=False, div_at=None)


_G = {}


def _init(ref_path, pads):
    _G['ref'] = np.load(ref_path, mmap_mode='r')
    _G['pads'] = pads


def _worker(job):
    """job = (savestate, frame, [alt pads]) -> list of results."""
    state, f, alts, horizon, mode, key0, ctrl_target, use_invalid, cap = job
    ref, pads = _G['ref'], _G['pads']
    ep = obj_event(mode, key0)
    out = []
    for alt in alts:
        r = run_mutation(state, pads, f, alt, horizon, ep, ctrl_target, ref,
                         use_invalid, cap)
        r.update(f=f, alt=int(alt) if isinstance(alt, int) else list(alt))
        out.append(r)
    return out


# ---------------------------------------------------------------------------
# driver
# ---------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--bucket', required=True, help='F:G  frames to mutate')
    ap.add_argument('--event', default='grab', choices=['grab', 'area', 'axe'])
    ap.add_argument('--ctrl-target', type=int, default=None,
                    help='baseline next controlStart frame (enables stage 2)')
    ap.add_argument('--need', type=int, default=None,
                    help='frames earlier required to gain a frame rule')
    ap.add_argument('--horizon', type=int, default=90)
    ap.add_argument('--pads', default=None, help='comma separated pad bytes')
    ap.add_argument('--jobs', type=int, default=6)
    ap.add_argument('--no-invalid', action='store_true',
                    help='disable the death heuristic (it fires spuriously in 8-4: '
                         'the turnaround room resets Player_X_Position and the falls '
                         'in the final room push Player_Y_Position above 0xE8)')
    ap.add_argument('--cap', type=int, default=None,
                    help='stop stage 1 at this frame (default: the baseline event frame, '
                         'i.e. we only care about EARLIER events). Makes the run '
                         'death-heuristic-free and bounded.')
    ap.add_argument('--span', type=int, default=1, choices=[1, 2, 3],
                    help='how many consecutive frames a mutation covers (default 1; '
                         '2 = coordinated pairs, the cheapest way past a one-frame '
                         'optimum)')
    ap.add_argument('--budget', type=float, default=1800.0, help='seconds')
    ap.add_argument('--out', default=None)
    ap.add_argument('--rebuild-ram', action='store_true')
    args = ap.parse_args()

    f0, f1 = (int(x) for x in args.bucket.split(':'))
    alpha = ([int(x, 0) for x in args.pads.split(',')] if args.pads else ALPHABET)
    ref = tas_ram(args.rebuild_ram)
    pads = M.tas_pads()
    h = H.TasHarness(pads)

    # baseline: TAS from f0 (unmutated) -> event, ctrl
    st0 = h.state_at(f0)
    n = h.emu
    h.emu.load(st0)
    key0 = key(n.nes)
    prev_x = fullx(n.nes)
    base_event = base_ctrl = None
    ep = obj_event(args.event, key0)
    t = f0
    while t < len(pads):
        h.emu.step(pads[t]); t += 1
        if not args.no_invalid and invalid(n.nes, prev_x):
            break
        prev_x = fullx(n.nes)
        if ep(n.nes, t):
            base_event = t
            break
    if base_event is not None:
        while t < len(pads):
            h.emu.step(pads[t]); t += 1
            if obj_ctrl(n.nes, t):
                base_ctrl = t
                break
    ctrl_target = args.ctrl_target if args.ctrl_target is not None else base_ctrl
    if args.cap is not None:
        cap = args.cap
    elif args.event == 'axe':
        cap = None
    else:
        cap = base_event
    print('bucket %d:%d  event mode=%s  base_event=%s base_ctrl=%s horizon=%d '
          'alphabet=%d budget=%.0fs' % (f0, f1, args.event, base_event, base_ctrl,
                                        args.horizon, len(alpha), args.budget))
    sys.stdout.flush()

    import itertools
    jobs = []
    for f in range(f0, min(f1, len(pads))):
        tp = tuple(int(x) for x in pads[f:f + args.span])
        alts = [c for c in itertools.product(alpha, repeat=args.span) if c != tp]
        if args.span == 1:
            alts = [c[0] for c in alts]
        if alts:
            jobs.append((h.state_at(f), f, alts, args.horizon, args.event,
                         key0, ctrl_target, not args.no_invalid, cap))
    n_mut = sum(len(j[2]) for j in jobs)
    print('%d frames, %d mutations queued' % (len(jobs), n_mut)); sys.stdout.flush()

    t_start = time.time()
    results = []
    import multiprocessing as mp
    with mp.Pool(args.jobs, initializer=_init,
                 initargs=(RAM_NPY, pads)) as pool:
        for i, rs in enumerate(pool.imap_unordered(_worker, jobs, chunksize=1)):
            results.extend(rs)
            if (i + 1) % 50 == 0:
                el = time.time() - t_start
                print('  %d/%d frames, %d results, %.0fs'
                      % (i + 1, len(jobs), len(results), el)); sys.stdout.flush()
            if time.time() - t_start > args.budget:
                print('BUDGET reached after %d/%d frames (%d mutations)'
                      % (i + 1, len(jobs), len(results)))
                break

    pruned = sum(1 for r in results if r['pruned'])
    out = args.out or os.path.join(CACHE, 'route_explore_%d_%d.json' % (f0, f1))
    with open(out, 'w') as f:          # dump first: a reporting bug must not lose data
        json.dump(dict(bucket=[f0, f1], event_mode=args.event, horizon=args.horizon,
                       base_event=base_event, base_ctrl=base_ctrl,
                       n=len(results), pruned=pruned, results=results), f)
    scored = [r for r in results if r['event'] is not None]
    good = [r for r in scored if base_event is None or r['event'] < base_event]
    best_ctrl = [r for r in results if r['ctrl'] is not None
                 and (base_ctrl is None or r['ctrl'] < base_ctrl)]
    print('')
    print('%d mutations, %d pruned (RAM-identical within %d frames), %d reached an '
          'event (base %s), %d earlier than base, %d earlier controlStart (base %s)'
          % (len(results), pruned, args.horizon, len(scored), base_event, len(good),
             len(best_ctrl), base_ctrl))
    for r in sorted(scored, key=lambda r: (r['event'], r['f']))[:25]:
        d = (base_event - r['event']) if base_event is not None else None
        dc = (base_ctrl - r['ctrl']) if (r['ctrl'] is not None and base_ctrl) else None
        pad = (('0x%02x' % r['alt']) if isinstance(r['alt'], int)
               else '/'.join('0x%02x' % a for a in r['alt']))
        # delta printed as (event - base): negative = earlier = better
        print('  f=%5d pad=%s  event=%s (%+d)  ctrl=%s (%s)' % (
            r['f'], pad, r['event'],
            (r['event'] - base_event) if base_event is not None else 0, r['ctrl'],
            ('%+d' % (r['ctrl'] - base_ctrl))
            if (r['ctrl'] is not None and base_ctrl is not None) else '-'))
    if args.need is not None and base_event is not None:
        ok = [r for r in scored if base_event - r['event'] >= args.need]
        print('  %d candidates reach need=%d' % (len(ok), args.need))
    print('wrote', out)


if __name__ == '__main__':
    main()
