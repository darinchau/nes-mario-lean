"""R3 G1: per-hand-off frame-rule margin, computed from the TAS RAM trace + sweeps.

Definition used throughout (validated empirically by the staircase sweep, see
notes/35 §5 and notes/36 §Frame rule):

  For a hand-off (level end -> next level's first control frame) the map
  C = (pole/event frame) -> (next control-start frame) is a staircase with
  period 21 (one step of +21 per period, flat runs exactly 21 wide), i.e.

      C(P + k) = C(P)          for 0 <= k <= s          ("slack" s, measured)
      C(P + k) = C(P) + 21     for s < k <= s + 21
  and, by that same periodicity,

      C(P - (20 - s) - 1) = C(P(P)) - 21.

  So the level-end must happen `need = 21 - s` frames EARLIER to gain one frame
  rule, and the net saving when it does is `net = s` frames.

Every number here is measured, not assumed:
  * the trace gives the event frames (pole = first GES=5 frame, load = first frame
    whose (world,level,area) key changes, control = first OperMode=1/Task=3/GES=8
    frame after the load) plus `IntervalTimerControl` and the BCD timer display;
  * `staircase()` inserts k input-ignoring frames at the segment's control start
    (Mario stands still, so the whole segment replays k frames later, in the same
    relative phase) and records the event frame.

CLI
    python tools/route/margin.py                 # table for every hand-off (uses cache)
    python tools/route/margin.py --rebuild       # rebuild the RAM trace + all sweeps
    python tools/route/margin.py --jobs 6        # parallel sweep workers
    python tools/route/margin.py --ks 0,1,2,4    # explicit k set
"""
import argparse
import json
import os
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))          # tools/

from search import harness as H          # noqa: E402
from search import movie as M            # noqa: E402
from search import nes as N              # noqa: E402
from search import slack as SL           # noqa: E402
from search import trace as T            # noqa: E402
from search.nes import Emu, RAM          # noqa: E402

CACHE = os.path.join(N.ROOT, '.cache')
OUT_JSON = os.path.join(CACHE, 'route_margin.json')
TAS_OBJECTIVE = H.TAS_OBJECTIVE          # 17671


# ---------------------------------------------------------------------------
# trace / event definitions
# ---------------------------------------------------------------------------

def trace(rebuild=False):
    return SL.load_trace(rebuild=rebuild)


def key_of(emu):
    n = emu.nes
    return (n[RAM['WorldNumber']], n[RAM['LevelNumber']], n[RAM['AreaNumber']])


def _is_ctrl(emu):
    n = emu.nes
    return (n[RAM['OperMode']] == 1 and n[RAM['OperMode_Task']] == 3
            and n[RAM['GameEngineSubroutine']] == 8)


def event_frame(emu, pads, idx, key0, mode, nframes):
    """Step `nframes` frames (pads starting at pads[idx]) and return the step offset of
    the requested event, or None.  Event definitions:
      'area' - first frame whose (world,level,area) key differs from key0
      'ctrl' - first control-start frame *after* that area change
      'axe'  - first frame with OperMode=2 (axe metatile)
    """
    area_at = None
    for i in range(nframes):
        emu.step(pads[idx + i] if idx + i < len(pads) else 0)
        if mode == 'axe':
            if emu.nes[RAM['OperMode']] == 2:
                return i
            continue
        if area_at is None:
            if key_of(emu) != key0:
                area_at = i
                if mode == 'area':
                    return i
        elif _is_ctrl(emu):
            return i
    return None


# ---------------------------------------------------------------------------
# staircase (multiprocessing worker)
# ---------------------------------------------------------------------------

def _worker(job):
    state, pads, insert_at, k, mode = job
    emu = Emu(N.ROM)
    emu.load(state)
    for _ in range(k):
        emu.step(0)
    key0 = key_of(emu)
    nf = min(4200, len(pads) - insert_at)
    # NOTE: after the k idle frames we replay the TAS input stream *from* `insert_at`
    # (not from insert_at+k), i.e. the whole route plays out k frames later in the
    # level.  That is the perturbation notes/35-36 use (``insert k idle frames''),
    # and it is the one with d_pole = k; deleting pads as well would change the route.
    off = event_frame(emu, pads, insert_at, key0, mode, nf)
    if off is None:
        return (k, None)
    # `off` counts steps after the k idle frames -> the abs frame is insert_at+k+off
    return (k, insert_at + k + off)


def staircase(pool, h, insert_at, ks, mode='ctrl'):
    state = h.state_at(insert_at)
    pads = h.pads
    jobs = [(state, pads, insert_at, k, mode) for k in ks]
    res = pool.map(_worker, jobs, chunksize=1)
    return dict(res)


# ---------------------------------------------------------------------------
# hand-off table
# ---------------------------------------------------------------------------

def handoffs(t):
    """Every level/sub-level transition of the TAS, with the frames that matter."""
    trs = SL.transitions(t)
    w, l, a = T.tr(t, 'world'), T.tr(t, 'level'), T.tr(t, 'area')
    out = []
    for i, r in enumerate(trs):
        cur, nxt = r['cur'], r['nxt']
        ctrl = r['control']
        if ctrl is None:
            continue
        insert_at = ctrl
        name = 'W%d-%da%d' % (cur['world'] + 1, cur['level'] + 1, cur['area'])
        nxt_name = ('W%d-%da%d' % (nxt['world'] + 1, nxt['level'] + 1, nxt['area'])
                    if nxt is not None else 'AXE')
        kind = r['kind']
        # the "lever": the frame whose phase determines the hand-off
        if kind == 'flag':
            lever = r['flag']                      # first GES=5 (PlayerEndLevel)
            lever_name = 'pole'
        else:
            lever = cur['enter']                   # the pipe entry / area change
            lever_name = 'enter'
        out.append(dict(i=i, name=name, next=nxt_name, kind=kind, ctrl=ctrl,
                        lever=lever, lever_name=lever_name, load=r['end'],
                        length=r['length'], timer_at_flag=r['timer_at_flag'],
                        tasks=r['tasks']))
    return out


def measure(t, pool, handoffs_all, ks, modes, rebuild, insert_at='lever'):
    h = H.TasHarness(M.tas_pads())
    out = []
    for ho in handoffs_all:
        row = dict(ho)
        row['insert_at'] = ho[insert_at] if insert_at in ho else ho['ctrl']
        row['points'] = {}
        use = ['axe'] if ho['kind'] == 'axe' else modes
        for mode in use:
            pts = staircase(pool, h, row['insert_at'], ks, mode)
            base = pts.get(0)
            d = {k: (None if f is None else f - base) for k, f in pts.items()}
            flat = [k for k, dd in d.items() if dd == 0]
            step = next(((k, dd) for k, dd in sorted(d.items())
                         if dd is not None and dd != 0), None)
            row['points'][mode] = dict(base=base, d=d, slack=max(flat) if flat else None,
                                       first_step=step)
        # RAM facts at the lever frame and at the load frame
        h.emu.load(h.state_at(ho['lever']))
        row['itc_at_lever'] = int(h.emu.nes[RAM['IntervalTimerControl']])
        row['sftask_at_lever'] = int(h.emu.nes[0x0746])
        h.emu.load(h.state_at(ho['load']))
        row['itc_at_load'] = int(h.emu.nes[RAM['IntervalTimerControl']])
        out.append(row)
        pm = row['points'].get('ctrl') or row['points'].get('axe')
        print('  %-10s -> %-10s insert=%5d ctrl=%5d lever(%s)=%5d itc=%2d load=%5d '
              'itc=%2d slack=%s step=%s' % (
                  row['name'], row['next'], row['insert_at'],
                  row['ctrl'], row['lever_name'],
                  row['lever'], row['itc_at_lever'], row['load'], row['itc_at_load'],
                  pm['slack'], pm['first_step']))
    return out


def summarise(rows):
    print()
    print('| level | lever | ctrl start | load (next area) | next ctrl | timer@flag | '
          'slack s | need = 21-s | net = s |')
    print('|---|---|---|---|---|---|---|---|---|')
    for r in rows:
        p = r['points'].get('ctrl') or r['points'].get('axe')
        s = p['slack']
        if s is None:
            need = net = '?'
        else:
            need, net = 21 - s, s
        print('| %s -> %s | %s %d | %d | %d | %s | %s | %s | %s | %s |' % (
            r['name'], r['next'], r['lever_name'], r['lever'], r['ctrl'], r['load'],
            p['base'], r['timer_at_flag'], s, need, net))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--rebuild', action='store_true')
    ap.add_argument('--jobs', type=int, default=6)
    ap.add_argument('--ks', default=None)
    ap.add_argument('--modes', default='ctrl,area')
    ap.add_argument('--insert-at', default='lever', choices=['lever', 'ctrl'],
                    help='where the k idle frames go: the hand-off lever (pole / '
                         'pipe entry, inputs do not matter there -> no deaths) or '
                         'the level control start (fragile: the route can die)')
    args = ap.parse_args()

    ks = ([int(x) for x in args.ks.split(',')] if args.ks
          else list(range(0, 45)))
    modes = args.modes.split(',')

    t = trace(rebuild=args.rebuild)
    SL.print_table(SL.transitions(t))
    hos = handoffs(t)

    import multiprocessing as mp
    if os.path.exists(OUT_JSON) and not args.rebuild:
        with open(OUT_JSON) as f:
            cached = json.load(f)
        if (cached.get('ks') == ks and cached.get('modes') == modes
                and cached.get('insert_at', 'ctrl') == args.insert_at):
            print('\ncached result (%s)' % OUT_JSON)
            summarise(cached['rows'])
            return
    with mp.Pool(args.jobs) as pool:
        rows = measure(t, pool, hos, ks, modes, args.rebuild, args.insert_at)
    with open(OUT_JSON, 'w') as f:
        json.dump(dict(ks=ks, modes=modes, insert_at=args.insert_at, rows=rows),
                  f, indent=1)
    summarise(rows)


if __name__ == '__main__':
    main()
