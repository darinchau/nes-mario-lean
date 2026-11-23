"""Frame-rule / level-transition timing analysis.

Mechanism (verified in `.cache/smb.asm`, see notes/36 §Frame rule):
  * NMI timer chain: `TimerControl` $0747 freezes everything while nonzero; otherwise
    `IntervalTimerControl` $077F counts 0..$14 (21 frames).  Every frame the *frame*
    timers `SelectTimer` $0780-$0794 decrement; only when $077F wraps do the *interval*
    timers $0795-$07A3 decrement too.
  * `GameTimerCtrlTimer` $0787 (a frame timer) is reset to $18 = 24 every tick, so the
    in-game countdown display ($07F8-$07FA) drops 1 unit every 24 frames.
  * Level end is a task machine `StarFlagTaskControl` $0746 (RunStarFlagObj $D2D9):
      task0 GameTimerFireworks (1 frame)
      task1/2 AwardGameTimerPoints: subtracts 1 timer unit *per frame* and then
             increments the task -> the tally costs exactly (timer display at flag) frames
      task3 RaiseFlagSetoffFworks: raises the flag 1 px/frame to y=$72, then sets
             EnemyIntervalTimer and increments the task
      task4 DelayToAreaEnd: waits for EnemyIntervalTimer ($0796, an *interval* timer,
             21-frame quantum) and for the end-of-level music to finish
      task5 -> FlagpoleRoutine's NextArea ($B315): LevelNumber++, AreaNumber++,
             LoadAreaPointer, ChgAreaMode -- the next area starts on that frame.
  So a level end costs `timer_display + fixed_tail`, where the tail contains an
  interval-timer wait.  Consequence: saving frames inside a level does not translate
  1:1 into the next level starting earlier (it also *raises* the timer display at the
  flag, lengthening the tally).

`staircase()` measures the whole thing empirically: insert k input-ignoring frames at
the level's control-start frame (Mario stands still, so the rest of the level plays out
byte-identically k frames later) and record when the next area loads.  load(k) is the
ground truth "finish the level k frames later" curve; the number of k that leave the
load frame unchanged is the slack the TAS has, and the step height gives the quantum.

CLI:
    python tools/search/slack.py                 # mechanism table from the cached trace
    python tools/search/slack.py --stair        # + k=0..21 staircase for every transition
    python tools/search/slack.py --stair --ks 0,1,2,4,8,16,21
"""
import os
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

from search import harness as H          # noqa: E402
from search import movie as M            # noqa: E402
from search import nes as N              # noqa: E402
from search import trace as T            # noqa: E402
from search.nes import Emu, RAM          # noqa: E402

TRACE_CSV = os.path.join(N.ROOT, '.cache', 'tas_trace.csv')


def load_trace(rebuild=False):
    if os.path.exists(TRACE_CSV) and not rebuild:
        return np.loadtxt(TRACE_CSV, delimiter=',', skiprows=1, dtype=np.uint8)
    pads = M.tas_pads()
    t = T.trace(pads)
    os.makedirs(os.path.dirname(TRACE_CSV), exist_ok=True)
    np.savetxt(TRACE_CSV, t, fmt='%d', delimiter=',', header=','.join(T.NAMES), comments='')
    return t


def timer_display(t, frame):
    return int(T.tr(t, 'gt0')[frame]) * 100 + int(T.tr(t, 'gt1')[frame]) * 10 + int(T.tr(t, 'gt2')[frame])


def level_sequences(t):
    """Split the movie into consecutive (world,level,area) visits."""
    w, l, a = T.tr(t, 'world'), T.tr(t, 'level'), T.tr(t, 'area')
    key = w.astype(np.int32) * 65536 + l.astype(np.int32) * 256 + a.astype(np.int32)
    bounds = [0] + [int(i) for i in np.nonzero(key[1:] != key[:-1])[0] + 1] + [len(t)]
    return [dict(enter=bounds[i], end=bounds[i + 1], world=int(w[bounds[i]]),
                 level=int(l[bounds[i]]), area=int(a[bounds[i]]))
            for i in range(len(bounds) - 1)]


def _first(t, name, seq, value, skip=0):
    lo = min(seq['enter'] + skip, seq['end'])
    col = T.tr(t, name)[lo:seq['end']]
    idx = np.nonzero(col == value)[0]
    return None if len(idx) == 0 else int(idx[0] + lo)


def control_start(t, seq):
    """First frame of real player control: OperMode=1, OperMode_Task=3, GES=8 (notes/30)."""
    oper = T.tr(t, 'oper')
    task = T.tr(t, 'task')
    ges = T.tr(t, 'ges')
    for f in range(seq['enter'], seq['end']):
        if oper[f] == 1 and task[f] == 3 and ges[f] == 8:
            return f
    return None


def flagpole(t, seq):
    """First GES=5 frame inside `seq` (skip the first frames: GES can carry over on load)."""
    return _first(t, 'ges', seq, 5, skip=30)


def transitions(t):
    """Consecutive area visits with the timing facts for each transition."""
    seqs = level_sequences(t)
    sft = T.tr(t, 'sftask')
    out = []
    for i in range(len(seqs) - 1):
        cur, nxt = seqs[i], seqs[i + 1]
        fp = flagpole(t, cur)
        cs = control_start(t, cur)
        kind = 'flag' if fp is not None else 'other'
        # star-flag task progression inside this sequence
        tasks = []
        if fp is not None:
            prev = None
            for f in range(fp, nxt['enter'] + 1):
                v = int(sft[f])
                if v != prev:
                    tasks.append((f, v))
                    prev = v
        out.append(dict(i=i, cur=cur, nxt=nxt, enter=cur['enter'], end=nxt['enter'],
                        length=nxt['enter'] - cur['enter'], control=cs, flag=fp, kind=kind,
                        timer_at_flag=None if fp is None else timer_display(t, fp),
                        timer_at_end=timer_display(t, nxt['enter']),
                        tasks=tasks))
    # final segment: last area -> axe (OperMode=2); no level end, so event = axe touch
    last = seqs[-1]
    axe = None
    oper = T.tr(t, 'oper')
    idx = np.nonzero(oper[last['enter']:] == 2)[0]
    if len(idx):
        axe = int(idx[0] + last['enter'])
    if axe is not None:
        cs = control_start(t, last)
        fp = flagpole(t, last)
        tasks = []
        sft = T.tr(t, 'sftask')
        prev = None
        for f in range(last['enter'], axe + 1):
            v = int(sft[f])
            if v != prev:
                tasks.append((f, v))
                prev = v
        out.append(dict(i=len(seqs) - 1, cur=last, nxt=None, enter=last['enter'], end=axe,
                        length=axe - last['enter'], control=cs, flag=fp, kind='axe',
                        timer_at_flag=None if fp is None else timer_display(t, fp),
                        timer_at_end=timer_display(t, axe), tasks=tasks))
    return out


def print_table(trs):
    print('%3s %-11s %-11s %8s %8s %8s %8s %6s %s' % (
        '#', 'from', 'to', 'ctrl', 'flag', 'load', 'len', 'timer', 'starflag tasks (frame:task)'))
    for r in trs:
        c = 'W%d-%d a%d' % (r['cur']['world'] + 1, r['cur']['level'] + 1, r['cur']['area'])
        n = 'W%d-%d a%d' % (r['nxt']['world'] + 1, r['nxt']['level'] + 1, r['nxt']['area']) if r['nxt'] else 'AXE'
        print('%3d %-11s %-11s %8s %8s %8d %8d %6s %s' % (
            r['i'], c, n, r['control'], r['flag'], r['end'], r['length'],
            r['timer_at_flag'], ' '.join('%d:%d' % tk for tk in r['tasks'])))


# ---------------------------------------------------------------------------
# staircase
# ---------------------------------------------------------------------------

def key_of(emu):
    n = emu.nes
    return (n[RAM['WorldNumber']], n[RAM['LevelNumber']], n[RAM['AreaNumber']])


def staircase(h, insert_at, ks=(0,), limit=4000, event='area'):
    """Insert k idle frames at `insert_at`; return [(k, abs_frame_of_event)].

    event='area': first frame the (world,level,area) key changes.
    event='axe' : first frame with OperMode=2 (axe metatile touched).
    """
    pads = h.pads
    base_state = h.state_at(insert_at)
    out = []
    for k in ks:
        emu = Emu(h.rom)
        emu.load(base_state)
        for _ in range(k):
            emu.step(0)
        k0 = key_of(emu)
        rel = None
        for i in range(min(limit, len(pads) - insert_at)):
            emu.step(pads[insert_at + i])
            if event == 'axe':
                if emu.nes[RAM['OperMode']] == 2:
                    rel = i
                    break
            elif key_of(emu) != k0:
                rel = i
                break
        out.append((k, None if rel is None else insert_at + k + rel))
    return out


def delete_probe(h, at, event='axe', limit=6000, k=1):
    """Zero the input on movie frame `at` only, then play the TAS inputs; return event frame.

    This is the dual of `staircase`: instead of *inserting* k idle frames (which
    shifts every later input one frame late) it *deletes* one frame of input, so the
    route stays in phase and we can see whether the loss transfers 1:1 to the level
    end (no absorption) or is absorbed by the frame rule.
    """
    pads = h.pads
    emu = Emu(h.rom)
    emu.load(h.state_at(at))
    k0 = key_of(emu)
    for i in range(min(limit, len(pads) - at)):
        p = 0 if i < k else pads[at + i]
        emu.step(p)
        if event == 'axe':
            if emu.nes[RAM['OperMode']] == 2:
                return at + i
        elif key_of(emu) != k0:
            return at + i
    return None


def staircase_all(h, trs, ks):
    print('\nStaircase: k idle frames inserted at the segment control start, then the TAS inputs;')
    print('event = first frame the (world,level,area) key changes.  d = load(k) - load(0).\n')
    res = []
    for r in trs:
        insert_at = r['control'] if r['control'] is not None else r['enter'] + 30
        if r['length'] > 2600:
            print('%3d %-20s SKIP (segment too long: %d frames)' % (r['i'], label(r), r['length']))
            continue
        pts = staircase(h, insert_at, ks, event='axe' if r['kind'] == 'axe' else 'area')
        base = pts[0][1]
        d = [(k, None if f is None else f - base) for k, f in pts]
        flat = [k for k, dd in d if dd == 0]
        step = next(((k, dd) for k, dd in d if dd not in (0, None)), None)
        res.append(dict(i=r['i'], insert_at=insert_at, base=base, points=d, slack=max(flat) if flat else None, step=step))
        print('%3d %-20s insert=%5d load(0)=%5d slack=%s first_step=%s' % (
            r['i'], label(r), insert_at, base, max(flat) if flat else None, step))
        print('     ' + ' '.join('%d:%s' % (k, '-' if dd is None else '%+d' % dd) for k, dd in d))
    return res


def label(r):
    return 'W%d-%d a%d' % (r['cur']['world'] + 1, r['cur']['level'] + 1, r['cur']['area'])


def main(argv):
    t = load_trace(rebuild='--rebuild' in argv)
    trs = transitions(t)
    print_table(trs)
    if '--stair' in argv:
        ks = list(range(0, 22))
        if '--ks' in argv:
            ks = [int(x) for x in argv[argv.index('--ks') + 1].split(',')]
        h = H.TasHarness()
        staircase_all(h, trs, ks)
    if '--delete-at' in argv:
        ats = [int(x) for x in argv[argv.index('--delete-at') + 1].split(',')]
        event = 'axe' if '--event' not in argv else argv[argv.index('--event') + 1]
        h = H.TasHarness()
        print('\nDeletion probe (zero the input on one frame), event=%s' % event)
        kk = 1
        if '--delete-k' in argv:
            kk = [int(x) for x in argv[argv.index('--delete-k') + 1].split(',')]
            kk = kk if isinstance(kk, list) else [kk]
        for at in ats:
            for k in kk:
                f = delete_probe(h, at, event=event, k=k)
                print('  delete at %5d k=%2d -> event frame %s' % (at, k, f))
    if '--probe' in argv:
        # insertion probe at an arbitrary movie frame (e.g. deep inside 8-4)
        ats = [int(x) for x in argv[argv.index('--probe') + 1].split(',')]
        ks = list(range(0, 22))
        if '--ks' in argv:
            ks = [int(x) for x in argv[argv.index('--ks') + 1].split(',')]
        event = 'axe' if '--event' not in argv else argv[argv.index('--event') + 1]
        h = H.TasHarness()
        print('\nInsertion probe, event=%s: k idle frames inserted at the frame, TAS inputs after.' % event)
        for at in ats:
            pts = staircase(h, at, ks, event=event, limit=6000)
            base = pts[0][1]
            d = [(k, None if f is None else f - base) for k, f in pts]
            print(' insert at %5d  base=%s' % (at, base))
            print('     ' + ' '.join('%d:%s' % (k, '-' if dd is None else '%+d' % dd) for k, dd in d))
    return trs


if __name__ == '__main__':
    main(sys.argv)
