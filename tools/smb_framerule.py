"""Frame-rule experiments for SMB: level transitions are quantized to 21-frame steps.

Mechanism (from `decompiled.html`; citations in notes/35-smb-state-and-objective.md):
  * `IntervalTimerControl` ($077f) is decremented every non-paused frame and reloaded with `#$14`
    (= 20) whenever it reaches 0, so the interval timer has period 21 frames.
  * `Timers` $0780..$0794 are decremented every frame, $0795..$07a3 ("interval timers") only on
    the reload frame, hence once every 21 frames.
  * Both the level-end wait (`DelayToAreaEnd`, waits for `EnemyIntervalTimer,x` = 6 interval
    ticks, set at $d399) and the level-load screen (`ScreenTimer` = 7 at $88a5) are interval
    timers, so the frame at which gameplay resumes after a level end is quantized to the 21-frame
    grid.

Experiment (`g4`): insert k idle frames at a frame where Mario is at rest and the movie starts
pressing buttons, so the whole level is replayed k frames late without changing any relative
timing (the level scrolls with Mario, so enemies shift with him).  Observe:
    pole(k) = frame of the flagpole grab     -> moves 1:1 with k
    ctl(k)  = frame of the next control frame -> moves in 21-frame steps
`d_ctl` is therefore 0 for all k up to the slack, then 21, 42, ...

Usage:
  python tools/smb_framerule.py trace [--out FILE]     # per-frame trace of the unmodified TAS
  python tools/smb_framerule.py g4 [--csv FILE]        # the level-start sweeps (delay)
  python tools/smb_framerule.py advance [--k 1]        # remove idle frames (advance)
  python tools/smb_framerule.py probe --insert M --k 0,4,8,20 --span S
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fm2 import parse_fm2
from replay import boot

NL = chr(10)
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
FM2 = os.path.join(ROOT, 'happylee_4m54_032_official.fm2')

# (name, address) read out of cynes every frame; same addresses as tools/smb_ram.py.
WATCH = [
    ('world', 0x075f), ('level', 0x075c), ('area', 0x0760), ('oper', 0x0770),
    ('task', 0x0772), ('ges', 0x000e), ('itc', 0x077f), ('ppage', 0x006d), ('px', 0x0086),
    ('pyhi', 0x00b5), ('py', 0x00ce), ('state', 0x001d), ('xspd', 0x0057), ('lives', 0x075a),
    ('sftask', 0x0746), ('screen', 0x07a0), ('worldend', 0x07a1), ('entimer', 0x0796),
]
ADDRS = [a for _, a in WATCH]
IDX = {n: i for i, (n, _) in enumerate(WATCH)}


def snapshot(pads, frame):
    """Replay the unmodified movie up to (not including) `frame`; save the emulator state."""
    nes = boot()
    for i in range(frame):
        nes.controller = int(pads[i])
        nes.step()
    return nes.save()


def run_from(state, pads, start, k, span):
    """Load `state` (the emulator just before movie frame `start`), insert `k` idle frames, then
    play the movie from `start`. One row per emulated frame, oldest first."""
    nes = boot()
    nes.load(state)
    rows = []
    for i in range(k + span):
        if i < k:
            pad = 0
        else:
            j = start + i - k
            if j >= len(pads):
                break
            pad = pads[j]
        nes.controller = int(pad)
        nes.step()
        rows.append(tuple(nes[a] for a in ADDRS))
    return rows


def trace(pads, n=None):
    """Reference implementation (no savestates): plain replay of the movie."""
    nes = boot()
    rows = []
    n = len(pads) if n is None else n
    for i in range(n):
        nes.controller = int(pads[i])
        nes.step()
        rows.append(tuple(nes[a] for a in ADDRS))
    return rows


def trace_rows(pads, n):
    """Same as `trace` but with an explicit frame budget, for modified pad streams."""
    nes = boot()
    rows = []
    for i in range(n):
        nes.controller = int(pads[i])
        nes.step()
        rows.append(tuple(nes[a] for a in ADDRS))
    return rows


def advance(pads, targets=None, drops=(1,), csv_rows=None):
    """The other direction: *remove* idle frames so Mario plays the level earlier.

    The movie is idle for one full frame of player control at the first control frame
    (`pad = 0`, before the first press), so that frame can be deleted without changing any
    other relative timing. Prediction of the same staircase: the pole grab moves -1, the next
    control frame moves by 0 or -21.
    """
    targets = LEVEL_TARGETS if targets is None else targets
    print('== remove idle frames from the first frame of control (advance by d frames)')
    print(f'{"level":>6} {"d":>2} {"pole":>6} {"d_pole":>6} {"control":>7} {"d_ctl":>5} {"lives":>5}')
    for label, insert, span, exp_pole, exp_ctl in targets:
        for d in drops:
            p2 = pads[:insert - 1] + pads[insert - 1 + d:]
            rows = trace_rows(p2, insert + span)
            e = find(rows, is_endlevel, start=insert - 1)
            c = None if e is None else find(rows, is_control, start=e)
            pole = None if e is None else e
            ctl = None if c is None else c
            lives = rows[-1][IDX['lives']]
            print(f'{label.split()[0]:>6} {d:>2} {str(pole):>6} '
                  f'{str(None if pole is None else pole - exp_pole):>6} {str(ctl):>7} '
                  f'{str(None if ctl is None else ctl - exp_ctl):>5} {lives:>5}')
            if csv_rows is not None:
                csv_rows.append(dict(target=label.split()[0], insert=insert, k=-d,
                                     pole=pole,
                                     d_pole=None if pole is None else pole - exp_pole,
                                     ctl=ctl, d_ctl=None if ctl is None else ctl - exp_ctl,
                                     itc_pole=None if e is None else rows[e][IDX['itc']],
                                     itc_ctl=None if c is None else rows[c][IDX['itc']]))
    print()


def is_control(r):
    return r[IDX['oper']] == 1 and r[IDX['task']] == 3 and r[IDX['ges']] == 8


GES_NAMES = {0: 'Entrance_GameTimerSetup', 1: 'Vine_AutoClimb', 2: 'SideExitPipeEntry',
             3: 'VerticalPipeEntry', 4: 'FlagpoleSlide', 5: 'PlayerEndLevel',
             6: 'PlayerLoseLife', 7: 'PlayerEntrance', 8: 'PlayerCtrlRoutine',
             9: 'PlayerChangeSize', 10: 'PlayerInjuryBlink', 11: 'PlayerDeath',
             12: 'PlayerFireFlower'}


def stats(pads):
    """Where do the objective's frames go? (window = [first control, first axe))"""
    rows = trace(pads)
    c = find(rows, is_control)
    a = None if c is None else find(rows, lambda r: r[IDX['oper']] == 2, start=c)
    win = rows[c:a]
    print(f'control(frame {c}) -> axe(frame {a}): {len(win)} frames')
    print()
    hist = {}
    for r in win:
        hist[r[IDX['ges']]] = hist.get(r[IDX['ges']], 0) + 1
    print('== GameEngineSubroutine histogram over the window')
    for g in sorted(hist, key=lambda g: -hist[g]):
        print(f'  ges {g:>2} {GES_NAMES.get(g, "?"):<24} {hist[g]:>6}  {100.0 * hist[g] / len(win):5.1f}%')
    print(f'  {"total":<4}{"":<24} {sum(hist.values()):>6}')
    print()
    print('== frames per level instance (consecutive (world, level) runs)')
    segs = []
    for r in win:
        key = (r[IDX['world']], r[IDX['level']])
        if segs and segs[-1][0] == key:
            segs[-1][1] += 1
        else:
            segs.append([key, 1])
    tot = {}
    for key, n in segs:
        tot[key] = tot.get(key, 0) + n
        print(f'  {key[0] + 1}-{key[1] + 1}  {n:>5}')
    print(f'  {"total":<5}{sum(tot.values()):>5}')
    agg = {}
    for key, n in segs:
        k = f'{key[0] + 1}-{key[1] + 1}'
        agg[k] = agg.get(k, 0) + n
    print()
    print('== per level (all runs merged): "{level}:{frames}:{pct}"')
    for k in sorted(agg, key=lambda k: -agg[k]):
        print(f'  {k}:{agg[k]}:{100.0 * agg[k] / len(win):.1f}%')
    print()
    reloads = sum(1 for r in win if r[IDX['itc']] == 20)
    print(f'IntervalTimerControl reloads inside the window: {reloads}'
          f'  (window/21 = {len(win) / 21:.2f})')
    return rows, c, a


def is_endlevel(r):
    return r[IDX['oper']] == 1 and r[IDX['ges']] == 5


def is_axe(r):
    return r[IDX['oper']] == 2


def find(rows, pred, start=0):
    for i in range(start, len(rows)):
        if pred(rows[i]):
            return i
    return None


# The transitions measured by `g4`.  `insert` is the first frame of the level at which the movie
# presses a button while Mario is still at rest (verified with `trace`), so inserting idle frames
# there delays the whole level by exactly k frames.  `span` covers insert -> next control frame.
# The route of this TAS is 1-1 -> 1-2 -> 4-1 -> 4-2 -> 8-1 -> 8-2 -> 8-3 -> 8-4 -> axe, so the
# four available flagpole transitions are the ones below (`WorldNumber`/`LevelNumber` are 0-based).
# (label, insert, span, expected pole frame, expected control frame)
LEVEL_TARGETS = [
    ('1-1 -> 1-2 flagpole', 196, 2400, 1287, 2485),
    ('4-1 -> 4-2 flagpole', 3981, 2700, 5423, 6583),
    ('8-1 -> 8-2 flagpole', 7933, 3150, 10343, 10978),
    ('8-3 -> 8-4 flagpole', 13122, 2200, 14549, 15222),
]
KS = [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30,
      32, 36, 40, 44, 48]


def sweep_target(pads, label, insert, ks, span, exp_pole, exp_ctl, csv_rows=None):
    print(f'== {label}: insert k idle frames at frame {insert} '
          f'(TAS pole = {exp_pole}, TAS control = {exp_ctl})')
    print(f'{"k":>3} {"pole":>6} {"d_pole":>6} {"control":>7} {"d_ctl":>5} {"lives":>5} '
          f'{"itc@pole":>8} {"note":>18}')
    state = snapshot(pads, insert)
    ref = None
    for k in ks:
        rows = run_from(state, pads, insert, k, span)
        if k == 0:
            ref = trace(pads, n=insert + span)[insert:]
            if ref != rows[:len(ref)]:
                bad = next(i for i in range(len(ref)) if ref[i] != rows[i])
                raise SystemExit(f'savestate replay diverged from full replay at rel frame {bad}')
            print(f'   [savestate replay verified against full replay: {len(ref)} frames]',
                  file=sys.stderr)
        e = find(rows, is_endlevel, start=k)
        c = None if e is None else find(rows, is_control, start=e)
        pole = None if e is None else insert + e
        ctl = None if c is None else insert + c
        lives = rows[-1][IDX['lives']]
        note = ''
        if e is None:
            note = 'no flagpole (run broke)'
        elif ctl is None:
            note = 'no control frame'
        print(f'{k:>3} {str(pole):>6} {str(None if pole is None else pole - exp_pole):>6} '
              f'{str(ctl):>7} {str(None if ctl is None else ctl - exp_ctl):>5} {lives:>5} '
              f'{str(None if e is None else rows[e][IDX["itc"]]):>8} {note:>18}')
        if csv_rows is not None:
            csv_rows.append(dict(target=label.split()[0], insert=insert, k=k, pole=pole,
                                 d_pole=None if pole is None else pole - exp_pole,
                                 ctl=ctl, d_ctl=None if ctl is None else ctl - exp_ctl,
                                 itc_pole=None if e is None else rows[e][IDX['itc']],
                                 itc_ctl=None if c is None else rows[c][IDX['itc']]))
    print()


def g4(pads, csv_out=None):
    rows = []
    for label, insert, span, exp_pole, exp_ctl in LEVEL_TARGETS:
        sweep_target(pads, label, insert, KS, span, exp_pole, exp_ctl, rows)
    if csv_out:
        os.makedirs(os.path.dirname(csv_out), exist_ok=True)
        keys = ['target', 'insert', 'k', 'pole', 'd_pole', 'ctl', 'd_ctl', 'itc_pole', 'itc_ctl']
        with open(csv_out, 'w', encoding='utf-8', newline=NL) as f:
            f.write(','.join(keys) + NL)
            for r in rows:
                f.write(','.join('' if r[k] is None else str(r[k]) for k in keys) + NL)
        print(f'wrote {csv_out}', file=sys.stderr)

    # ---- verdicts -------------------------------------------------------------------------
    ok = [r for r in rows if r['d_ctl'] is not None]
    bad_pole = [r for r in ok if r['d_pole'] != r['k']]
    bad_step = [r for r in ok if r['d_ctl'] % 21 != 0]
    print('C1 pole grab moves 1:1 with the inserted delay:',
          'PASS' if not bad_pole else f'FAIL {bad_pole}')
    print('C2 next control frame only ever moves in multiples of 21:',
          'PASS' if not bad_step else f'FAIL {bad_step}')
    per = {}
    for r in ok:
        per.setdefault(r['target'], []).append((r['d_pole'], r['d_ctl']))
    for t, v in per.items():
        shifts = sorted({d for _, d in v})
        slack = max((d for d, s in v if s == 0), default=None)
        print(f'   {t}: d_ctl values {shifts}; largest absorbed delay = {slack} frames '
              f'(insert offsets 0..{slack})')
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['trace', 'g4', 'advance', 'probe', 'stats'])
    ap.add_argument('--movie', default=FM2)
    ap.add_argument('--out')
    ap.add_argument('--csv')
    ap.add_argument('--insert', type=int, default=None)
    ap.add_argument('--k', default='0,4,8,12,20,24,30,44')
    ap.add_argument('--span', type=int, default=800)
    a = ap.parse_args()
    pads = bytes(m for _, m in parse_fm2(a.movie))

    if a.cmd == 'trace':
        rows = trace(pads)
        out = a.out or os.path.join(ROOT, '.cache', 'trace.csv')
        os.makedirs(os.path.dirname(out), exist_ok=True)
        with open(out, 'w', encoding='utf-8', newline=NL) as f:
            f.write('frame,' + ','.join(n for n, _ in WATCH) + NL)
            for i, r in enumerate(rows):
                f.write(str(i) + ',' + ','.join(str(v) for v in r) + NL)
        print(f'wrote {out} ({len(rows)} frames)')
    elif a.cmd == 'advance':
        advance(pads, drops=tuple(int(x) for x in a.k.split(',')))
    elif a.cmd == 'stats':
        stats(pads)
    elif a.cmd == 'probe':
        ks = [int(x) for x in a.k.split(',')]
        sweep_target(pads, f'probe insert={a.insert}', a.insert, ks, a.span, 0, 0)
    else:
        g4(pads, a.csv or os.path.join(ROOT, '.cache', 'g4.csv'))


if __name__ == '__main__':
    main()
