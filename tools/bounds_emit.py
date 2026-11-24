'''Emit the plain-text data files that `boundstool` (tools/Bounds.lean) machine-checks.

Inputs (produced by the other scripts in this task):
  .cache/bounds_ladder.json   per-segment travel data  (`tools/bounds_ladder.py`)
  .cache/bounds_shift.json    shifted-arrival hand-off experiments (`tools/bounds_shift.py`)

Outputs:
  .cache/bounds_ladder.txt    one `LEVEL w l area ctrlFrames dist24 excess tasFrames` line per
                              (world, level, area) segment that the player actually plays
  .cache/bounds_timer.txt     `HANDOFF h d phi nObs` + `OBS arrival observed` lines.  `(d, phi)` is
                              the frame-rule hand-off model fitted to *every* shifted variant of
                              that hand-off jointly: `resume = fireAtPh phi (grab + d)`.  The
                              script prints the whole consistent set, so the note can report how
                              tightly the data pins `d`.

Usage: PYTHONUTF8=1 python tools/bounds_emit.py
'''
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CACHE = os.path.join(ROOT, '.cache')

PERIOD = 21


def fireAtPh(phase, a):
    return a + (PERIOD - (a - phase) % PERIOD) % PERIOD


def main():
    lad = json.load(open(os.path.join(CACHE, 'bounds_ladder.json')))
    rows = []
    for s in lad['segments']:
        if not s['ctrl']:
            continue
        num = max(0, s['dist24'] - s['excess'])
        bound = s['proven']  # sum over stretches of ceil((dx - excess) / vmax)
        assert bound <= s['ctrl'], (s['idx'], bound, s['ctrl'])
        rows.append((s['world'], s['level'], s['area'], s['ctrl'], s['dist24'],
                     s['excess'], s['tas_frames'], bound))
    with open(os.path.join(CACHE, 'bounds_ladder.txt'), 'w', newline=chr(10)) as f:
        f.write('# STRETCH world level area frames net bound  (Lean must recompute ceil(net/640) = bound)\n')
        f.write('# LEVEL world level area ctrlFrames dist24 excess tasFrames proven\n')
        for r in rows:
            f.write('LEVEL %d %d %d %d %d %d %d %d\n' % r)
        for s in lad['segments']:
            if not s['ctrl']:
                continue
            for st in s['stretches']:
                f.write('STRETCH %d %d %d %d %d %d\n' % (
                    s['world'], s['level'], s['area'], st['frames'],
                    st['x1'] - st['x0'], st['bound']))
    print('ladder rows', len(rows), 'proven travel frames', sum(r[7] for r in rows))

    sh = json.load(open(os.path.join(CACHE, 'bounds_shift.json')))
    by_h = {}
    for r in sh['results']:
        by_h.setdefault(r['handoff'], []).append((r['grab'], r['resume'], r['k'], r['itc']))
    out, bad = [], 0
    for h in sorted(by_h):
        obs = sorted(set((g, r_) for g, r_, _, _ in by_h[h]))
        fits = [(d, ph) for d in range(0, 65) for ph in range(PERIOD)
                if all(fireAtPh(ph, g + d) == r_ for g, r_ in obs)]
        phs = sorted(set(ph for _, ph in fits))
        ds = sorted(set(d for d, _ in fits))
        dmin_meas = min(r_ - g for g, r_ in obs)
        print(f'handoff {h:2d} obs {len(obs):2d} fits {len(fits):4d} '
              f'phi {phs} d {ds[0] if ds else None}..{ds[-1] if ds else None} '
              f'measured min duration {dmin_meas}')
        if not fits:
            bad += 1
            continue
        # pick the model with the largest certified duration (strongest hand-off lower bound)
        d, ph = max(fits, key=lambda t: t[0])
        out.append((h, d, ph, len(obs), obs))
    with open(os.path.join(CACHE, 'bounds_timer.txt'), 'w', newline=chr(10)) as f:
        f.write('# HANDOFF h d phi nObs\n')
        for h, d, ph, n, obs in out:
            f.write('HANDOFF %d %d %d %d\n' % (h, d, ph, n))
            for g, r_ in obs:
                f.write('OBS %d %d\n' % (g, r_))
    print('handoffs', len(by_h), 'fitted', len(out), 'unfitted', bad,
          '-> wrote bounds_timer.txt')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
