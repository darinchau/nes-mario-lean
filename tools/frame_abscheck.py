"""G3/G4: abstraction soundness (`concretize (abs s)` vs the true state) and minimality.

G3: for a list of frame boundaries spread over the HappyLee TAS (all lag frames, level/area
change points, pipe/flagpole neighbourhoods), fork the true Lean state and `concretize (abs s)`
and step both forward H frames under (seq 0) the TAS inputs and (seq 1..N) independent pseudo-random
inputs, comparing RAM after every frame.

G4 (negative control): the same runs with one chosen field of `GameState` overwritten by a
canonical value -- i.e. exactly what "not carrying that field" would do (see `ablate` in
`Tools/Frame.lean`).  A field is needed iff some run fails once it is dropped.

Usage:
  python tools/frame_abscheck.py select [--spread 150]      # writes .cache/samples.txt
  python tools/frame_abscheck.py run [--horizon 30] [--seqs 6] [--ablate all] [--shards 12]
  python tools/frame_abscheck.py report <out.csv>
"""
import os
import subprocess
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import frame_util as F

SAMPLES = os.path.join(F.CACHE, 'samples.txt')


def select(spread=150):
    _, pads = F.write_pads()
    n = len(pads)
    ram = F.cynes_ram(n)
    csv = F.read_csv(os.path.join(F.CACHE, 'frames.csv'))
    lean_lag = np.concatenate([[False], csv['ram09'][1:] == csv['ram09'][:-1]])
    lag_idx = [int(k) for k in np.nonzero(lean_lag)[0]]
    st = [F.game_state_cols(ram, k) for k in range(n)]
    changes = [k for k in range(1, n) if st[k][:5] != st[k - 1][:5]]

    rng = np.random.default_rng(20241124)
    picks = set()
    for i in range(1, spread + 1):
        picks.add(i * (n - 40) // (spread + 1))
    for k in lag_idx:                        # every lag frame, and its neighbours
        picks.update([k, k + 1, k + 2, k - 1])
    for k in changes:                        # every level / area / oper-mode change
        picks.update([k - 1, k, k + 1])
    picks.update(int(x) for x in rng.choice(n - 40, size=20, replace=False))
    samples = sorted(k for k in picks if 1 <= k <= n - 31)
    tags = {}
    for k in lag_idx:
        tags[k] = 'lag'
    for k in changes:
        tags.setdefault(k, 'change')
    with open(SAMPLES, 'w') as f:
        for k in samples:
            f.write(f'{k} {"lag" if k in lag_idx else tags.get(k, "")}\n')
    print(f'{len(samples)} sample boundaries -> {SAMPLES}')
    print(f'  lag frames in sample: {sum(1 for k in samples if k in lag_idx)}'
          f' (of {len(lag_idx)} lag frames in the movie)')
    print(f'  game-state change points in sample: {sum(1 for k in samples if k in set(changes))}'
          f' (of {len(changes)} in the movie)')
    return samples, lag_idx, changes


def select_g4(tag='g4'):
    """A small sample set for the (expensive) ablation sweep: every lag frame and its neighbours,
    level/area-change points, in-level spread and random boundaries."""
    _, pads = F.write_pads()
    n = len(pads)
    ram = F.cynes_ram(n)
    csv = F.read_csv(os.path.join(F.CACHE, 'frames.csv'))
    lean_lag = np.concatenate([[False], csv['ram09'][1:] == csv['ram09'][:-1]])
    lag_idx = [int(k) for k in np.nonzero(lean_lag)[0]]
    st = [F.game_state_cols(ram, k) for k in range(n)]
    changes = [k for k in range(1, n) if st[k][:5] != st[k - 1][:5]]
    rng = np.random.default_rng(7)
    picks = set()
    for k in lag_idx:
        picks.update([k, k + 1, k + 2])
    picks.update(int(x) for x in rng.choice(changes, size=min(10, len(changes)), replace=False))
    picks.update(int(x) for x in np.linspace(200, n - 40, 18))
    picks.update(int(x) for x in rng.choice(n - 40, size=12, replace=False))
    samples = sorted(k for k in picks if 1 <= k <= n - 31)
    p = os.path.join(F.CACHE, f'samples_{tag}.txt')
    with open(p, 'w') as f:
        for k in samples:
            f.write(f'{k} ' + ('lag' if k in lag_idx else '') + chr(10))
    print(f'{len(samples)} G4 sample boundaries -> {p}')
    return p, samples


def run(horizon=30, seqs=6, ablate='all', shards=12, out=None, smp=None):
    _, pads = F.write_pads()
    n = len(pads)
    out = out or os.path.join(F.CACHE, 'abscheck.csv')
    smp = smp or SAMPLES
    edges = np.linspace(0, n, shards + 1).astype(int)
    procs = []
    logs = []
    for i in range(shards):
        lo, hi = int(edges[i]), int(edges[i + 1])
        o = f'{out}.shard{i}'
        log = open(f'{o}.log', 'w')
        cmd = [F.FRAMETOOL, 'abscheck', F.ROM, os.path.join(F.CACHE, 'pads.bin'), smp, o,
               f'--horizon={horizon}', f'--lo={lo}', f'--hi={hi}', f'--seqs={seqs}']
        if ablate not in ('', 'none'):
            cmd.append(f'--ablate={ablate}')
        print(' '.join(cmd), flush=True)
        procs.append((subprocess.Popen(cmd, stdout=log, stderr=log), o, log))
    fails = 0
    for p, o, log in procs:
        if p.wait() != 0:
            fails += 1
            print(f'FAILED shard {o}')
        log.close()
    with open(out, 'w') as f:
        f.write('sample,variant,seq,status,badFrame,badAddr,refVal,candVal,info\n')
        for _, o, _ in procs:
            with open(o) as g:
                next(g)
                for line in g:
                    f.write(line)
    print(f'merged -> {out} ({fails} failing shards)')
    return out


def report(out=None):
    out = out or os.path.join(F.CACHE, 'abscheck.csv')
    rows = {}
    with open(out) as f:
        header = f.readline()
        for line in f:
            p = line.rstrip('\n').split(',')
            if len(p) < 8:
                continue
            k, v, q, st = int(p[0]), p[1], int(p[2]), p[3]
            rows.setdefault((k, v, q), []).append(p)
    samples = sorted({k for k, _, _ in rows})
    variants = sorted({v for _, v, _ in rows})
    seqs = sorted({q for _, _, q in rows})
    ok = {}
    for (k, v, q), lst in rows.items():
        ok[(k, v, q)] = all(x[3] in ('OK',) for x in lst)

    print(f'samples: {len(samples)}   variants: {len(variants)}   sequences: {len(seqs)}')
    print(f'hypothesis frames per run: see --horizon in the run command')
    base_bad = [(k, q) for k in samples for q in seqs if not ok.get((k, 'none', q), False)]
    total = len(samples) * len(seqs)
    missing = [(k, q) for k in samples for q in seqs if (k, 'none', q) not in ok]
    if missing:
        print(f'  (NOTE: {len(missing)} baseline runs missing from the CSV, e.g. {missing[:6]}; '
              f'treated as absent, not as failures)')
        base_bad = [x for x in base_bad if x not in set(missing)]
    print(f'\n## G3 (no ablation): {total - len(base_bad) - len(missing)}/{total - len(missing)} runs identical')
    if base_bad:
        print('  FAILURES:')
        for k, q in base_bad[:40]:
            d = rows[(k, 'none', q)][0]
            print(f'    sample {k} seq {q}: {d[3]} at frame +{d[4]} addr ${int(d[5]):03x} '
                  f'ref={d[6]} cand={d[7]} {d[8]}')
    print(f'  -> G3 {"PASS" if not base_bad else "FAIL"}')

    print('\n## G4 (one field dropped per variant: does it break?)')
    print('| field | dropped-field failures | first counterexample |')
    print('|---|---|---|')
    needed, unneeded = [], []
    for v in variants:
        if v == 'none':
            continue
        present = [(k, q) for k in samples for q in seqs if (k, v, q) in ok]
        bad = [(k, q) for k, q in present if not ok[(k, v, q)]]
        if bad:
            k, q = bad[0]
            d = [x for x in rows[(k, v, q)] if x[3] != 'OK'][0]
            print(f'| `{v}` | {len(bad)}/{len(present)} | sample {k} seq {q}: '
                  f'{d[3]} at +{d[4]} addr ${int(d[5]):03x} ref={d[6]} cand={d[7]} |')
            needed.append(v)
        else:
            print(f'| `{v}` | 0/{len(present)} | (no failure: field not needed in this test) |')
            unneeded.append(v)
    print(f'\nneeded fields   : {needed}')
    print(f'unneeded fields : {unneeded}')
    return ok, needed, unneeded


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'report'
    if cmd == 'select':
        select(int(sys.argv[2]) if len(sys.argv) > 2 else 150)
    elif cmd == 'select_g4':
        select_g4(sys.argv[2] if len(sys.argv) > 2 else 'g4')
    elif cmd == 'run':
        kw = {}
        for a in sys.argv[2:]:
            k, _, v = a.partition('=')
            kw[k.lstrip('-')] = v
        run(horizon=int(kw.get('horizon', 30)), seqs=int(kw.get('seqs', 6)),
            ablate=kw.get('ablate', 'none'), shards=int(kw.get('shards', 12)),
            out=kw.get('out'), smp=kw.get('samples'))
    else:
        report(sys.argv[2] if len(sys.argv) > 2 else None)
