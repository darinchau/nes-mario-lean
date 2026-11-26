"""Differential validation of a BFS merge key, with a negative control (notes/56).

Why
---
A backward BFS over `A-M` only proves anything if the dedupe key is *sound*:
two merged states must have identical futures for every pad sequence of the
horizon.  `bfs.py`/`bfs2.py` used to merge states differing in
``SavedJoypad1Bits $06FC``, ``SavedJoypad2Bits $06FD`` and ``JoypadBitMask $074A``.
The last one is wrong: ``ReadJoypads`` reads ``$074A,x`` at ``$8E81``
(``and #%00110000``) *before* it conditionally rewrites it at ``$8E8E``, i.e. it
implements Start/Select edge detection.  Two states can therefore differ in
``$074A`` bits 4-5 and still be merged by the old key, yet pause differently one
frame later.

What this tool does
-------------------
``--mode control``  Deterministic negative control: take one real state, force
    ``$074A`` *with* / *without* the Start/Select bits set, play Start, and
    compare ``GamePauseStatus``.  The legacy key reports the pair as merged
    (same key) while the observable state diverges -> the old key is unsound,
    and the fixed key (`common.masked_key`, which keeps bits 4-5) never merges
    them.

``--mode fuzz``  Randomised merge-differential test of a candidate mask: sample
    states along the TAS near the end, perturb only the bits the candidate key
    drops, play ``k`` random pads on both copies, and compare the key and the
    observables ``(OperMode, WorldNumber, x24, GamePauseStatus)``.  The key is
    sound for the horizon tested iff no pair diverges.

``--mode full``  The same differential test, but sampled over the *whole run* (not just the
    last 32 frames): the movie is replayed once into a grid of checkpoints, each
    sampled frame is materialised from its grid point, and the perturbed pair is
    played ``k`` frames forward.  This is what makes the `hist` key (which drops
    `$000A-$000C`) testable outside the final room: those bytes are live *during*
    every frame, so the question is whether anything reads them on any path.

``--mode frontier --states NPZ``  Samples the states of an actual `bfs2` level
    checkpoint (e.g. `bfs2/dir_v1/m5_d3.npz`, 20 032 states) instead of the movie.
    This is the relevant distribution for a merge key: the BFS merges *frontier*
    states, not random gameplay states, and the frontier is reachable by
    construction.  Results name the row index, so a divergence is reproducible
    with `bfs2 --dump`.

Usage
    python tools/endgame/keycheck.py --mode both --k 3 --samples 200 --jobs 4
    python tools/endgame/keycheck.py --mode full --k 6 --samples 2000 --seed 3 \
        --lo 200 --hi 17800 --jobs 20

Nothing is written outside `.cache/endgame/keycheck/`.
"""
import argparse
import hashlib
import json
import multiprocessing as mp
import os
import random
import re
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from endgame import common as C          # noqa: E402
from search.nes import Emu, RAM_OFF      # noqa: E402

A = 17867
LO, HI = A - 32, A
OUT = os.path.join(C.CACHE, 'endgame', 'keycheck')

OPER = RAM_OFF + 0x0770
WORLD = RAM_OFF + 0x075F
PAUSE = RAM_OFF + 0x0776
PAGE = RAM_OFF + 0x006D
XPOS = RAM_OFF + 0x0086
XMOVE = RAM_OFF + 0x0400

SAVED1 = RAM_OFF + 0x06FC
SAVED2 = RAM_OFF + 0x06FD
BITMASK1 = RAM_OFF + 0x074A
BITMASK2 = RAM_OFF + 0x074B
EDGE_KEEP = 0x30
# button-history bytes: A/B, up/down, left/right are pure functions of the fresh
# `$06FC` (`$B107-$B117`); `$000D` is the *previous* frame's A/B (`SaveAB $AF69`).
AB = RAM_OFF + 0x000A
UD = RAM_OFF + 0x000B
LR = RAM_OFF + 0x000C
PREV = RAM_OFF + 0x000D


def _mk_key(plan):
    """Key that zeroes every byte of the plan and keeps only its `keep` bits."""
    def k(st):
        ba = bytearray(C._tb(st))
        for o, keep in plan:
            ba[o] = ba[o] & keep if keep else 0
        return hashlib.blake2b(bytes(ba), digest_size=16).digest()
    return k


# name -> plan: (savestate offset, bits of that byte the KEY keeps).
# The fuzz perturbs exactly the complement, so a plan is by construction what the
# corresponding key ignores -- there is no way to write the two out of sync.
PLANS = {
    # legacy (pre-notes/56): every pad-echo byte zeroed -- unsound
    'legacy': [(SAVED1, 0), (SAVED2, 0), (BITMASK1, 0), (BITMASK2, 0)],
    # the fixed mask: echoes dead, $074A/$074B only via bits 4-5
    'keep32': [(SAVED1, 0), (SAVED2, 0), (BITMASK1, 0x30), (BITMASK2, 0x30)],
    # $06FC/$06FD untouched, bitmask dropped entirely (isolates the 074A effect)
    'drop_bitmask': [(BITMASK1, 0), (BITMASK2, 0)],
    # keep32 + the derived button bytes $000A/$000B/$000C (pure functions of $06FC)
    'hist': [(SAVED1, 0), (SAVED2, 0), (BITMASK1, 0x30), (BITMASK2, 0x30),
             (AB, 0), (UD, 0), (LR, 0)],
    # per-byte attribution: keep32 + exactly one of the three (isolates which is live)
    'drop_ab': [(SAVED1, 0), (SAVED2, 0), (BITMASK1, 0x30), (BITMASK2, 0x30), (AB, 0)],
    'drop_ud': [(SAVED1, 0), (SAVED2, 0), (BITMASK1, 0x30), (BITMASK2, 0x30), (UD, 0)],
    'drop_lr': [(SAVED1, 0), (SAVED2, 0), (BITMASK1, 0x30), (BITMASK2, 0x30), (LR, 0)],
    # keep32 + both directional copies, keeping $000A/$000D (the sound-looking variant)
    'dir': [(SAVED1, 0), (SAVED2, 0), (BITMASK1, 0x30), (BITMASK2, 0x30), (UD, 0), (LR, 0)],
    # ... and $000D too (the *previous* frame's A/B -- expected to be live)
    'hist_prev': [(SAVED1, 0), (SAVED2, 0), (BITMASK1, 0x30), (BITMASK2, 0x30),
                  (AB, 0), (UD, 0), (LR, 0), (PREV, 0)],
}
KEYS = {
    'legacy': (C.masked_key_legacy, PLANS['legacy']),
    'keep32': (C.masked_key, PLANS['keep32']),
    'drop_bitmask': (_mk_key(PLANS['drop_bitmask']), PLANS['drop_bitmask']),
    'hist': (C.masked_key_hist, PLANS['hist']),
    'hist_prev': (_mk_key(PLANS['hist_prev']), PLANS['hist_prev']),
    'drop_ab': (_mk_key(PLANS['drop_ab']), PLANS['drop_ab']),
    'drop_ud': (_mk_key(PLANS['drop_ud']), PLANS['drop_ud']),
    'drop_lr': (_mk_key(PLANS['drop_lr']), PLANS['drop_lr']),
    'dir': (C.masked_key_dir, PLANS['dir']),
}
CHECK = ('legacy', 'keep32', 'hist', 'hist_prev')
ALL = CHECK + ('drop_ab', 'drop_ud', 'drop_lr', 'dir')

GRID_STEP = 1000          # checkpoint every N frames when materialising arbitrary frames

# ------------------------------- workers ------------------------------------
W = {}


def init(lo, hi):
    W['pads'] = C.pads()
    W['emu'] = Emu()
    W['win'] = C.window(lo, hi)
    return len(W['win'])


def init_full(path):
    """Workers get their own `{frame: state}` dict (savestates are only ~13 KB)."""
    W['pads'] = C.pads()
    W['emu'] = Emu()
    with np.load(path) as z:
        W['win'] = {int(k): z[k] for k in z.files}
    return len(W['win'])


def _obs(st):
    return (int(st[OPER]), int(st[WORLD]),
            (int(st[PAGE]) << 16) | (int(st[XPOS]) << 8) | int(st[XMOVE]),
            int(st[PAUSE]))


def _np(state):
    """Writable uint8 view of a savestate (cynes needs a writable buffer)."""
    a = np.frombuffer(bytes(state), dtype=np.uint8)
    return a.copy()


def _play(state, pads):
    emu = W['emu']
    emu.load(_np(state))
    for p in pads:
        emu.step(p)
    return emu.save()


def _perturb(st, plan, rng):
    ba = bytearray(C._tb(st))
    for o, keep in plan:
        ba[o] = rng.randrange(256) & ~keep & 0xFF
    return ba


def fuzz_task(job):
    """job = (key_name, seed, frame, k, npads) -> dict."""
    key_name, seed, frame, k, npads = job
    kf, plan = KEYS[key_name]
    rng = random.Random(seed)
    st = W['win'][frame]
    a = _perturb(st, plan, rng)
    b = _perturb(st, plan, rng)
    res = dict(key=key_name, frame=frame, k=k, merged=True, diverged=False,
               pads=[], obs=None)
    if kf(a) != kf(b):
        res['merged'] = False            # nothing to test: keys already separate
        return res
    pads = [rng.randrange(256) if rng.random() < npads else 0 for _ in range(k)]
    e0 = _play(a, pads)
    e1 = _play(b, pads)
    res['pads'] = pads
    res['obs'] = (_obs(e0), _obs(e1))
    if kf(e0) != kf(e1) or _obs(e0) != _obs(e1):
        res['diverged'] = True
    return res


# --------------------------------- control ------------------------------------


def control(frame=None):
    """Deterministic control for the $074A bits 4-5 (Start/Select edge state)."""
    win = C.window(LO, HI)
    frame = frame if frame is not None else A - 2
    emu = Emu()
    out = {}

    def run(state, p, n=1):
        emu.load(_np(state))
        for _ in range(n):
            emu.step(p)
        return emu.save()

    st = win[frame]
    a = bytearray(C._tb(st))
    b = bytearray(C._tb(st))
    a[BITMASK1] |= EDGE_KEEP             # edge state says "start/select held"
    b[BITMASK1] &= ~EDGE_KEEP & 0xFF     # edge state says "not held"
    for name, (kf, _) in KEYS.items():
        oa = run(a, 0x10)                # press Start, nothing else
        ob = run(b, 0x10)
        rec = dict(key=name,
                   same_key_at_root=bool(kf(a) == kf(b)),
                   same_key_after=bool(kf(oa) == kf(ob)),
                   pause_after=(int(oa[PAUSE]), int(ob[PAUSE])),
                   obs_after=(_obs(oa), _obs(ob)))
        out[name] = rec
        if name in ('legacy', 'keep32', 'hist'):
            # the plan must stay byte-for-byte in sync with the production mask
            assert _mk_key(KEYS[name][1])(st) == kf(st), name
        print('%-13s merge_root=%-5s merge_after=%-5s pause after Start: %02x vs %02x  %s'
              % (name, rec['same_key_at_root'], rec['same_key_after'],
                 rec['pause_after'][0], rec['pause_after'][1],
                 'UNSOUND (merged states diverge)'
                 if rec['same_key_at_root'] and not rec['same_key_after'] else 'ok'))
    return out


# ------------------------------- fuzz ---------------------------------------


def _summarize(res, names=None):
    names = names or CHECK
    summary = {}
    for name in names:
        rs = [r for r in res if r['key'] == name]
        merged = [r for r in rs if r['merged']]
        div = [r for r in merged if r['diverged']]
        summary[name] = dict(tested=len(rs), merged=len(merged), diverged=len(div),
                             examples=[dict(frame=r['frame'], pads=r['pads']) for r in div[:3]])
        print('%-8s tested=%d merged=%d diverged=%d %s'
              % (name, len(rs), len(merged), len(div),
                 '' if not div else '| first: frame %d pads %s'
                 % (div[0]['frame'], div[0]['pads'])))
    return summary


def fuzz(jobs, samples, k, npads, seed0=0, names=None):
    names = names or CHECK
    rng = random.Random(seed0)
    frames = list(range(LO + 1, HI - k + 1))
    todo = []
    for name in names:
        for _ in range(samples):
            todo.append((name, rng.randrange(1 << 30), rng.choice(frames), k, npads))
    with mp.Pool(jobs, initializer=init, initargs=(LO, HI)) as pool:
        res = pool.map(fuzz_task, todo, chunksize=4)
    return _summarize(res, names)


# ----------------------------- whole-movie fuzz -------------------------------


def grid(hi, step=GRID_STEP, path=None):
    """`{frame: state}` at multiples of `step`, `0 <= frame <= hi`, cached to npz."""
    path = path or os.path.join(OUT, 'grid_%d.npz' % step)
    if os.path.exists(path):
        with np.load(path) as z:
            return {int(k): z[k] for k in z.files}, path
    ps = C.pads()
    emu = Emu()
    out = {}
    for f in range(hi + 1):
        if f % step == 0:
            out[f] = emu.save()
        if f < hi:
            emu.step(ps[f])
    os.makedirs(OUT, exist_ok=True)
    np.savez(path, **{str(f): st for f, st in out.items()})
    return out, path


def state_at(grid_, frame, ps):
    """Replay from the nearest grid point; same convention as `common.window`."""
    g = frame - frame % GRID_STEP
    emu = Emu()
    emu.load(grid_[g])
    for i in range(g, frame):
        emu.step(ps[i])
    return emu.save()


def init_states(path):
    """Workers get `{index: state}` for the sampled frontier rows."""
    return init_full(path)


def frontier(jobs, samples, k, npads, seed0, states_path, frame0=None, names=None):
    """Sample rows of a `bfs2` level checkpoint (which stores pad prefixes only)."""
    names = names or CHECK
    m = re.search(r'm(\d+)_d', os.path.basename(states_path))
    M = int(m.group(1)) if m else 4
    frame0 = A - M if frame0 is None else frame0
    with np.load(states_path) as z:
        prefixes = z['prefixes']
    n = len(prefixes)
    ps = C.pads()
    base = C.window(frame0, frame0)[frame0]
    emu = Emu()

    def state_of(row):
        emu.load(_np(base))
        for p in prefixes[row]:
            emu.step(int(p))
        return emu.save()

    rng = random.Random(seed0)
    rows = sorted({rng.randrange(n) for _ in range(samples)})
    states = {r: state_of(r) for r in rows}
    os.makedirs(OUT, exist_ok=True)
    spath = os.path.join(OUT, 'frontier_%s_k%d_s%d.npz'
                         % (os.path.basename(states_path).replace('.npz', ''), k, seed0))
    np.savez_compressed(spath, **{str(r): st for r, st in states.items()})
    todo = []
    for name in names:
        for _ in range(samples):
            todo.append((name, rng.randrange(1 << 30), rng.choice(rows), k, npads))
    with mp.Pool(jobs, initializer=init_states, initargs=(spath,)) as pool:
        res = pool.map(fuzz_task, todo, chunksize=4)
    print('frontier %s: %d/%d states (frame0=%d), k=%d'
          % (os.path.basename(states_path), len(rows), n, frame0, k))
    return _summarize(res, names)


def full(jobs, samples, k, npads, seed0, lo, hi, names=None):
    names = names or CHECK
    ps = C.pads()
    hi = min(hi, len(ps) - k - 2)
    g, _ = grid(hi)
    rng = random.Random(seed0)
    frames = sorted({rng.randrange(lo, hi) for _ in range(samples)})
    states = {f: state_at(g, f, ps) for f in frames}     # serial, cheap from the grid
    os.makedirs(OUT, exist_ok=True)
    spath = os.path.join(OUT, 'full_%d_%d_k%d_s%d.npz' % (lo, hi, k, seed0))
    np.savez_compressed(spath, **{str(f): st for f, st in states.items()})
    todo = []
    for name in names:
        for _ in range(samples):
            todo.append((name, rng.randrange(1 << 30), rng.choice(frames), k, npads))
    with mp.Pool(jobs, initializer=init_full, initargs=(spath,)) as pool:
        res = pool.map(fuzz_task, todo, chunksize=4)
    print('sampled %d frames in [%d, %d), k=%d' % (len(frames), lo, hi, k))
    return _summarize(res, names)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mode', choices=['control', 'fuzz', 'full', 'frontier', 'both'], default='both')
    ap.add_argument('--jobs', type=int, default=max(1, (os.cpu_count() or 8) // 2))
    ap.add_argument('--samples', type=int, default=200)
    ap.add_argument('--k', type=int, default=3)
    ap.add_argument('--npads', type=float, default=0.5,
                    help='probability a continuation frame presses anything')
    ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--lo', type=int, default=200, help='full mode: first frame to sample')
    ap.add_argument('--hi', type=int, default=17800, help='full mode: last frame to sample')
    ap.add_argument('--keys', default='',
                    help='comma list of key names (default: %s); "all" adds the '
                         'per-byte attribution plans' % ','.join(CHECK))
    ap.add_argument('--states', default='',
                    help='frontier mode: bfs2 level checkpoint (.npz) to sample from')
    ap.add_argument('--frame0', type=int, default=None,
                    help='frontier mode: root frame (default: A - M from the file name)')
    a = ap.parse_args()
    names = [n for n in (a.keys or '').split(',') if n]
    if not names:
        names = list(CHECK)
    elif names == ['all']:
        names = list(ALL)
    for n in names:
        assert n in KEYS, n
    os.makedirs(OUT, exist_ok=True)
    report = {}
    if a.mode in ('control', 'both'):
        report['control'] = control()
    if a.mode in ('fuzz', 'both'):
        report['fuzz'] = fuzz(a.jobs, a.samples, a.k, a.npads, a.seed, names)
    if a.mode == 'full':
        report['full'] = full(a.jobs, a.samples, a.k, a.npads, a.seed, a.lo, a.hi, names)
    if a.mode == 'frontier':
        assert a.states, '--mode frontier needs --states PATH'
        report['frontier'] = frontier(a.jobs, a.samples, a.k, a.npads, a.seed, a.states,
                                      a.frame0, names)
    if a.mode == 'full':
        tag = '%d_%d_k%d_s%d' % (a.lo, a.hi, a.k, a.seed)
    elif a.mode == 'frontier':
        tag = '%s_k%d_s%d' % (os.path.basename(a.states).replace('.npz', ''), a.k, a.seed)
    else:
        tag = 'k%d_s%d' % (a.k, a.seed)
    path = os.path.join(OUT, 'keycheck_%s_%s.json' % (a.mode, tag))
    with open(path, 'w') as fh:
        json.dump(report, fh, indent=1)
    print('wrote', os.path.relpath(path, C.ROOT))


if __name__ == '__main__':
    main()
