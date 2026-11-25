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

Usage
    python tools/endgame/keycheck.py --mode both --k 3 --samples 200 --jobs 4

Nothing is written outside `.cache/endgame/keycheck/`.
"""
import argparse
import hashlib
import json
import multiprocessing as mp
import os
import random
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


def _mk_key(plan):
    """Key that zeroes every (offset, allowed) byte, honouring the allowed mask."""
    def k(st):
        ba = bytearray(C._tb(st))
        for o, allow in plan:
            if allow == 0xFF:
                ba[o] = 0
            else:
                ba[o] &= allow
        return hashlib.blake2b(bytes(ba), digest_size=16).digest()
    return k


# name -> plan: (savestate offset, bits the *test* is allowed to vary there).
# A plan is exactly what the corresponding key ignores.
PLANS = {
    # legacy (pre-notes/56): every pad-echo byte zeroed -- unsound
    'legacy': [(SAVED1, 0xFF), (SAVED2, 0xFF), (BITMASK1, 0xFF), (BITMASK2, 0xFF)],
    # the fixed mask: echoes dead, $074A/$074B only via bits 4-5
    'keep32': [(SAVED1, 0xFF), (SAVED2, 0xFF), (BITMASK1, 0xCF), (BITMASK2, 0xCF)],
    # $06FC/$06FD dead but the bitmask dropped entirely (isolates the 074A effect)
    'drop_bitmask': [(BITMASK1, 0xFF), (BITMASK2, 0xFF)],
}
KEYS = {
    'legacy': (C.masked_key_legacy, PLANS['legacy']),
    'keep32': (C.masked_key, PLANS['keep32']),
    'drop_bitmask': (_mk_key(PLANS['drop_bitmask']), PLANS['drop_bitmask']),
}

# ------------------------------- workers ------------------------------------
W = {}


def init(lo, hi):
    W['pads'] = C.pads()
    W['emu'] = Emu()
    W['win'] = C.window(lo, hi)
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
    for o, allow in plan:
        ba[o] = rng.randrange(256) & allow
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


# ------------------------------- control ------------------------------------


def control(frame=None):
    """Deterministic negative control for the $074A bits 4-5 (Start/Select edge)."""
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
        print('%-13s merge_root=%-5s merge_after=%-5s pause after Start: %02x vs %02x  %s'
              % (name, rec['same_key_at_root'], rec['same_key_after'],
                 rec['pause_after'][0], rec['pause_after'][1],
                 'UNSOUND (merged states diverge)'
                 if rec['same_key_at_root'] and not rec['same_key_after'] else 'ok'))
    return out


# ------------------------------- fuzz ---------------------------------------


def fuzz(jobs, samples, k, npads, seed0=0):
    rng = random.Random(seed0)
    frames = list(range(LO + 1, HI - k + 1))
    todo = []
    for name in ('legacy', 'keep32'):
        for _ in range(samples):
            todo.append((name, rng.randrange(1 << 30), rng.choice(frames), k, npads))
    with mp.Pool(jobs, initializer=init, initargs=(LO, HI)) as pool:
        res = pool.map(fuzz_task, todo, chunksize=4)
    summary = {}
    for name in ('legacy', 'keep32'):
        rs = [r for r in res if r['key'] == name]
        merged = [r for r in rs if r['merged']]
        div = [r for r in merged if r['diverged']]
        summary[name] = dict(tested=len(rs), merged=len(merged), diverged=len(div),
                             examples=div[:3])
        print('%-8s tested=%d merged=%d diverged=%d %s'
              % (name, len(rs), len(merged), len(div),
                 '' if not div else '| first: frame %d pads %s'
                 % (div[0]['frame'], div[0]['pads'])))
    return summary


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--mode', choices=['control', 'fuzz', 'both'], default='both')
    ap.add_argument('--jobs', type=int, default=max(1, (os.cpu_count() or 8) // 2))
    ap.add_argument('--samples', type=int, default=200)
    ap.add_argument('--k', type=int, default=3)
    ap.add_argument('--npads', type=float, default=0.5,
                    help='probability a continuation frame presses anything')
    ap.add_argument('--seed', type=int, default=0)
    a = ap.parse_args()
    os.makedirs(OUT, exist_ok=True)
    report = {}
    if a.mode in ('control', 'both'):
        report['control'] = control()
    if a.mode in ('fuzz', 'both'):
        report['fuzz'] = fuzz(a.jobs, a.samples, a.k, a.npads, a.seed)
    path = os.path.join(OUT, 'keycheck_k%d.json' % a.k)
    with open(path, 'w') as fh:
        json.dump(report, fh, indent=1)
    print('wrote', os.path.relpath(path, C.ROOT))


if __name__ == '__main__':
    main()
