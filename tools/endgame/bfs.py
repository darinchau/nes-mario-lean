"""Backward exhaustive BFS on the last frames of the 8-4 axe finish (task B1).

Goal predicate
--------------
`OperMode` ($0770) is written with 2 only by `HandleAxeMetatile` at $DE15, which
runs when the player's foot collides with metatile $C5 (the axe) -- see
`axeReached` in `NesMario/Endgame/Axe.lean` and notes/47.

Convention
----------
`state_at(f)` = the emulator state in which movie frame `f` is played (i.e. after
frames 0..f-1).  `OperMode == 2` is first visible in `state_at(17867)`
(`common.is_axe`), so define

    A = 17867                     first goal state
    M = number of trailing frames claimed optimal

Claim(M): from `state_at(A - M)`, no input sequence of length <= M-1 reaches a
state with `OperMode == 2`.  The movie itself is a witness that length M
suffices, so Claim(M) says: *the last M frames of the movie cannot be shortened*.

The BFS therefore has to exhaust depths 1 .. M-1; depth M is the movie's own
witness.  `M = 2` needs 256 expansions, `M = 3` needs ~65k, `M = 4` up to 16.7M
(bounded by memory for the dedupe table).

Dedup
-----
`--key full` (default): blake2b over the complete 13574-byte cynes savestate.
Identical keys have identical futures by construction, so dedupe is sound with no
assumption at all (it only removes duplicates).

`--key masked`: the same, but with the pad-echo bytes {SavedJoypad1Bits $06FC,
SavedJoypad2Bits $06FD, JoypadBitMask $074A} zeroed.  These are rewritten by
`ReadJoypads` ($8E5C, called from the NMI at $80E7) before any gameplay code reads
them, and nothing else in the state depends on them, so two states differing only
there have identical futures.  `tools/endgame/mask_test.py` checks this
empirically; the assertion is documented in notes/47 and is the one extra trust
assumption of the masked run.

Usage
    python tools/endgame/bfs.py --m 3 --jobs 23
    python tools/endgame/bfs.py --m 4 --key masked --jobs 23
    python tools/endgame/bfs.py --probe --jobs 23
"""
import argparse
import json
import multiprocessing as mp
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from endgame import common as C      # noqa: E402
from endgame import ww               # noqa: E402

A = 17867                            # first state with OperMode == 2
ALPHABET = list(range(256))          # every pad byte; U+D and L+R are legal (notes/46)
LO, HI = A - 30, A
OUT = os.path.join(C.CACHE, 'endgame')


def shards(seq, n):
    seq = list(seq)
    k = max(1, (len(seq) + n - 1) // n)
    return [seq[i:i + k] for i in range(0, len(seq), k)]


def probe(jobs):
    root = A - 2
    w = C.window(LO, HI)
    d = C.trace(w[root])
    print('state_at(%d): x24=%d oper=%d y=%d yspd=%d' % (root, d['x24'], d['oper'],
                                                        d['y'], d['yspeed']))
    with mp.Pool(jobs, initializer=ww.init, initargs=(LO, HI)) as pool:
        res = pool.map(ww.expand, [(root, b'', sl, 'full')
                                  for sl in shards(ALPHABET, jobs * 4)])
    succ = [s for r in res for s in r]
    print('one frame from state_at(%d): %d successors, %d distinct full states, '
          '%d with OperMode=2' % (root, len(succ), len(set(s[0] for s in succ)),
                                  sum(1 for s in succ if s[3] == 2)))
    print('  x24 values: %s' % sorted(set(s[2] for s in succ)))
    print('  dps values: %s' % sorted(set(s[2] - d['x24'] for s in succ)))


def run(m_max, jobs, key):
    os.makedirs(OUT, exist_ok=True)
    t0 = time.time()
    C.window(LO, HI)
    report = dict(key=key, A=A, alphabet=256, runs=[])
    with mp.Pool(jobs, initializer=ww.init, initargs=(LO, HI)) as pool:
        print('workers ready: 256 pads, key=%s, window %d..%d' % (key, LO, HI), flush=True)
        for M in range(2, m_max + 1):
            root = A - M
            t1 = time.time()
            level = [(None, b'')]                    # (key, prefix) reachable at this depth
            entry = dict(M=M, root=root, depths=[], verdict=None)
            if root < LO:
                print('M=%d needs state_at(%d) < window start %d' % (M, root, LO))
                break
            for depth in range(1, M):
                terminal = (depth == M - 1)
                if terminal:
                    tasks = [(root, sl, ALPHABET, key)
                             for sl in shards([p for _, p in level], jobs * 8)]
                    res = pool.map(ww.expand_leaf, tasks)
                    nst = sum(r[0] for r in res)
                    ngoal = sum(r[1] for r in res)
                    best = max(res, key=lambda r: r[2])
                    xmax = max(r[4] for r in res)
                    print('  M=%d depth=%d/%d (terminal): %d successors, %d goal, '
                          'x24max=%d (dps=%d)  [%.0fs]'
                          % (M, depth, M - 1, nst, ngoal, xmax, xmax - C.trace(
                              C.window(LO, HI)[root])['x24'], time.time() - t1),
                          flush=True)
                    entry['depths'].append(dict(depth=depth, successors=nst,
                                                goals=ngoal, x24max=xmax))
                    if ngoal:
                        entry['verdict'] = 'FAIL'
                        entry['witness'] = best[3].hex()
                else:
                    tasks = [(root, p, ALPHABET, key) for _, p in level]
                    res = pool.map(ww.expand, tasks, chunksize=1)
                    seen, goal = {}, None
                    for task, succ in zip(tasks, res):
                        pre = task[1]
                        for (k, a, u, oper, pstate) in succ:
                            if oper == 2 and goal is None:
                                goal = pre + bytes([a])
                            if k not in seen:
                                seen[k] = pre + bytes([a])
                    print('  M=%d depth=%d/%d: %d distinct states  [%.0fs]'
                          % (M, depth, M - 1, len(seen), time.time() - t1), flush=True)
                    entry['depths'].append(dict(depth=depth, states=len(seen)))
                    if goal is not None:
                        entry['verdict'] = 'FAIL'
                        entry['witness'] = goal.hex()
                        break
                    level = list(seen.items())
                if entry['verdict'] == 'FAIL':
                    break
            if entry['verdict'] is None:
                entry['verdict'] = 'PROVED'
            entry['seconds'] = round(time.time() - t1, 1)
            report['runs'].append(entry)
            print('M=%d: %s  (last %d frames optimal: %s)  [%.0fs]'
                  % (M, entry['verdict'], M,
                     'YES' if entry['verdict'] == 'PROVED' else 'NO -- ' +
                     str(entry.get('witness')), entry['seconds']), flush=True)
            with open(os.path.join(OUT, 'bfs_%s.json' % key), 'w') as fh:
                json.dump(report, fh, indent=1)
            if entry['verdict'] == 'FAIL':
                print('  -> the movie is NOT optimal in its last %d frames' % M)
                break
    print('total %.0fs' % (time.time() - t0))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--m', type=int, default=3, help='largest M (trailing frames) to try')
    ap.add_argument('--jobs', type=int, default=max(1, (os.cpu_count() or 8) - 1))
    ap.add_argument('--key', choices=['full', 'masked'], default='full')
    ap.add_argument('--probe', action='store_true')
    a = ap.parse_args()
    if a.probe:
        probe(a.jobs)
    else:
        run(a.m, a.jobs, a.key)


if __name__ == '__main__':
    main()
