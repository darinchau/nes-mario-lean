"""Search algorithms over per-frame controller input, with cynes as the evaluator.

Everything here is a *generator of candidate input segments*; any candidate that
looks better must be spliced into the full movie and verified end-to-end
(`harness.movie_objective`), because the game quantises time at level ends (see
`slack.py` / notes/36).

Algorithms
----------
beam(...)        breadth-first search over per-frame inputs with RAM-hash state
                 deduplication and a width-limited frontier (a.k.a. beam search).
                 Complete (no pruning) when width >= #distinct states.
hill_climb(...)  random-mutation hill climbing on a window of an input segment,
                 plateau moves accepted (essential: TAS optima sit on plateaus),
                 geometric/annealing acceptance is not used -- first-improvement
                 with random restarts instead.

Objective interface: a callable `score(emu) -> float` (higher is better), optional
`goal(emu) -> bool` for early exit, and optional `done(emu) -> bool` to stop a
segment evaluation.

Measured throughput on this box (see notes/36): one `step()` ~2.3 ms, so every
algorithm is bound by frames-evaluated/s: ~430 steps/s single core, ~2400/s with
all cores via `parallel_eval`.
"""
import hashlib
import os
import random
import sys
import time

import numpy as np

try:
    import multiprocessing as mp
except ImportError:                                    # pragma: no cover
    mp = None

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

from search import harness as H                       # noqa: E402
from search import nes as N                           # noqa: E402
from search.nes import Emu, RAM, RAM_OFF, RAM_LEN     # noqa: E402

R, L, D, U, START, SELECT, B, A = 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80

# Search alphabets: no Start/Select (pause) unless a caller wants it.
ALPHA_TINY = [0, R, A, R | A]
ALPHA_BASIC = [0, R, A, B, R | A, R | B, R | A | B]
ALPHA_FULL = [0, R, L, A, B, R | A, R | B, L | A, L | B, R | A | B,
              R | L, R | L | A, R | L | B, R | L | A | B, A | B, 0x08, 0x04,
              0x0C, 0x0A, 0x06, 0x09, 0x05, 0x0D, 0x0B]

ALPHA_ALL_64 = [r | l | d | u | b | a for r in (0, R) for l in (0, L) for d in (0, 0x04)
               for u in (0, 0x08) for b in (0, B) for a in (0, A)]   # every gameplay combo


# --- alphabets that make the 1-1 start reachable -------------------------------
# The HappyLee TAS presses exactly these six values during 1-1 (195..1940):
#   00 (nothing), 01 (R), 02 (L), 03 (R|L), 41 (R|B), 81 (R|A).
# `03` = R|L is *not* noise: holding L while pressing R is the 1-frame
# "crouch pivot" that rewrites Player_X_Speed (it is how the TAS both kills the
# 0x18->0x0A speed decay of the walk and gains the 1/256 drift).  A search
# alphabet without R|L cannot reproduce the TAS start at all.
ALPHA_TAS = [0, R, L, R | L, R | B, R | A, L | A, R | L | A, R | L | B]
ALPHA_DPAD_B = [0, R, L, 0x08, 0x04, R | B, L | B, (R | L) | B]
ALPHA_DIRS = [0, 0x08, 0x04, L, R, 0x08 | L, 0x08 | R, 0x04 | L, 0x04 | R]
ALPHA_HJKL = [0, R, L, R | A, R | B, L | A, L | B, R | L, R | L | A, R | L | B]


def ram_slice(st):
    """2 KiB RAM bytes of a savestate (`st` may also be an Emu)."""
    if isinstance(st, Emu):
        st = st.save()
    return st[RAM_OFF:RAM_OFF + RAM_LEN].tobytes()


def ram_key(st):
    return hash(ram_slice(st))


# ---------------------------------------------------------------------------
# beam search
# ---------------------------------------------------------------------------

class BeamResult:
    def __init__(self, path, score, depth, frames, seconds, expanded, kept):
        self.path = path                  # list of input bytes (length = depth)
        self.score = score
        self.depth = depth
        self.frames = frames              # frames evaluated (step() calls)
        self.seconds = seconds
        self.expanded = expanded          # candidate expansions attempted
        self.kept = kept                  # distinct states kept at the last depth

    @property
    def fps(self):
        return self.frames / self.seconds if self.seconds else float('nan')

    def __repr__(self):
        return ('BeamResult(depth=%d score=%s frames=%d fps=%.0f kept=%d)'
                % (self.depth, self.score, self.frames, self.fps, self.kept))


def heuristic_pos_speed(depth):
    """Beam score for "max position at `depth`": pos + remaining x-speed progress.

    `Player_X_Speed` is in 1/16 px per frame, so `*16` is 1/256 px per frame.  The
    plain `emu.pos()` ranking is a trap: the TAS crouch-pivot start is up to 208/256 px
    *behind* the greedy optimum at depth 7-8 yet ends 60 frames later ~2 px ahead, and a
    pos-ranked beam throws it away (measured: width 512 pos-beam gets 29144 vs the TAS's
    37308).  Ranking by pos + remaining*speed keeps fast states alive.
    """
    def f(emu, i):
        spd = emu.nes[RAM['Player_X_Speed']] * 16
        return emu.pos() + (depth - i) * spd
    return f


def beam(h, start, depth, score, alphabet=ALPHA_BASIC, goal=None, width=64,
         key=ram_key, dedupe=True, log=None, score_depth=False):
    """Beam/BFS search from movie frame `start`, `depth` frames deep.

    Returns BeamResult for the best node found (highest `score` at the deepest
    layer, or the first node satisfying `goal`).  With `score_depth=True` the score
    callable receives `(emu, frames_done)` (1-based) so it can weight the remaining
    horizon; at the last layer `frames_done == depth`, so the final score is the
    plain terminal score.
    """
    emu = Emu(h.rom)
    emu.load(h.state_at(start))
    s0 = score(emu, 0) if score_depth else score(emu)
    nodes = [(emu.save(), b'', s0)]                   # (state, path, score)
    frames = 0
    expanded = 0
    kept = 1
    t0 = time.time()
    for d in range(depth):
        cand = {}
        for st, path, s0 in nodes:
            for a in alphabet:
                emu.load(st)
                emu.nes.controller = a
                emu.nes.step()
                frames += 1
                expanded += 1
                if goal is not None and goal(emu):
                    emu.nes.controller = 0
                    return BeamResult(list(path) + [a], s, d + 1, frames,
                                      time.time() - t0, expanded, 1)
                s = score(emu, d + 1) if score_depth else score(emu)
                nst = emu.save()
                if dedupe:
                    k = key(nst)
                    old = cand.get(k)
                    if old is not None and old[2] >= s:
                        continue
                    cand[k] = (nst, path + bytes([a]), s)
                else:
                    cand[len(cand)] = (nst, path + bytes([a]), s)
        nodes = sorted(cand.values(), key=lambda t: t[2], reverse=True)[:width]
        kept = len(nodes)
        if log and (d % log == 0 or d == depth - 1):
            print('  beam depth %3d: kept=%4d best=%s elapsed=%.0fs' % (
                d + 1, kept, nodes[0][2], time.time() - t0), flush=True)
        if not nodes:
            break
    emu.nes.controller = 0
    st, path, s = max(nodes, key=lambda t: t[2])
    return BeamResult(list(path), s, len(path), frames, time.time() - t0, expanded, kept)


# ---------------------------------------------------------------------------
# hill climbing on a window of a segment
# ---------------------------------------------------------------------------

class HCResult:
    def __init__(self, pads, score, start, window, iters, frames, seconds, trace_log):
        self.pads = pads            # full replacement pads for [start, start+len)
        self.score = score
        self.start = start
        self.window = window
        self.iters = iters
        self.frames = frames
        self.seconds = seconds
        self.log = trace_log        # list of (iteration, score) improvements

    @property
    def fps(self):
        return self.frames / self.seconds if self.seconds else float('nan')

    def __repr__(self):
        return ('HCResult(score=%s iters=%d frames=%d fps=%.0f improvements=%d)'
                % (self.score, self.iters, self.frames, self.fps, len(self.log)))


def _mutate(pads, alphabet, rng, max_block=16):
    """Return a mutated copy of `pads` (list of ints) plus the changed range."""
    new = list(pads)
    n = len(new)
    m = rng.random()
    if m < 0.55:                       # overwrite a block with one action
        ln = rng.randint(1, max_block)
        a = rng.randrange(0, max(1, n - ln))
        v = rng.choice(alphabet)
        for i in range(a, min(a + ln, n)):
            new[i] = v
        return new, (a, min(a + ln, n))
    if m < 0.85:                       # toggle one frame
        a = rng.randrange(n)
        new[a] = rng.choice(alphabet)
        return new, (a, a + 1)
    # shift a block boundary: insert/delete one frame worth of input
    a = rng.randrange(n)
    ln = rng.randint(1, max_block)
    v = new[a]
    if rng.random() < 0.5:
        for i in range(a, min(a + ln, n)):
            new[i] = v if i + 1 >= n else new[i + 1]
    else:
        for i in range(min(a + ln, n) - 1, a - 1, -1):
            new[i] = new[i - 1] if i > a else v
    return new, (a, min(a + ln, n))


def hill_climb(h, start, pads0, evaluate, alphabet=ALPHA_BASIC, iters=1000,
               max_block=16, seed=0, log=None, patience=None, minimize=False):
    """First-improvement hill climbing with plateau moves.

    `evaluate(pads) -> score` must be deterministic; `pads0` is the starting segment.
    `minimize=True` for objectives where lower is better (e.g. `FirstXReach`) - a
    harness objective with `sign == -1` must be passed through with minimize=True,
    otherwise the climb walks the *wrong way* (this happened in the first round of
    experiments; see notes/36).  Returns HCResult with the best `pads` found.
    """
    rng = random.Random(seed)

    def better(a, b):
        return a < b if minimize else a > b

    def atleast(a, b):
        return a <= b if minimize else a >= b

    cur = list(pads0)
    cur_score = evaluate(cur)
    best, best_score = list(cur), cur_score
    improvement_log = [(0, cur_score)]
    frames = len(cur)
    t0 = time.time()
    stall = 0
    for it in range(1, iters + 1):
        cand, _ = _mutate(cur, alphabet, rng, max_block)
        s = evaluate(cand)
        frames += len(cand)
        if atleast(s, cur_score):                # plateau moves allowed
            if better(s, cur_score):
                improvement_log.append((it, s))
                stall = 0
                if better(s, best_score):
                    best, best_score = list(cand), s
                if log and len(improvement_log) % log == 0:
                    print('  hc it %5d score %s elapsed %.0fs' % (it, s, time.time() - t0),
                          flush=True)
            else:
                stall += 1
        else:
            stall += 1
        if atleast(s, cur_score) and (better(s, cur_score) or rng.random() < 0.5):
            cur, cur_score = cand, s
        if patience and stall > patience:
            break
    return HCResult(best, best_score, start, len(pads0), iters, frames, time.time() - t0,
                    improvement_log)


def segment_evaluator(h, start, objective):
    """Convenience: evaluate(pads) -> score using a harness Objective from `start`."""
    def ev(pads):
        return h.eval_segment(start, pads, objective)
    return ev


# ---------------------------------------------------------------------------
# throughput benchmark
# ---------------------------------------------------------------------------

def bench(h, start=195, n=300):
    emu = Emu(h.rom)
    emu.load(h.state_at(start))
    pads = h.pads[start:start + n]
    t0 = time.time()
    for p in pads:
        emu.nes.controller = p
        emu.nes.step()
    dt = time.time() - t0
    t1 = time.time()
    n_save = 0
    for _ in range(2000):
        st = emu.save()
        n_save += 1
    dts = time.time() - t1
    t2 = time.time()
    tot = 0
    for _ in range(2000):
        tot ^= ram_key(st)
    dth = time.time() - t2
    return dict(frames=n, seconds=dt, fps=n / dt, save_us=dts / n_save * 1e6,
                hash_us=dth / 2000 * 1e6)


def cpu_count():
    return mp.cpu_count() if mp else (os.cpu_count() or 1)


if __name__ == '__main__':
    h = H.TasHarness()
    print(bench(h))
