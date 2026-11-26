"""Backward BFS v2: sound pad-echo projection, resumable, pruned by geometry (task S9).

Goal predicate (unchanged from `bfs.py`, notes/46/47): the RTA end state is
`OperMode ($0770) == 2` **and** `WorldNumber ($075F) == 7`.  Only
`HandleAxeMetatile` (`$de0e`) writes `OperMode = 2`.

Claim(M): from `state_at(A - M)` no input sequence of length ``<= M-1`` reaches a goal
state; `A = 17867`.  The movie is the witness that length ``M`` suffices.

Dedupe keys (see `notes/57-sound-pad-echo-key.md` (the M=4 key) and `notes/59-region-local-key-audit.md`; `tools/endgame/padcheck.py`
is the static dataflow check behind them)
---------------------------------------------------------------------------
``full``  blake2b of the whole 13574-byte savestate -- no assumption at all.
``pad1``  the old (notes/47) mask: zero ``SavedJoypad1Bits $06FC``,
          ``SavedJoypad2Bits $06FD``, ``JoypadBitMask $074A``.
``pad2``  **default / corrected**: zero ``$06FC``/``$06FD``, keep only bits 4-5 of
          ``$074A``/``$074B`` (``& 0x30``).  ``JoypadBitMask`` is read at exactly
          one instruction, ``$8e81 and #%00110000`` (indexed by ``x`` -> both
          ``$074A`` and ``$074B``), before it is conditionally rewritten at
          ``$8e8e``, so it implements Start/Select *edge detection*: only the
          stored start/select bits are live across frames.
          ``$06FC``/``$06FD`` are dead because ``$8e7b`` stores both
          unconditionally, on every frame, at the very start of the frame's NMI
          (``$80e7``), before any gameplay read (all reads are at ``$819d``,
          ``$8247``, ``$8487``, ``$923c``, ``$aeee``-``$b112``, ``$b59e``, all
          reached after ``$80e7``; nothing in ``$8082``-``$80e6`` touches them).
          The older ``pad1``/``pad2`` masks that dropped ``$074A`` entirely were
          unsound: two states differing only in the start/select mask can diverge
          (pause) within one frame.

Optional prune (``--prune``, **off by default**: it is a *hypothesis*, see below)
------------------------------------------------------------------------------
A goal state needs the foot metatile to be the axe ``$c5``, which needs
``x24 >= axeTouchX24 = 18*65536 + 189*256 = 1228032`` (`NesMario/Endgame/Axe.lean`,
proved from the room geometry) and one frame advances ``x24`` by at most ``640``
subpixels when ``Player_X_Speed <= 40`` (`step_le_of_speed` in
`NesMario/Endgame/Axe.lean`, from `NesMario/Bounds/Accel.lean`'s pad-independent
speed cap).  So a state at depth ``d`` is *dead* for Claim(M) unless
``x24 + 640*(M-1-d) >= axeTouchX24``.  Pruning those is sound; it only removes
states that provably cannot reach the axe in the frames that are left.
Counts reported below are post-prune when the flag is given.

**Why it is off by default:** the first step of that argument ("a goal state needs
`HandleAxeMetatile`, i.e. the axe metatile") is *not* proved.  `OperMode ($0770)`
has more writers than notes/46 claimed: besides `$de13` in `HandleAxeMetatile`,
`inc OperMode` at `$82f2` and the indirect `sta ($06),y` at `$90dc`
(`InitializeMemory`) can also change it, so within the 4-frame horizon a
non-axe route to `OperMode = 2` has not been excluded.  The prune is therefore
reported as a *conditional* result (`tools/endgame/bfs2.py --prune`), never as
an assumption-free one.

Usage
    python tools/endgame/bfs2.py --probe --jobs 24
    python tools/endgame/bfs2.py --m 4 --jobs 24 --key pad2
    python tools/endgame/bfs2.py --m 5 --jobs 24 --key pad2      # resumable

Everything is written under `.cache/endgame/bfs2/` (git-ignored): per-level
checkpoints (`m{M}_d{d}.npz`) and the terminal level's per-task digests, so a
killed run resumes where it stopped.
"""
import argparse
import hashlib
import json
import multiprocessing as mp
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from endgame import common as C      # noqa: E402
from search.nes import Emu, RAM_OFF   # noqa: E402

A = 17867                            # first state with OperMode == 2
ALPHABET = bytes(range(256))         # every pad byte; U+D and L+R are legal (notes/46)
DROP_FROZEN = False                   # skip successors that only paused (notes/60)
LO, HI = A - 32, A
OUT_BASE = os.path.join(C.CACHE, 'endgame', 'bfs2')
OUT = OUT_BASE                       # set by `run` to a (key, prune)-specific directory

# --- geometry constants, mirrored from NesMario/Endgame/Axe.lean -------------
AXE_TOUCH_X24 = 18 * 65536 + 189 * 256      # axeTouchX24 = 1228032
MAX_X24_ADVANCE = 640                       # step_le_of_speed (Player_X_Speed <= 40)

# --- RAM probes -------------------------------------------------------------
OPER = RAM_OFF + C.PROBE['oper']
WORLD = RAM_OFF + C.PROBE['world']
PAGE = RAM_OFF + C.PROBE['page']
XPOS = RAM_OFF + C.PROBE['x']
XMOVE = RAM_OFF + C.PROBE['xsub']

# --- dedupe keys -----------------------------------------------------------
# The masks live in `common.py` so that `keycheck.py` perturbs exactly what the key
# ignores; `bfs2` only names them.
JBM_KEEP = C.EDGE_KEEP
# Which pad bits an `--alphabet` screen removes: Start/Select ($30) always, plus
# Up ($08) for the 32-pad screen.  Dropping Up is the *empirical* part: pressing it
# from final-room states moves exactly one byte, $01F8, and no ROM instruction names
# $01F8 (it is stack residue), so a state difference confined to it cannot change
# execution; `inert.py` certifies that premise on any level's checkpoint.
ALPHA_MASK = {64: 0x30, 32: 0x38}
KEY_VER = {'full': 1, 'pad1': 1, 'pad2': 2, 'hist': 1, 'dir': 1, 'pause': 2}  # bump when a mask changes
_DIGEST = 16


def key_full(st):
    return hashlib.blake2b(st.tobytes(), digest_size=_DIGEST).digest()


def key_pad1(st):
    """notes/47 mask -- kept only for A/B comparison; unsound in general."""
    return C.masked_key_legacy(st)


def key_pad2(st):
    """Corrected mask: ``$06FC``/``$06FD`` dead, ``$074A`` only via bits 4-5."""
    return C.masked_key(st)


def key_hist(st):
    """EXPERIMENTAL: also drop ``$000A-$000C`` (recomputed from the fresh pad).

    Sound on the 4-frame `keycheck` fuzz, not proved; see notes/57 §5.7.  The
    *full-run* fuzz (notes/59) shows ``$000A`` is live outside the final room, so
    this key is endgame-local only.
    """
    return C.masked_key_hist(st)


def key_dir(st):
    """EXPERIMENTAL: drop only the directional copies ``$000B/$000C``.

    ``$000A``/``$000D`` are kept because they are live during engine subroutines
    3/4/5/7/8 (see `common.masked_key_dir`); this key is the candidate that the
    full-run fuzz can accept.
    """
    return C.masked_key_dir(st)


def key_pause(st):
    """EXPERIMENTAL: `dir` + the 18 NMI-drift bytes a paused frame can touch.

    Collapses the 192 Start/Select pads into their parent state instead of
    dropping them (compare `--alphabet 64`), so Claim(M) still quantifies over
    every pad.  See `common.masked_key_pause` and notes/60.
    """
    return C.masked_key_pause(st)


KEYS = {'full': key_full, 'pad1': key_pad1, 'pad2': key_pad2, 'hist': key_hist,
        'dir': key_dir, 'pause': key_pause}


# =============================== worker side ===============================
PADS = None
EMU = None
CP = {}


def init(lo, hi, alpha=None, drop_frozen=False):
    global PADS, EMU, ALPHABET, DROP_FROZEN
    if alpha:
        ALPHABET = bytes(alpha)
    DROP_FROZEN = drop_frozen
    PADS = C.pads()
    EMU = Emu()
    CP.clear()
    CP.update(C.window(lo, hi))
    return len(CP)


def _x24(st):
    return (int(st[PAGE]) << 16) | (int(st[XPOS]) << 8) | int(st[XMOVE])


def _goal(st):
    return int(st[OPER]) == 2 and int(st[WORLD]) == 7


def _play(frame0, prefix):
    emu = EMU
    emu.load(CP[frame0])
    for p in prefix:
        emu.step(p)
    return emu


def expand(task):
    """task = (frame0, prefixes_blob, stride, key, remaining) -> bytes payload.

    Expands every prefix in the blob with every pad of ALPHABET.

    Returns ``(digests, pads, prows, x24, flags)`` packed as
      digests : uint8[16*N]   key of each surviving successor (non-goal, unpruned)
      pads    : uint8[N]
      prows   : uint16[N]     index of the parent prefix *within this chunk*
      x24     : int32[N]
      flags   : uint8[N]      1 = goal
    where ``N`` counts the *reported* successors (pruned ones are omitted
    entirely; goals are reported but not carried forward).
    """
    frame0, blob, stride, key, remaining = task
    kf = KEYS[key]
    emu = EMU
    alpha = ALPHABET
    thr = AXE_TOUCH_X24 - MAX_X24_ADVANCE * remaining if remaining >= 0 else -1
    digs = []
    padss = []
    prows = []
    xs = []
    fls = []
    nrows = 1 if stride == 0 else len(blob) // stride
    for row in range(nrows):
        _play(frame0, b'' if stride == 0 else blob[row * stride:(row + 1) * stride])
        base = emu.save()
        for a in alpha:
            emu.load(base)
            emu.step(a)
            st = emu.save()
            u = _x24(st)
            if DROP_FROZEN and not _goal(st) and C.frozen_copy(base, st):
                continue              # pause-only pad: dominated by the parent
            if _goal(st):
                digs.append(kf(st))
                padss.append(a)
                prows.append(row)
                xs.append(u)
                fls.append(1)
            elif u >= thr:
                digs.append(kf(st))
                padss.append(a)
                prows.append(row)
                xs.append(u)
                fls.append(0)
    d = np.frombuffer(b''.join(digs), dtype=np.uint8).reshape(-1, _DIGEST)
    return (d.tobytes(), bytes(padss), np.array(prows, dtype='<u2').tobytes(),
            np.array(xs, dtype='<i4').tobytes(), bytes(fls))


def expand_leaf(task):
    """task = (frame0, prefixes_blob, stride, key, remaining) -> payload.

    Terminal depth: successors are reported but not expanded, so only the goal
    flag, x24 and (for survivors) the digest are needed.

    Returns ``(digests, x24, flags, ngoal, x24max, witness)``.
    """
    frame0, blob, stride, key, remaining = task
    kf = KEYS[key]
    emu = EMU
    alpha = ALPHABET
    thr = AXE_TOUCH_X24 - MAX_X24_ADVANCE * remaining if remaining >= 0 else -1
    digs = []
    xs = []
    fls = []
    ngoal = 0
    xmax = -1
    wit = b''
    nrows = 1 if stride == 0 else len(blob) // stride
    for row in range(nrows):
        prefix = b'' if stride == 0 else blob[row * stride:(row + 1) * stride]
        _play(frame0, prefix)
        base = emu.save()
        for a in alpha:
            emu.load(base)
            emu.step(a)
            st = emu.save()
            u = _x24(st)
            if u > xmax:
                xmax = u
            if DROP_FROZEN and not _goal(st) and C.frozen_copy(base, st):
                continue              # pause-only pad: dominated by the parent
            if _goal(st):
                ngoal += 1
                if not wit:
                    wit = bytes(prefix) + bytes([a])
                digs.append(kf(st))
                xs.append(u)
                fls.append(1)
            elif u >= thr:
                digs.append(kf(st))
                xs.append(u)
                fls.append(0)
    d = np.frombuffer(b''.join(digs), dtype=np.uint8).reshape(-1, _DIGEST)
    return (d.tobytes(), np.array(xs, dtype='<i4').tobytes(), bytes(fls),
            ngoal, xmax, wit)


# =============================== parent side ===============================


def shards(seq, n):
    seq = list(seq)
    k = max(1, (len(seq) + n - 1) // n)
    return [seq[i:i + k] for i in range(0, len(seq), k)]


def blob_of(prefixes):
    """(blob, stride) for a list of equal-length prefixes."""
    if not prefixes:
        return b'', 0
    stride = len(prefixes[0])
    return b''.join(prefixes), stride


def load_level(m, d):
    p = os.path.join(OUT, 'm%d_d%d.npz' % (m, d))
    if not os.path.exists(p):
        return None
    with np.load(p) as z:
        arr = z['prefixes']
        return [bytes(r) for r in arr] if arr.shape[1] else [b''] * arr.shape[0]


def save_level(m, d, prefixes):
    os.makedirs(OUT, exist_ok=True)
    p = os.path.join(OUT, 'm%d_d%d.npz' % (m, d))
    stride = len(prefixes[0]) if prefixes else 0
    if stride == 0:
        arr = np.zeros((len(prefixes), 0), dtype=np.uint8)
    else:
        arr = np.frombuffer(b''.join(prefixes), dtype=np.uint8).reshape(-1, stride)
    np.savez_compressed(p, prefixes=arr)
    return p


def _unpack(res):
    digs, padss, prows, x24s, fls = res
    d = np.frombuffer(digs, dtype=np.uint8).reshape(-1, _DIGEST)
    return (d, np.frombuffer(padss, dtype=np.uint8), np.frombuffer(prows, dtype='<u2'),
            np.frombuffer(x24s, dtype='<i4'), np.frombuffer(fls, dtype=np.uint8))


def run_level_depth(pool, frame0, prefixes, key, remaining, jobs):
    """One non-terminal level: returns (next_prefixes, nsucc, ngoal, witness, x24max)."""
    blob, stride = blob_of(prefixes)
    if stride == 0:                       # depth 1: the root alone
        tasks = [(frame0, b'', 0, key, remaining)]
    else:
        jobn = min(jobs * 8, len(prefixes))
        per = max(1, ((len(prefixes) + jobn - 1) // jobn)) * stride
        tasks = [(frame0, blob[i:i + per], stride, key, remaining)
                 for i in range(0, len(blob), per)]
    # rebuild the prefix index of every chunk to recover witnesses/paths
    idx0 = [0]
    for t in tasks:
        idx0.append(idx0[-1] + (1 if stride == 0 else len(t[1]) // stride))
    res = pool.map(expand, tasks, chunksize=1)
    parts = [_unpack(r) for r in res]
    dig = np.concatenate([p[0] for p in parts]) if parts else np.zeros((0, _DIGEST), np.uint8)
    pads = np.concatenate([p[1] for p in parts]) if parts else np.zeros(0, np.uint8)
    x24 = np.concatenate([p[3] for p in parts]) if parts else np.zeros(0, '<i4')
    fls = np.concatenate([p[4] for p in parts]) if parts else np.zeros(0, np.uint8)
    # map every surviving row to its parent prefix: chunk-relative row + chunk offset
    owner = np.concatenate([idx0[k] + p[2].astype(np.int64) for k, p in enumerate(parts)]) \
        if parts else np.zeros(0, np.int64)
    xmax = int(x24.max()) if len(x24) else -1
    goals = np.nonzero(fls)[0]
    witness = None
    if len(goals):
        g = int(goals[0])
        witness = prefixes[owner[g]] + bytes([pads[g]])
    keep = np.nonzero(fls == 0)[0]
    if len(keep):
        _, first = np.unique(dig[keep], axis=0, return_index=True)
        rep = keep[first]
        nxt = [prefixes[owner[r]] + bytes([pads[r]]) for r in rep]
    else:
        nxt = []
    return nxt, len(dig), len(goals), witness, xmax


def run_leaf_depth(pool, frame0, prefixes, key, remaining, jobs, tag):
    """Terminal level, resumable: per-task digests are cached on disk."""
    part = os.path.join(OUT, tag + '.part')
    os.makedirs(part, exist_ok=True)
    blob, stride = blob_of(prefixes)
    per = 32                                    # prefixes per task
    tasks = []
    for i in range(0, len(prefixes), per):
        chunk = prefixes[i:i + per]
        tasks.append((frame0, b''.join(chunk), stride, key, remaining))
    todo = [i for i in range(len(tasks))
            if not os.path.exists(os.path.join(part, '%06d.bin' % i))]
    print('  terminal: %d tasks, %d cached, %d to run' % (len(tasks), len(tasks) - len(todo), len(todo)),
          flush=True)
    if todo:
        t1 = time.time()
        done = 0
        for i, res in zip(todo, pool.imap(expand_leaf, [tasks[i] for i in todo], chunksize=1)):
            digs, x24s, fls, ngoal, xmax, wit = res
            with open(os.path.join(part, '%06d.bin' % i), 'wb') as fh:
                fh.write(np.uint32(len(digs) // _DIGEST).tobytes())
                fh.write(np.uint32(ngoal).tobytes())
                fh.write(np.int32(xmax).tobytes())
                fh.write(np.uint8(len(wit)).tobytes())
                fh.write(wit)
                fh.write(digs)
                fh.write(fls)
                fh.write(x24s)
            done += 1
            if done % 50 == 0 or done == len(todo):
                el = time.time() - t1
                print('    %d/%d tasks  %.0fs  (%.0f exp/s)'
                      % (done, len(todo), el, done * per * 256 / el), flush=True)
    # gather
    digs, fls, xs = [], [], []
    ngoal = 0
    xmax = -1
    wit = b''
    for i in range(len(tasks)):
        with open(os.path.join(part, '%06d.bin' % i), 'rb') as fh:
            b = fh.read()
        n = int(np.frombuffer(b[0:4], np.uint32)[0])
        ngoal += int(np.frombuffer(b[4:8], np.uint32)[0])
        xmax = max(xmax, int(np.frombuffer(b[8:12], np.int32)[0]))
        wl = b[12]
        w = b[13:13 + wl]
        if w and not wit:
            wit = w
        off = 13 + wl
        digs.append(b[off:off + n * _DIGEST])
        fls.append(b[off + n * _DIGEST: off + n * _DIGEST + n])
        xs.append(b[off + n * _DIGEST + n:])
    dig = (np.frombuffer(b''.join(digs), np.uint8).reshape(-1, _DIGEST)
           if digs else np.zeros((0, _DIGEST), np.uint8))
    if len(dig):
        _, first = np.unique(dig, axis=0, return_index=True)
        ndist = len(first)
    else:
        ndist = 0
    return ndist, ngoal, xmax, wit


def run(m_max, jobs, key, prune, force, alphabet=256, drop_frozen=False):
    global OUT
    OUT = os.path.join(OUT_BASE, '%s_v%d%s%s%s'
                       % (key, KEY_VER[key], '_prune' if prune else '',
                          '' if alphabet == 256 else '_a%d' % alphabet,
                          '_f' if drop_frozen else ''))
    alpha = bytes(range(256)) if alphabet == 256 else bytes(
        p for p in range(256) if not (p & ALPHA_MASK[alphabet]))
    os.makedirs(OUT, exist_ok=True)
    # A resumed level (and a leaf `.part` cache) is trusted byte-for-byte, so a
    # directory written under a different mask must never be reused silently.
    meta = dict(key=key, ver=KEY_VER[key], fingerprint=C.key_fingerprint(key, KEYS[key]),
                A=A, window=[LO, HI], alphabet=alphabet, drop_frozen=bool(drop_frozen))
    mpath = os.path.join(OUT, 'key.json')
    if os.path.exists(mpath):
        with open(mpath) as fh:
            old = json.load(fh)
        if old != meta:
            raise SystemExit(
                'refusing to resume %s:\n  checkpoints were written for  %r\n  this run is %r\n'
                '  delete the directory (or bump KEY_VER): a resumed level is trusted '
                'verbatim, so mixing keys would corrupt the verdict.' % (OUT, old, meta))
    else:
        if any(f.endswith(('.npz', '.part')) for f in os.listdir(OUT)):
            print('WARNING: %s already has checkpoints but no key.json; '
                  'assuming they were written with %r' % (OUT, meta), flush=True)
        with open(mpath, 'w') as fh:
            json.dump(meta, fh, indent=1)
    t0 = time.time()
    C.window(LO, HI)
    report = dict(key=key, prune=bool(prune), A=A, alphabet=256, runs=[])
    with mp.Pool(jobs, initializer=init,
                 initargs=(LO, HI, None if alphabet == 256 else alpha, drop_frozen)) as pool:
        print('workers ready: %d pads, key=%s, prune=%s, drop_frozen=%s, window %d..%d'
              % (len(alpha), key, prune, drop_frozen, LO, HI), flush=True)
        for M in range(2, m_max + 1):
            root = A - M
            if root < LO:
                print('M=%d needs state_at(%d) < window start %d' % (M, root, LO))
                break
            t1 = time.time()
            entry = dict(M=M, root=root, depths=[], verdict=None)
            level = [b'']                       # depth 0: the root alone
            for depth in range(1, M):
                terminal = (depth == M - 1)
                remaining = (M - 1 - depth) if prune else -1
                lvl_file = os.path.join(OUT, 'm%d_d%d.npz' % (M, depth))
                if (not terminal) and (not force) and os.path.exists(lvl_file):
                    level = load_level(M, depth)
                    print('  M=%d depth=%d/%d: resumed %d states from checkpoint'
                          % (M, depth, M - 1, len(level)), flush=True)
                    continue
                if terminal:
                    tag = 'm%d_d%d_%s_v%d_%s' % (M, depth, key, KEY_VER[key],
                                                 C.key_fingerprint(key, KEYS[key])[:8])
                    ndist, ngoal, xmax, wit = run_leaf_depth(
                        pool, root, level, key, remaining, jobs, tag)
                    print('  M=%d depth=%d/%d (terminal): %d successors, %d distinct, '
                          '%d goal, x24max=%d  [%.0fs]'
                          % (M, depth, M - 1, len(level) * len(alpha), ndist, ngoal, xmax,
                             time.time() - t1), flush=True)
                    entry['depths'].append(dict(depth=depth, expansions=len(level) * len(alpha),
                                                distinct=ndist, goals=ngoal, x24max=xmax))
                    if ngoal:
                        entry['verdict'] = 'FAIL'
                        entry['witness'] = wit.hex()
                else:
                    nxt, nsucc, ngoal, wit, xmax = run_level_depth(
                        pool, root, level, key, remaining, jobs)
                    save_level(M, depth, nxt)
                    print('  M=%d depth=%d/%d: %d successors -> %d distinct  [%.0fs]'
                          % (M, depth, M - 1, nsucc, len(nxt), time.time() - t1), flush=True)
                    entry['depths'].append(dict(depth=depth, expansions=nsucc,
                                                states=len(nxt), x24max=xmax))
                    if ngoal:
                        entry['verdict'] = 'FAIL'
                        entry['witness'] = wit.hex()
                    level = nxt
                if entry['verdict'] == 'FAIL':
                    break
            if entry['verdict'] is None:
                entry['verdict'] = 'PROVED'
            entry['seconds'] = round(time.time() - t1, 1)
            report['runs'].append(entry)
            print('M=%d: %s  (last %d frames optimal: %s)  [%.0fs]'
                  % (M, entry['verdict'], M,
                     'YES' if entry['verdict'] == 'PROVED' else 'NO -- ' + str(entry.get('witness')),
                     entry['seconds']), flush=True)
            with open(os.path.join(OUT, 'bfs2_%s%s.json' % (key, '' if prune else '_noprune')), 'w') as fh:
                json.dump(report, fh, indent=1)
            if entry['verdict'] == 'FAIL':
                print('  -> the movie is NOT optimal in its last %d frames' % M)
                break
    print('total %.0fs' % (time.time() - t0))


def probe(jobs, key):
    C.window(LO, HI)
    w = C.window(LO, HI)
    for M in range(2, 7):
        st = w[A - M]
        print('state_at(%d) x24=%d oper=%d world=%d' % (A - M, _x24(st), int(st[OPER]), int(st[WORLD])))
    with mp.Pool(jobs, initializer=init, initargs=(LO, HI, None if alphabet == 256 else alpha)) as pool:
        prefixes = [b'', b'\x00', b'\x80']
        blob, stride = blob_of(prefixes)
        task = (A - 6, blob, stride, key, 0)
        t = time.time()
        pool.map(expand, [task] * jobs, chunksize=1)
        el = time.time() - t
        n = len(prefixes) * 256 * jobs
        print('throughput: %d expansions in %.1fs = %.0f exp/s (%.2f ms/exp, %d jobs)'
              % (n, el, n / el, 1000 * el / n, jobs))
        est = {4: 8480 * 256, 5: 185216 * 256}
        for M, nn in est.items():
            print('  M=%d terminal %d expansions -> %.1f h at this rate'
                  % (M, nn, nn / (n / el) / 3600))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--m', type=int, default=3, help='largest M (trailing frames) to try')
    ap.add_argument('--jobs', type=int, default=max(1, (os.cpu_count() or 8) - 1))
    ap.add_argument('--key', choices=sorted(KEYS), default='pad2')
    ap.add_argument('--drop-frozen', action='store_true',
                    help='skip successors equal to their parent modulo pause drift')
    ap.add_argument('--prune', dest='prune', action='store_true',
                    help='enable the (hypothesis-dependent) x24 prune; OFF by default')
    ap.add_argument('--force', action='store_true', help='ignore level checkpoints')
    ap.add_argument('--alphabet', type=int, default=256, choices=[256, 64, 32],
                    help='256 = every pad byte; 64 = A/B/L/R only (Start/Select pause, '
                         'which freezes the whole game, so it can only waste a frame)')
    ap.add_argument('--probe', action='store_true')
    a = ap.parse_args()
    if a.probe:
        probe(a.jobs, a.key)
    else:
        run(a.m, a.jobs, a.key, a.prune, a.force, a.alphabet, a.drop_frozen)


if __name__ == '__main__':
    main()
