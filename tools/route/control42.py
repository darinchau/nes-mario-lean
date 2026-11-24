"""S1: positive control for the route-search harness -- a 4-2 beam search.

Why this tool exists (notes/36 T4, notes/40 R3/S1, notes/43)

  `tools/route/explore.py` only tries mutations confined to `--span` frames and
  then *rejoins the TAS pads*.  That cannot express "play the last part of the
  4-2 warp-zone room slightly differently", because the payoff frame is itself a
  button press: in the HappyLee TAS the 4-2 -> 8-1 area change happens on the
  frame that presses **Down** (pad 0x04, entering the warp pipe), and 0x04 is not
  in `explore.ALPHABET`.  A mutation that lands Mario on the pipe one frame
  earlier therefore still waits for the TAS's own Down press and shows no gain.

  This tool runs a *frame-synchronous beam search* over an arbitrary window:
  level `f` holds up to `--width` RAM-distinct savestates reached by playing
  `pads[F0 .. f-1]` with inputs from `--alphabet`, scored by a potential
  (`--score`), with an exact event test on every expanded child.  The first
  level at which the event fires *is* the answer, because levels are processed
  in frame order.

Frame convention (notes/30, same as tools/search/harness.py): `state_at(n)` is
the state in which movie frame `n` is next; a level-f state is therefore
"frames F0..f-1 already played".  `explore.py` reports an event at label `t`
when the state after playing frames `0..t-1` first shows the change, so a beam
event at level `t` is directly comparable with `explore.py`'s `base_event`.

CLI
    python tools/route/control42.py --start 7634 --end 7730 --cap 7722 \
        --width 2000 --alphabet full --score groundleft --jobs 16

    python tools/route/control42.py --start 6584 --end 7171 --event pipe \
        --width 400 --alphabet basic --score right --jobs 16
"""
import argparse
import hashlib
import json
import os
import sys
import time

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

from search import harness as H          # noqa: E402
from search import movie as M            # noqa: E402
from search import nes as N              # noqa: E402
from search.nes import Emu, RAM          # noqa: E402

CACHE = os.path.join(N.ROOT, '.cache')

# controller bits (game order, see tools/search/nes.py)
R, L, D, U = 0x01, 0x02, 0x04, 0x08
START, SELECT, B, A = 0x10, 0x20, 0x40, 0x80

ALPHABETS = {
    # every pad combination that can show up in a run/down-pipe/turnaround frame
    'full': [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06,
             0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46,
             0x80, 0x81, 0x82, 0x83, 0x84,
             0xC0, 0xC1, 0xC2, 0xC3, 0xC4],
    # explore.py's span-1 alphabet, kept for A/B comparison (no Down!)
    'explore': [0x00, 0x01, 0x02, 0x03, 0x80, 0x81, 0x82, 0x83,
                0x40, 0x41, 0x84, 0x44, 0xC0, 0xC1],
    # directions + jump + run, the 4-2 room alphabet
    'room': [0x00, 0x01, 0x02, 0x03, 0x04, 0x40, 0x41, 0x42, 0x43,
             0x80, 0x81, 0x82, 0x83, 0x84, 0xC0, 0xC1, 0xC2],
    'basic': [0, R, L, A, B, R | A, R | B, R | A | B, L | A, L | B, D, L | D],
}

_X = RAM['Player_X_Position']
_P = RAM['Player_PageLoc']
_Y = RAM['Player_Y_Position']
_YH = RAM['Player_Y_HighPos']
_ST = RAM['Player_State']
_XS = RAM['Player_X_Speed']
_OM = RAM['OperMode']
_TASK = RAM['OperMode_Task']
_GES = RAM['GameEngineSubroutine']
_W = RAM['WorldNumber']
_L = RAM['LevelNumber']
_AA = RAM['AreaNumber']


# ---------------------------------------------------------------------------
# scoring / event / pruning on a raw 2 KiB RAM block
# ---------------------------------------------------------------------------

def ram_key(ram):
    return (ram[_W], ram[_L], ram[_AA])


def score(ram, mode, anchor, sched=None):
    """Lower is better.  `ram` is a 2048-byte bytes object."""
    st = int(ram[_ST])
    # NB: ram is a uint8 ndarray -- without the int() casts `P * 256` wraps mod 256
    x = int(ram[_P]) * 256 + int(ram[_X])
    if mode == 'left':
        return (x,)
    if mode == 'right':
        return (-x,)
    if mode == 'groundleft':
        return (0 if st == 0 else 1, x)
    if mode == 'groundright':
        return (0 if st == 0 else 1, -x)
    if mode == 'bandleft':
        # prefer grounded, then closeness to `anchor` from the right (a state at
        # anchor-1 px is as good as one at anchor), then further left
        return (0 if st == 0 else 1, 0 if x > anchor else 1, abs(x - anchor))
    if mode == 'eta':
        # estimated frames until this state reaches `anchor` while moving left:
        # Player_X_Speed is 1/16 px per frame, so 16*(x-anchor)/(-v) frames.
        v = int(ram[_XS])
        v = v - 256 if v > 127 else v
        rem = x - anchor
        if rem <= 0:
            eta = 0
        elif v < 0:
            eta = int(16.0 * rem / (-v))
        else:
            eta = 999999
        return (eta, abs(x - anchor))
    if mode == 'etaright':
        # frames until this state reaches `anchor` moving right
        v = int(ram[_XS])
        v = v - 256 if v > 127 else v
        rem = anchor - x
        if rem <= 0:
            eta = 0
        elif v > 0:
            eta = int(16.0 * rem / v)
        else:
            eta = 999999
        return (eta, abs(x - anchor))
    if mode == 'lead':
        # `sched[x]` = how many frames ahead of the TAS schedule a state at
        # absolute x is (see build_sched); bigger is better, so negate.
        lead = sched[x if x < sched.shape[0] else sched.shape[0] - 1]
        return (-int(lead), abs(x - anchor))
    raise SystemExit('unknown score %r' % (mode,))


def dead(ram):
    """Cheap death / unusable-state filter."""
    if ram[_OM] != 1:
        return True
    if ram[_YH] >= 2:            # fell below the screen
        return True
    return False


# ---------------------------------------------------------------------------
# worker
# ---------------------------------------------------------------------------

_W_EMU = None


def _init(rom):
    global _W_EMU
    _W_EMU = Emu(rom)


def _load(emu, st):
    """cynes only accepts an ndarray; we move savestates around as bytes."""
    if isinstance(st, (bytes, bytearray, memoryview)):
        emu.load(np.frombuffer(st, dtype=np.uint8).copy())
    else:
        emu.load(st)


def _eval_shard(task):
    """Expand the parent states of one shard.

    task = (shard_id, off, states, pads, base, mode, anchor, keep, cap, level)
    Returns (shard_id, hits, cands) where
      hits  = [(parent_idx, pad, level+1)]   event frames, parent_idx is global
      cands = [(parent_idx, pad, score, key, state_bytes)]
    """
    sid, off, states, pads, base, target, mode, anchor, keep, cap, level, sched = task
    emu = _W_EMU
    n = emu.nes
    hits, cands = [], []
    for pidx0, st in enumerate(states):
        pidx = off + pidx0
        for pad in pads:
            _load(emu, st)
            emu.step(pad)
            raw = emu.ram()
            k = ram_key(raw)
            if target == 'warpzone':
                # the pipe entrance only counts if it really leads to the 4-2
                # warp zone: the entrance frame alone is not enough (3 frames
                # earlier lands in a *different* warp room at PageLoc 8 that
                # has no 8-1 pipe -- verified by full-movie replay).  So play
                # the ~74-frame pipe sequence out and test the room signature.
                if int(raw[_GES]) == 3:
                    _load(emu, emu.save().tobytes())
                    ok = False
                    for _ in range(96):
                        emu.step(0)
                        if int(emu.r(_X)) == 24 and int(emu.r(_P)) == 0 and                                 int(emu.r(_Y)) + 256 * int(emu.r(_YH)) >= 400:
                            ok = True
                            break
                    _load(emu, emu.save().tobytes())
                    if ok:
                        hits.append((pidx, pad, level + 1))
                    continue
                cands.append((pidx, pad, score(raw, mode, anchor, sched),
                              hashlib.blake2b(raw, digest_size=12).digest(),
                              emu.save().tobytes()))
                continue
            if target == 'ges3':
                # the pipe-entrance subroutine: the frame the TAS presses Down
                # on the pipe (0x04) that leads to the next area
                if int(raw[_GES]) == 3:
                    hits.append((pidx, pad, level + 1))
                    continue
            elif k == target:
                hits.append((pidx, pad, level + 1))
                continue
            if k != base:
                # a *different* destination (e.g. the 7-1 pipe in the 4-2 warp
                # room) or a transient transition blackout: not our objective
                continue
            if cap is not None and level + 1 > cap:
                continue
            if dead(raw):
                continue
            cands.append((pidx, pad, score(raw, mode, anchor, sched),
                          hashlib.blake2b(raw, digest_size=12).digest(),
                          emu.save().tobytes()))
    cands.sort(key=lambda c: c[2])
    return sid, hits, cands[:keep]

def target_key(start, base, ref_path):
    """The (World,Level,Area) the TAS arrives at after `start`, i.e. the key we
    want to reach *earlier*."""
    R = np.asarray(np.load(ref_path, mmap_mode='r'))
    for f in range(max(1, start), min(R.shape[0], start + 4000)):
        k = (int(R[f, _W]), int(R[f, _L]), int(R[f, _AA]))
        if k != base:
            return k
    return None


# ---------------------------------------------------------------------------
# schedule potential for --score lead
# ---------------------------------------------------------------------------

def build_sched(start, end, ref_path, cap, _unused):
    """For every level f in [start, end] return a table t with

        t[x] = min(cap, first level k >= f at which the TAS is at absolute
                  x-position <= x) - f

    i.e. "how many frames ahead of the TAS schedule is a state at x", capped at
    `cap`.  Levels past the TAS's final position therefore score `cap` (the TAS
    never gets there again), which is what we want: being further along the
    level than the TAS ever is at-or-after this frame is as good as it gets.
    """
    R = np.asarray(np.load(ref_path, mmap_mode='r'))
    XMAX = 1024
    nxt = np.full(XMAX, 10 ** 6, dtype=np.int64)
    out = [None] * (end + 1)
    for f in range(end, start - 1, -1):
        a = int(R[f - 1, RAM['Player_PageLoc']]) * 256 + int(R[f - 1, RAM['Player_X_Position']])             if f - 1 >= 0 else 0x2c
        if 0 <= a < XMAX:
            nxt[a:] = f
        out[f] = np.minimum(nxt - f, cap).astype(np.int32)
    return out


# ---------------------------------------------------------------------------
# driver
# ---------------------------------------------------------------------------

def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--start', type=int, required=True, help='first frame of the window')
    ap.add_argument('--end', type=int, required=True, help='last frame of the window (exclusive)')
    ap.add_argument('--cap', type=int, default=None, help='stop (and drop) at this level')
    ap.add_argument('--event', default='target', choices=['target', 'area', 'ges3', 'warpzone'],
                    help="target = (World,Level,Area) becomes the TAS's post-warp "
                         "key; area = any change of that key")
    ap.add_argument('--width', type=int, default=1000, help='beam width')
    ap.add_argument('--alphabet', default='room', choices=sorted(ALPHABETS))
    ap.add_argument('--score', default='groundleft')
    ap.add_argument('--anchor', type=int, default=42, help='target x for --score bandleft/lead')
    ap.add_argument('--ref', default=os.path.join(CACHE, 'route_tas_ram.npy'),
                    help='reference RAM series for --score lead')
    ap.add_argument('--lead-cap', type=int, default=60,
                    help='cap on the frames-ahead potential of --score lead')
    ap.add_argument('--jobs', type=int, default=1)
    ap.add_argument('--budget', type=int, default=10800, help='wall seconds; stop cleanly')
    ap.add_argument('--out', default=None, help='JSON result path')
    ap.add_argument('--jsonl', default=None, help='per-level log path')
    ap.add_argument('--fm2', default=None, help='write the winning movie here')
    ap.add_argument('--save-beam', default=None,
                    help='write the final beam (states + pad histories) here')
    ap.add_argument('--load-beam', default=None,
                    help='start from a beam written by --save-beam')
    ap.add_argument('--quiet', action='store_true')
    args = ap.parse_args(argv)

    pads = M.tas_pads()
    h = H.TasHarness(pads)
    alpha = ALPHABETS[args.alphabet]
    out = args.out or os.path.join(CACHE, 'control42_%d_%d.json' % (args.start, args.end))
    jsonl = args.jsonl or out.replace('.json', '.jsonl')

    scheds = None
    if args.score == 'lead':
        scheds = build_sched(args.start, args.end, args.ref, args.lead_cap,
                             (args.width, ))

    st0 = h.state_at(args.start)
    emu = Emu(N.ROM)
    _load(emu, st0)
    base = (emu.r(_W), emu.r(_L), emu.r(_AA))
    target = None
    if args.event == 'warpzone':
        target = 'warpzone'
    elif args.event == 'ges3':
        target = 'ges3'
    elif args.event == 'target':
        target = target_key(args.start, base, args.ref)
        if target is None:
            raise SystemExit('no (World,Level,Area) change after frame %d in %s'
                             % (args.start, args.ref))
    if not args.quiet:
        print('window %d..%d cap=%s event=%s target=%s width=%d alphabet=%s(%d) score=%s jobs=%d'
              % (args.start, args.end, args.cap, args.event, target, args.width,
                 args.alphabet, len(alpha), args.score, args.jobs), flush=True)

    if args.load_beam:
        z = np.load(args.load_beam, allow_pickle=False)
        blob = z['hist_blob'].tobytes()
        lens = z['hist_len']
        beam, off = [], 0
        for i, st in enumerate(z['states']):
            n = int(lens[i])
            beam.append((st.tobytes(), blob[off:off + n]))
            off += n
        if not args.quiet:
            print('loaded %d beam states from %s' % (len(beam), args.load_beam))
    else:
        beam = [(st0.tobytes(), b'')]       # (state, pad history)
    t0 = time.time()
    levels = {}
    found = None
    stop = None

    def chunks(seq, k):
        k = max(1, k)
        n = max(1, (len(seq) + k - 1) // k)
        return [seq[i:i + n] for i in range(0, len(seq), n)]

    pool = None
    if args.jobs > 1:
        import multiprocessing as mp
        pool = mp.Pool(args.jobs, initializer=_init, initargs=(N.ROM,))
    else:
        _init(N.ROM)

    jl = open(jsonl, 'w')
    try:
        for level in range(args.start, args.end):
            if stop is not None:
                break
            if args.cap is not None and level > args.cap:
                break
            if time.time() - t0 > args.budget:
                stop = 'budget'
                break
            sched = None if scheds is None else scheds[min(level, len(scheds) - 1)]
            shards = chunks([s for s, _ in beam], 4 * args.jobs)
            keep = max(64, (2 * args.width) // max(1, len(shards)))
            tasks = []
            off = 0
            for sid, shard in enumerate(shards):
                tasks.append((sid, off, shard, alpha, base, target, args.score,
                              args.anchor, keep, args.cap, level, sched))
                off += len(shard)
            if pool is None:
                results = [_eval_shard(t) for t in tasks]
            else:
                results = pool.map(_eval_shard, tasks)
            hits = []
            cands = []
            for _sid, sh, cd in results:
                hits.extend(sh)
                cands.extend(cd)
            # hits: first level reached wins (levels are processed in order)
            if hits:
                pidx, pad, lvl = hits[0]
                hist = beam[pidx][1] + bytes([pad])
                found = dict(level=lvl, hits=len(hits), history=list(hist),
                             pads=hist)
                if not args.quiet:
                    print('  EVENT at level %d (%d hit(s))' % (lvl, len(hits)), flush=True)
                break
            cands.sort(key=lambda c: c[2])
            seen = set()
            nbeam = []
            for pidx, pad, sc, key, st in cands:
                if key in seen:
                    continue
                seen.add(key)
                nbeam.append((st, beam[pidx][1] + bytes([pad])))
                if len(nbeam) >= args.width:
                    break
            if not nbeam:
                stop = 'beam empty at level %d' % level
                break
            beam = nbeam
            lv = dict(level=level + 1, width=len(beam), cands=len(cands),
                      best=beam[0][0] and None)
            # best score of the surviving beam (for the log)
            _load(emu, beam[0][0])
            lv['best_x'] = emu.r(_P) * 256 + emu.r(_X)
            lv['best_st'] = emu.r(_ST)
            lv['best_y'] = emu.r(_YH) * 256 + emu.r(_Y)
            lv['elapsed'] = round(time.time() - t0, 1)
            jl.write(json.dumps(lv) + '\n')
            jl.flush()
            if not args.quiet and (level + 1 - args.start) % 8 == 0:
                print('  level %d  beam=%d cands=%d best x=%d y=%d st=%d  %.0fs'
                      % (lv['level'], lv['width'], lv['cands'], lv['best_x'],
                         lv['best_y'], lv['best_st'], lv['elapsed']), flush=True)
    finally:
        jl.close()
        if pool is not None:
            pool.close()
            pool.join()

    if args.save_beam:
        blob = b''.join(h for _, h in beam)
        np.savez(args.save_beam,
                 states=np.frombuffer(b''.join(s for s, _ in beam), dtype=np.uint8)
                        .reshape(len(beam), -1),
                 hist_blob=np.frombuffer(blob, dtype=np.uint8),
                 hist_len=np.array([len(h) for _, h in beam], dtype=np.int32))
        if not args.quiet:
            print('saved beam of %d states to %s' % (len(beam), args.save_beam))
    res = dict(start=args.start, end=args.end, cap=args.cap, event=args.event,
               width=args.width, alphabet=args.alphabet, n_alpha=len(alpha),
               score=args.score, jobs=args.jobs,
               elapsed=round(time.time() - t0, 1),
               final_level=level if 'level' in dir() else None,
               stop=stop, found=(None if found is None else
                                 {k: v for k, v in found.items() if k != 'pads'}))
    os.makedirs(os.path.dirname(os.path.abspath(out)) or '.', exist_ok=True)
    with open(out, 'w') as f:
        json.dump(res, f, indent=1)
    if found is None:
        print('NO EVENT in %d..%d after %.1fs (stop=%s)' % (args.start, args.end, res['elapsed'], stop),
              flush=True)
        return 1
    print('FOUND level %d  (start %d)  elapsed %.1fs' % (found['level'], args.start, res['elapsed']))
    # winning movie: TAS frames before the window + beam history
    fm2 = args.fm2 or os.path.join(CACHE, 'control42_hit_%d.fm2' % args.start)
    Movie = M.Movie.load(M.FM2)
    Movie.spliced(args.start, list(found['pads'])).write(fm2)
    print('wrote', fm2)
    print('history:', ' '.join('%02x' % p for p in found['pads']))
    return 0


if __name__ == '__main__':
    sys.exit(main())
