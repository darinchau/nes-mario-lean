"""Room-level beam search for a faster 8-4 axe finish (task B1, step 2).

The final 8-4 room starts at movie frame 17588 (last control start before the
axe; notes/35 milestone table) and the TAS touches the axe during frame 17866,
i.e. 279 frames from `state_at(17588)`.  Because the axe end is *not* subject to
the frame rule, every frame saved here lowers the objective 1:1.

Search: level-synchronous beam over pad sequences played from `state_at(root)`.
Each depth expands every beam state with the whole alphabet (256 pads by default,
which includes L+R and U+D) and keeps the `width` best successors by `score`.  A
state is a win as soon as `OperMode == 2` is observed, so success at depth d means
"axe touched d frames after the root" (the TAS needs 279).

State handling: the parent publishes the beam into a shared `RawArray` of `width`
savestates; workers read slots directly, so no 13.5 KiB state is ever pickled.
Workers return only `(slot, pad, key, x24, y, pstate, oper)`; the parent
re-materialises the surviving children (width x 1 emulator step).

Deduplication inside a depth uses `common.masked_key` (pad-echo bytes zeroed, see
notes/47 and `tools/endgame/mask_test.py`) or, with `--key full`, the whole
savestate.

Usage
    python tools/endgame/search84.py --root 17588 --width 300 --alpha small --jobs 14
    python tools/endgame/search84.py --root 17588 --width 64  --alpha full  --jobs 14
"""
import argparse
import json
import multiprocessing as mp
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from endgame import common as C                          # noqa: E402
from search.nes import Emu, RAM_OFF, STATE_LEN as SL     # noqa: E402

OPER = RAM_OFF + C.OPER_MODE
PAGE = RAM_OFF + C.PROBE['page']
XPOS = RAM_OFF + C.PROBE['x']
XMOVE = RAM_OFF + C.PROBE['xsub']
YPOS = RAM_OFF + C.PROBE['y']
YHIGH = RAM_OFF + C.PROBE['yhigh']
PSTATE = RAM_OFF + C.PROBE['state']

A = 17867                       # first state with OperMode == 2
ROOT = 17588                    # last control start of 8-4 (notes/35)
OUT = os.path.join(C.CACHE, 'endgame')

# 32 semantically distinct pads (bit order R=1,L=2,D=4,U=8,St=0x10,Sel=0x20,B=0x40,A=0x80)
SMALL = [lr | ab | ud
         for lr in (0, 0x01, 0x02, 0x03)          # nothing / R / L / L+R
         for ud in (0, 0x04, 0x08, 0x0C)          # nothing / D / U / U+D
         for ab in (0, 0x40, 0x80, 0xC0)]         # nothing / B / A / A+B
ALPHAS = {'small': SMALL, 'full': list(range(256))}

SH = None            # RawArray('B', width*SL), shared with the workers
KF = ['masked']
EMU = None


def x24_of(st):
    return (int(st[PAGE]) << 16) | (int(st[XPOS]) << 8) | int(st[XMOVE])


def yabs_of(st):
    return (int(st[YHIGH]) << 8) | int(st[YPOS])


def _emu():
    global EMU
    if EMU is None:
        EMU = Emu()
    return EMU


def set_shared(sh, keyname):
    global SH
    SH = sh
    KF[0] = keyname


def expand(task):
    """task = (slot, pads) -> [(slot, pad, key, x24, y, pstate, oper)]."""
    slot, pads_ = task
    kf = {'full': C.full_key, 'masked': C.masked_key}[KF[0]]
    emu = _emu()
    st = np.array(np.frombuffer(SH, dtype=np.uint8, count=SL, offset=slot * SL))
    emu.load(st)
    base = emu.save()
    out = []
    for a in pads_:
        emu.load(base)
        emu.step(a)
        s = emu.save()
        out.append((slot, a, kf(s), x24_of(s), yabs_of(s), int(s[PSTATE]), int(s[OPER])))
    return out


def score_of(kind, u, y, pstate, yref):
    if kind == 'x24ground':
        return u + (512 if pstate == 0 else 0)
    if kind == 'tasy':
        return u + (512 if pstate == 0 else 0) - abs(y - yref)
    return u


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', type=int, default=ROOT)
    ap.add_argument('--width', type=int, default=256)
    ap.add_argument('--alpha', choices=sorted(ALPHAS), default='small')
    ap.add_argument('--depth', type=int, default=0, help='max depth (default: TAS finish)')
    ap.add_argument('--jobs', type=int, default=max(1, (os.cpu_count() or 8) - 1))
    ap.add_argument('--key', choices=['full', 'masked'], default='masked')
    ap.add_argument('--score', choices=['x24', 'x24ground', 'tasy'], default='x24')
    ap.add_argument('--tag', default='')
    ap.add_argument('--seed', choices=['tas', 'none'], default='tas',
                    help='keep the TAS continuation in the beam at every depth')
    ap.add_argument('--save-states', type=int, default=0,
                    help='also dump the final beam states to .cache (0 = no)')
    a = ap.parse_args()
    root, pads = a.root, ALPHAS[a.alpha]
    depth_max = a.depth or (A - root)
    os.makedirs(OUT, exist_ok=True)

    w = C.window(max(0, root - 1), A)
    ref, emu = [], Emu()
    emu.load(w[root])
    tas = C.pads()
    for i in range(depth_max + 1):
        st = emu.save()
        ref.append((x24_of(st), yabs_of(st)))
        emu.step(tas[root + i] if root + i < len(tas) else 0)
    print('root=%d alpha=%s width=%d key=%s score=%s jobs=%d depth_max=%d'
          % (root, a.alpha, a.width, a.key, a.score, a.jobs, depth_max), flush=True)
    print('TAS reference: x24 %d -> %d over %d frames' % (ref[0][0], ref[-1][0], depth_max),
          flush=True)

    sh = mp.RawArray('B', (a.width + 2) * SL)
    set_shared(sh, a.key)
    report = dict(root=root, alpha=a.alpha, width=a.width, key=a.key, score=a.score,
                  tas_finish=A - root, depths=[])

    with mp.Pool(a.jobs, initializer=set_shared, initargs=(sh, a.key)) as pool:
        beam = [(None, b'', np.array(w[root]))]          # (key, path, state)
        tas_state = np.array(w[root])                    # the TAS's own state at depth d
        tas_path = b''
        for d in range(1, depth_max + 1):
            t0 = time.time()
            for i, (_, _, st) in enumerate(beam):
                sh[i * SL:(i + 1) * SL] = st.tobytes()
            nsh = max(1, a.jobs * 2)
            tasks = [(i, pads[j::nsh]) for i in range(len(beam)) for j in range(nsh)]
            res = pool.map(expand, tasks, chunksize=1)
            succ = [s for r in res for s in r]
            goals = [s for s in succ if s[6] == 2]
            stats = dict(depth=d, successors=len(succ),
                         x24max=max((s[3] for s in succ), default=-1),
                         distinct=len(set(s[2] for s in succ)),
                         tas_x24=ref[min(d, len(ref) - 1)][0])
            tas_pad = tas[root + d - 1] if root + d - 1 < len(tas) else 0
            emu.load(tas_state)
            emu.step(tas_pad)
            tas_state = emu.save()
            tas_path = tas_path + bytes([tas_pad])
            tas_key = C.masked_key(tas_state) if a.key == 'masked' else C.full_key(tas_state)

            # how many *distinct* states are strictly ahead of the TAS in x24?
            stats['ahead'] = len({k for k, u in
                                  [((s[2]), s[3]) for s in succ] if u > stats['tas_x24']})
            if goals:
                g = max(goals, key=lambda s: s[3])
                path = beam[g[0]][1] + bytes([g[1]])
                stats['goal'] = True
                report['depths'].append(stats)
                report['finish_depth'] = d
                report['path'] = path.hex()
                report['saved_frames'] = (A - root) - d
                with open(os.path.join(OUT, 'search84_%s.json' % (a.tag or a.alpha)), 'w') as fh:
                    json.dump(report, fh, indent=1)
                print('depth %d: GOAL in %d frames (x24=%d)  path=%s' % (d, d, g[3], path.hex()),
                      flush=True)
                print('BEATS THE TAS BY %d FRAMES -> objective %d'
                      % ((A - root) - d, (root + d - 1) - 195), flush=True)
                return
            yref = ref[min(d, len(ref) - 1)][1]
            best = {}
            for s in succ:
                slot, pad, key, u, y, pstate, oper = s
                sc = score_of(a.score, u, y, pstate, yref)
                cur = best.get(key)
                if cur is None or sc > cur[0]:
                    best[key] = (sc, s)
            top = sorted(best.values(), key=lambda t: -t[0])[:a.width]
            prev = beam
            beam = []
            seen_keys = set()
            for sc, s in top:
                slot, pad, key, u, y, pstate, oper = s
                emu.load(prev[slot][2])
                emu.step(pad)
                beam.append((key, prev[slot][1] + bytes([pad]), emu.save()))
                seen_keys.add(key)
            if a.seed == 'tas' and tas_key not in seen_keys and len(beam) > 0:
                beam.append((tas_key, tas_path, tas_state))
            stats['tas_in_beam'] = any(k == tas_key for k, _, _ in beam)
            report['depths'].append(stats)
            print('depth %3d/%d: %5d succ, %4d distinct, x24max=%d (TAS %d, ahead=%d, '
                  'tas_in_beam=%s)  [%.0fs]'
                  % (d, depth_max, stats['successors'], stats['distinct'],
                     stats['x24max'], stats['tas_x24'], stats['ahead'],
                     stats['tas_in_beam'], time.time() - t0), flush=True)
            if d % 20 == 0:
                with open(os.path.join(OUT, 'search84_%s.json' % (a.tag or a.alpha)), 'w') as fh:
                    json.dump(report, fh, indent=1)
    report['finish_depth'] = None
    with open(os.path.join(OUT, 'search84_%s.json' % (a.tag or a.alpha)), 'w') as fh:
        json.dump(report, fh, indent=1)
    print('no goal found within %d frames (TAS: %d)' % (depth_max, A - root))


if __name__ == '__main__':
    main()
