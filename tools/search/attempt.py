"""Search attempts on segments of the HappyLee TAS (+ the end-to-end verification protocol).

    python tools/search/attempt.py g2                  # gate G2: exhaustive/beam on 60 frames
    python tools/search/attempt.py hc 1-1  --len 200 --iters 600
    python tools/search/attempt.py hc 4-1  --len 300 --iters 600
    python tools/search/attempt.py hc 8-4e --len 200 --iters 1500
    python tools/search/attempt.py verify <pads-file> [--tag name]

`hc <level>` hill-climbs a window of the TAS segment for that level, with the local
objective "reach the TAS's end-of-window position as early as possible"
(`harness.FirstXReach`).  The result is reported as a *segment* metric and (if the
window is spliced back into the movie) as the end-to-end movie objective, which is
the only number that counts (notes/36 §Frame rule).
"""
import argparse
import json
import os
import subprocess
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

from search import harness as H          # noqa: E402
from search import movie as M            # noqa: E402
from search import nes as N              # noqa: E402
from search import search as S           # noqa: E402
from search import slack as SL           # noqa: E402
from search import trace as T            # noqa: E402

CACHE = os.path.join(N.ROOT, '.cache')

# segment definitions: name -> (control start frame, "segment end" description)
SEGMENTS = {
    '1-1': dict(start=195, limit=1943),      # 1-1 control start -> next level load
    '1-1a': dict(start=195, limit=700),      # first 505 frames of 1-1
    '8-4l': dict(start=17767, limit=17867),  # last 100 frames incl. the axe
    '1-2': dict(start=2085, limit=2442),     # 1-2 -> warp zone
    '4-1': dict(start=3980, limit=6041),     # 4-1 -> 4-2
    '4-2': dict(start=6583, limit=7722),     # 4-2 (warp) -> 8-1
    '8-1': dict(start=7932, limit=10812),    # 8-1 -> 8-2
    '8-4': dict(start=15222, limit=17866),   # 8-4 control -> axe (OperMode=2)
    '8-4e': dict(start=17667, limit=17867),  # last 200 frames incl. the axe frame (17866)
}


def tas():
    return M.tas_pads()


def pos_at(pads, frame):
    """Player 1/256 px position at the end of movie frame `frame-1` (state_at(frame))."""
    h = H.TasHarness(pads)
    h.state_at(frame)
    return h.snapshot()['pos']


# ---------------------------------------------------------------------------
# G2: short-segment exhaustive / beam search
# ---------------------------------------------------------------------------

def g2(depth=60, width=None, alpha=None, start=195, heur=False):
    pads = tas()
    h = H.TasHarness(pads)
    alphabet = alpha if alpha else S.ALPHA_BASIC
    print('alphabet:', [hex(a) for a in alphabet], 'depth', depth, 'width', width)
    base = H.MaxPosAt()
    tas_score = h.eval_segment(start, pads[start:start + depth], base)
    print('TAS segment score (max pos at end of frame %d): %d' % (start + depth, tas_score))
    obj = H.MaxPosAt()
    if heur:
        score = S.heuristic_pos_speed(depth)
    else:
        score = lambda emu: emu.pos()
    res = S.beam(h, start, depth, score=score, score_depth=heur,
                 alphabet=alphabet, width=width if width else 10 ** 6,
                 log=max(1, depth // 10))
    print(res)
    print('found score: %d  (TAS %d)  delta %+d 1/256 px' % (res.score, tas_score, res.score - tas_score))
    # cross-check the found segment with the harness objective
    chk = h.eval_segment(start, res.path, H.MaxPosAt())
    print('harness cross-check of found segment:', chk)
    print('found inputs:', ' '.join('%02x' % p for p in res.path))
    same = res.score >= tas_score
    print('G2 (found >= TAS):', 'PASS' if same else 'FAIL')
    return res, tas_score


# ---------------------------------------------------------------------------
# hill climbing on a segment window
# ---------------------------------------------------------------------------

def hc(level, length=200, iters=500, alphabet=None, seed=1, offsets=None, quiet=False,
       obj_mode='pos', frac=1.0, patience=None):
    pads = tas()
    seg = SEGMENTS[level]
    start = seg['start']
    alphabet = alphabet or S.ALPHA_BASIC
    if offsets:
        start = start + offsets
    window = pads[start:start + length]
    h = H.TasHarness(pads)
    # local objective: reach the position the TAS has at the end of the window, earlier
    if obj_mode == 'pos':
        tgt_frame = start + max(1, int(round(length * frac)))
        target_pos = pos_at(pads, tgt_frame)          # 1/256 px, TAS value
        target_x = target_pos // 256
        obj = H.FirstXReach(target_x)
        print('segment %s: window [%d, %d) len %d, objective first-x-reach x=%d '
              '(TAS reaches x=%d at window frame %d, i.e. movie frame %d)'
              % (level, start, start + length, length, target_x, target_x,
                 tgt_frame - start, tgt_frame))
    elif obj_mode == 'ges3':
        obj = H.FirstPredicate(H.pred_ges(3), name='ges3')
        print('segment %s: window [%d, %d) len %d, objective frames-until-GES3 (pipe entry)'
              % (level, start, start + length, length))
    elif obj_mode == 'axe':
        obj = H.FirstPredicate(H.pred_oper_mode2, name='axe')
        print('segment %s: window [%d, %d) len %d, objective frames-until-OperMode2 (axe)'
              % (level, start, start + length, length))
    else:
        raise SystemExit('unknown objective %r' % obj_mode)
    ev = S.segment_evaluator(h, start, obj)
    base = ev(list(window))
    print('TAS segment score (%s): %s' % (obj.name, base))
    res = S.hill_climb(h, start, window, ev, alphabet=alphabet, iters=iters, seed=seed,
                       minimize=(obj.sign < 0), log=max(1, iters // 10), patience=patience)
    print(res)
    print('improvements:', res.log[:6], '...', res.log[-3:] if len(res.log) > 6 else '')
    newpads = list(pads)
    newpads[start:start + length] = res.pads
    changed = [i for i in range(length) if res.pads[i] != window[i]]
    print('changed frames in window: %d' % len(changed))
    # segment metric + end-to-end movie objective
    print('segment metric: TAS %s -> found %s (lower is better)' % (base, res.score))
    r = H.movie_objective(newpads)
    print('END-TO-END: control_start=%s axe=%s objective=%s (TAS %s)' % (
        r['control_start'], r['axe'], r['objective'], H.TAS_OBJECTIVE))
    out = os.path.join(CACHE, 'cand_%s_%d_%s_s%d.fm2' % (level, length, obj_mode, seed))
    save_movie(newpads, out)
    print('candidate movie:', out)
    return dict(level=level, start=start, length=length, base=base, found=res.score,
                changed=len(changed), end_to_end=r['objective'], path=out)


def save_movie(pads, path):
    """Write `pads` (full movie) as FM2 with the TAS header + a PADS sidecar."""
    mv = M.Movie.load(N.FM2)
    frames = list(mv.frames)
    if len(pads) <= len(frames):
        for i, p in enumerate(pads):
            frames[i] = (frames[i][0], p, frames[i][2])
        out = M.Movie(mv.header, frames[:len(pads)])
    else:
        for i, p in enumerate(pads):
            if i < len(frames):
                frames[i] = (frames[i][0], p, frames[i][2])
            else:
                frames.append((0, p, 0))
        out = M.Movie(mv.header, frames)
    out.write(path)
    out.write_pads(os.path.splitext(path)[0] + '.pads')
    return path


# ---------------------------------------------------------------------------
# G3 verification: full movie objective + Lean RAM diff
# ---------------------------------------------------------------------------

def verify(pads_path, tag='cand', run_lean=True):
    pads = M.read_pads(pads_path)
    print('movie frames:', len(pads))
    r = H.movie_objective(pads)
    print('cynes: control_start=%s axe=%s objective=%s (TAS %d)' % (
        r['control_start'], r['axe'], r['objective'], H.TAS_OBJECTIVE))
    better = r['objective'] is not None and r['objective'] < H.TAS_OBJECTIVE
    print('beats TAS:', better)
    ram_path = os.path.join(CACHE, 'cand_%s_cynes.ram' % tag)
    H.dump_ram(pads, path=ram_path)
    print('cynes RAM dump:', ram_path, os.path.getsize(ram_path), 'bytes')
    if not run_lean:
        return dict(objective=r['objective'], better=better)
    exe = find_lean_exe()
    if exe is None:
        print('Lean exe not found; run `lake build` first')
        return dict(objective=r['objective'], better=better, lean=None)
    lean_ram = os.path.join(CACHE, 'cand_%s_lean.ram' % tag)
    pads_file = os.path.join(CACHE, 'cand_%s.pads' % tag)
    with open(pads_file, 'wb') as f:
        f.write(bytes(pads))
    cmd = [exe, 'replay', N.ROM, pads_file, lean_ram]
    print('running', ' '.join(cmd))
    t0 = __import__('time').time()
    p = subprocess.run(cmd, capture_output=True, text=True)
    print('lean replay: rc=%d %.0fs' % (p.returncode, __import__('time').time() - t0))
    print((p.stdout or '').strip()[-800:])
    if p.returncode != 0:
        print((p.stderr or '')[-2000:])
        return dict(objective=r['objective'], better=better, lean=False)
    a = open(ram_path, 'rb').read()
    b = open(lean_ram, 'rb').read()
    same = a == b
    print('RAM identical (cynes vs Lean, %d frames): %s' % (len(a) // 2048, same))
    if not same:
        n = min(len(a), len(b)) // 2048
        arr_a = np.frombuffer(a[:n * 2048], dtype=np.uint8).reshape(n, 2048)
        arr_b = np.frombuffer(b[:n * 2048], dtype=np.uint8).reshape(n, 2048)
        d = np.nonzero((arr_a != arr_b).any(axis=1))[0]
        print('first differing frame:', d[:5], 'total differing:', len(d))
    return dict(objective=r['objective'], better=better, lean=same, frames=len(pads))


def find_lean_exe():
    cands = [
        os.path.join(N.ROOT, '.lake', 'build', 'bin', 'nesmario.exe'),
        os.path.join(N.ROOT, '.lake', 'build', 'bin', 'nesmario'),
    ]
    for c in cands:
        if os.path.exists(c):
            return c
    return None


# ---------------------------------------------------------------------------

def main(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['g2', 'hc', 'verify'])
    ap.add_argument('level', nargs='?', default='1-1')
    ap.add_argument('--len', type=int, default=200)
    ap.add_argument('--iters', type=int, default=500)
    ap.add_argument('--depth', type=int, default=60)
    ap.add_argument('--width', type=int, default=0)
    ap.add_argument('--offset', type=int, default=0)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--alpha', default='basic')
    ap.add_argument('--tag', default='cand')
    ap.add_argument('--pads', default=None)
    ap.add_argument('--obj', default='pos', choices=['pos', 'ges3', 'axe'])
    ap.add_argument('--frac', type=float, default=1.0)
    ap.add_argument('--no-lean', action='store_true')
    ap.add_argument('--patience', type=int, default=None)
    ap.add_argument('--heur', action='store_true')
    a = ap.parse_args(argv[1:])
    alpha = {'tiny': S.ALPHA_TINY, 'basic': S.ALPHA_BASIC, 'full': S.ALPHA_FULL, 'tas': S.ALPHA_TAS, 'hjkl': S.ALPHA_HJKL}[a.alpha]
    if a.cmd == 'g2':
        g2(depth=a.depth, width=(a.width or None), alpha=alpha, heur=a.heur)
    elif a.cmd == 'hc':
        hc(a.level, length=a.len, iters=a.iters, alphabet=alpha, seed=a.seed,
           offsets=a.offset or None, obj_mode=a.obj, frac=a.frac, patience=a.patience)
    else:
        verify(a.pads or os.path.join(CACHE, 'cand_%s.pads' % a.tag), tag=a.tag,
               run_lean=not a.no_lean)


if __name__ == '__main__':
    main(sys.argv)
