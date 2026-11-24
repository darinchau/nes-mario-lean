'''S5: acceleration / ramp-bound measurements (see notes/48-accel-bound.md).

Commands
  tas      per-leg entrance speeds, per-frame speed-delta audit, position-vs-speed audit
  legs     the ramp-bound leg table (D, v0, T, old bound, TAS frames) and the composed B
  gate     ROM gate for `imposeFriction` delta-relevant inputs (all 4x4 (+carry) combos)
  rand     random-input cynes runs: the speed-delta bound and the position update

State symbols (decompiled.html / .cache/smb.asm):
  Player_X_Speed        $0057   (signed 4.4 fixed point, right = 00..28)
  Player_X_MoveForce    $0705   (velocity fraction, subpixel)
  Player_X_Position     $0086 / Player_PageLoc $006d / SprObject_X_MoveForce $0400
  Player_XSpeedAbsolute $0700   |speed| * 16
  Player_State          $001d, GameEngineSubroutine $000e, OperMode $0770, OperMode_Task $0772

Run:  PYTHONUTF8=1 python tools/bounds_accel.py tas
'''
import json
import os
import sys

import numpy as np

RAM = '.cache/cynes_ram_17868.npy'
PADS = '.cache/pads.bin'
OUT = '.cache/bounds_accel.json'

A_GES = 0x0e
A_OPERMODE = 0x0770
A_OPERMODETASK = 0x0772
A_WORLD = 0x075f
A_LEVEL = 0x075c
A_AREA = 0x0760
A_AREATYPE = 0x074e
A_X = 0x0086
A_PAGE = 0x006d
A_SUB = 0x0400
A_SPEED = 0x0057
A_MF = 0x0705
A_XABS = 0x0700
A_STATE = 0x001d


def spdR(b):
    """Rightward speed magnitude of a speed byte: b if it is in 0..40, else 0."""
    return b if b <= 40 else 0


def pos24(R):
    return (R[:, A_PAGE].astype(np.int64) * 65536 + R[:, A_X].astype(np.int64) * 256
            + R[:, A_SUB].astype(np.int64)) % (1 << 24)


def load():
    return np.load(RAM)


def ctrl_mask(R):
    return (R[:, A_GES] == 8) & (R[:, A_OPERMODE] == 1) & (R[:, A_OPERMODETASK] == 3)


def segments(R, minlen=20):
    c = ctrl_mask(R)
    n = len(c)
    out = []
    i = 0
    while i < n:
        if c[i]:
            j = i
            while j + 1 < n and c[j + 1]:
                j += 1
            if j - i + 1 >= minlen:
                out.append((i, j))
            i = j + 1
        else:
            i += 1
    return out


def cmd_tas():
    R = load()
    n = R.shape[0]
    P = pos24(R)
    spd = R[:, A_SPEED].astype(np.int64)
    sR = np.array([spdR(int(b)) for b in spd], dtype=np.int64)
    lvl = (R[:, A_WORLD].astype(np.int64) * 1000 + R[:, A_LEVEL].astype(np.int64) * 10
           + R[:, A_AREA].astype(np.int64))

    # ---- per-frame speed-delta audit (the acceleration lemma on real RAM) -------------
    d = np.diff(sR)
    bad = np.nonzero(d > 2)[0]
    print('== speed-delta audit (spdR(k+1) - spdR(k) <= 2) ==')
    print('   frames           :', n - 1)
    print('   max delta        :', int(d.max()), 'at frame', int(d.argmax()))
    print('   violations       :', len(bad))
    hist = {int(v): int((d == v).sum()) for v in sorted(set(d.tolist()))}
    print('   delta histogram  :', hist)

    # how often does the ROM actually use the double adder (L+R / skid)?
    pads = np.fromfile(PADS, dtype=np.uint8)
    lr = (pads & 0x03)
    print('   L+R frames       :', int((lr == 3).sum()), ' R frames:', int((lr == 1).sum()),
          ' L frames:', int((lr == 2).sum()), ' none:', int((lr == 0).sum()))
    if (lr == 3).any():
        idx = np.nonzero(lr == 3)[0]
        print('   first L+R frame  :', int(idx[0]), 'deltas there:',
              [int(d[i]) for i in idx[:12] if i < len(d)])

    # ---- position audit: is every advance at most 16 * spdR(next speed)? -------------
    adv = P[1:] - P[:-1]
    pred = 16 * sR[1:]
    ok = adv == pred
    over = np.nonzero(adv > pred)[0]
    print('== position audit (dpos = 16 * spdR(next) ?) ==')
    print('   exact matches    :', int(ok.sum()), '/', len(adv))
    print('   advances > bound :', len(over), 'frames', [int(x) for x in over[:20]])
    print('   max advance      :', int(adv.max()), 'at', int(adv.argmax()),
          ' (640 = 2.5 px/frame)')
    # frames where the position did not move at all (frozen / pipe / climb)
    print('   zero-advance     :', int((adv == 0).sum()))

    # ---- per-leg entrance / exit speeds ---------------------------------------------
    segs = segments(R)
    print('== control segments (>=20 frames) ==')
    print('  %6s %6s %5s  %-12s %6s %6s %6s %6s %8s %8s' % (
        'start', 'end', 'len', 'level', 'v0', 'v1', 'maxv', 'x0', 'dpos_f', 'dpos_had'))
    rows = []
    for (s, e) in segs:
        # speed just before the segment (state after the hand-off frame) and inside it
        v0 = int(spd[s])
        v1 = int(spd[e])
        mx = int(sR[s:e + 1].max())
        x0 = int(P[s] // 256)
        dact = int(P[e] - P[s])
        had = int(16 * sR[s + 1:e + 1].sum())
        print('  %6d %6d %5d  W%d-%d a%-4d %6d %6d %6d %6d %8d %8d' % (
            s, e, e - s + 1,
            int(R[s, A_WORLD]) + 1, int(R[s, A_LEVEL]) + 1, int(R[s, A_AREA]),
            v0, v1, mx, x0, dact, had))
        rows.append(dict(start=int(s), end=int(e), len=int(e - s + 1),
                         level=[int(R[s, A_WORLD]), int(R[s, A_LEVEL]), int(R[s, A_AREA])],
                         v0=v0, v1=v1, vmax=mx, x0=x0, dpos=dact, hadv=had))
    json.dump(dict(segments=rows, maxdelta=int(d.max()), nviol=len(bad)),
              open(OUT, 'w'), indent=1)
    print('wrote', OUT)


def cmd_rand(nruns=5, frames=2000, seed=1):
    """G2b: random inputs, cynes.  Every frame must satisfy the speed-delta bound."""
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from replay import boot
    rng = np.random.default_rng(seed)
    worst = 0
    viol = 0
    zero = 0
    tot = 0
    for r in range(nruns):
        nes = boot()
        prev = nes[A_SPEED]
        mx = 0
        for f in range(frames):
            pad = int(rng.integers(0, 256))
            nes.controller = pad
            nes.step()
            s = nes[A_SPEED]
            d = spdR(s) - spdR(prev)
            tot += 1
            if d > 2:
                viol += 1
                print('   VIOLATION run', r, 'frame', f, 'pad', hex(pad),
                      'speed', prev, '->', s, 'd', d)
            mx = max(mx, d)
            zero += (s == 0)
            prev = s
        worst = max(worst, mx)
        print('run %d: %d frames, max delta %d, ges %d oper %d state %d' % (
            r, frames, mx, nes[A_GES], nes[A_OPERMODE], nes[A_STATE]))
    print('TOTAL frames %d, violations %d, worst delta %d' % (tot, viol, worst))
    return viol == 0


def cmd_gate():
    """G2a: the extracted `imposeFriction` against cynes on the delta-relevant inputs.

    Only (s, fh, carry) and the lrc branch can change the *delta*; the carry is realised by
    choosing mf >= fl (carry set) or mf < fl (carry clear).  For every (s, fh) we run both
    carry cases in both frict branches -> exhaustive over what the lemma claims.
    """
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from physics_gate import run_impose  # noqa: F401  (see note: impl in tools/physics_gate.py)
    raise SystemExit('use tools/physics_gate.py: python tools/physics_gate.py accel')


if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'tas'
    if what == 'tas':
        cmd_tas()
    elif what == 'rand':
        ok = cmd_rand(int(sys.argv[2]) if len(sys.argv) > 2 else 5)
        raise SystemExit(0 if ok else 1)
    else:
        raise SystemExit('unknown command ' + what)
