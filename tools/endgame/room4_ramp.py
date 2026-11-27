#!/usr/bin/env python3
"""Room-4 ramp DP, replicated bit-for-bit from `NesMario/Endgame/Room4WaterStep.lean`.

This is the Python cross-check for the machine-checked `NesMario/Endgame/Room4Ramp.lean`:
it computes, over the same 512-element canonical input alphabet, the largest possible
`Σ $57` after `n` frames starting from `entry`, together with an attaining input sequence.

Run from the repo root:  PYTHONUTF8=1 python tools/endgame/room4_ramp.py
"""

from itertools import product

# ---------------------------------------------------------------- bit helpers

def u8(x):
    return x & 0xFF

def u16(x):
    return x & 0xFFFF

def hi(w):
    return (w >> 8) & 0xFF

def frac(w):
    return w & 0xFF

def msb8(b):
    return (b >> 7) & 1

def msbw(w):
    return (w >> 15) & 1

def abs8(b):
    """`abs8 b = if b.msb then -b else b` (BitVec 8)."""
    return u8(256 - b) if msb8(b) else b

# ---------------------------------------------------------------- the model

# (sf, abs, face, dir, running);  entry = ⟨0, 0, 1, 0, 0⟩
ENTRY = (0, 0, 1, 0, 0)

def update(a, u):
    """`Room4WaterStep.update`, transcribed."""
    sf, ab, face, dir_, run = a
    pad, coll, ground, suppress, arrest, idle = u
    if idle:
        return a
    single = 208 if (run != 0 or ab >= 33) else 152
    adder = single if face == dir_ else 2 * single
    raw = pad & 3
    lr = 0 if suppress else raw
    skid = (pad & 127) != 0 and raw != dir_ and ab < 11
    old = 0 if skid else sf
    f = lr if lr != 0 else face
    d = face if skid else dir_
    mask = lr & coll
    impose = ground or lr != 0
    right = (mask & 1) != 0 or (mask == 0 and msbw(old) == 1)
    if (not impose) or (mask == 0 and hi(old) == 0):
        moved = old
    else:
        w = u16(old + adder) if right else u16(old - adder)
        cap = 16 if ground else 24
        if right:
            s = hi(w) if msb8(u8(hi(w) - cap)) else cap
        else:
            s = u8(256 - cap) if msb8(u8(hi(w) + cap)) else hi(w)
        moved = u16((s << 8) | frac(w))
    speed = hi(moved)
    ab2 = abs8(speed) if impose else ab
    if speed == 0:
        dir2 = d
    else:
        dir2 = 2 if msb8(speed) else 1
    if ab >= 28:
        run2 = ab
    elif (pad & 127) != 0 and raw == dir_:
        run2 = 0
    else:
        run2 = run
    sf2 = frac(moved) if arrest else moved        # (0 : B) ++ frac moved
    return (sf2, ab2, f, dir2, run2)

def cost(a, u):
    """`Room4Ramp.cost a u = (v (update a u)).toNat / 256`."""
    sf = update(a, u)[0]
    return 0 if msbw(sf) else sf >> 8

def canon_inputs():
    """The 512 canonical inputs: pad 0..7 (two pad bits + the "low bits set" flag),
    collision mask 0..3, and the four flags."""
    return [(pad, coll, g, s, r, i)
            for pad in range(8) for coll in range(4)
            for g in (False, True) for s in (False, True)
            for r in (False, True) for i in (False, True)]

# ---------------------------------------------------------------- the DP

def run(n_max):
    """Layer DP keeping, per reachable state, the best `Σ $57` and its provenance."""
    inputs = canon_inputs()
    cur = {ENTRY: (0, None, None)}          # state -> (sum, previous state, pad tuple)
    layers = [{ENTRY: (0, None, None)}]
    maxes = [0]
    for _ in range(n_max):
        nxt = {}
        for st, (s, _, _) in cur.items():
            for u in inputs:
                b = update(st, u)
                val = s + cost(st, u)
                old = nxt.get(b)
                if old is None or val > old[0]:
                    nxt[b] = (val, st, u)
        layers.append(nxt)
        cur = nxt
        maxes.append(max(v[0] for v in cur.values()))
    return layers, maxes

def witness(layers, n):
    """Walk back the provenance chain for the best state at layer `n`."""
    st = max(layers[n], key=lambda k: layers[n][k][0])
    pads = []
    for k in range(n, 0, -1):
        _, prev, u = layers[k][st]
        pads.append(u)
        st = prev
    return list(reversed(pads)), max(layers[n].values(), key=lambda v: v[0])[0]

def main():
    layers, maxes = run(42)
    print("n  max(Σ $57)  #states  max(hi)")
    for n, m in enumerate(maxes):
        print(f"{n:3d} {m:8d} {len(layers[n]):8d} {max(hi(s[0]) for s in layers[n]):6d}"
              f"{'' if n not in (30, 42) else '   <-- ' + ('ramp_30' if n == 30 else 'ramp_42')}")
    pads30, m30 = witness(layers, 30)
    print()
    print("attaining 30-frame sequence (pad, collision, ground, suppress, arrest, idle):")
    for p in pads30:
        print("  ", p)
    # replay to confirm
    st, s = ENTRY, 0
    for u in pads30:
        s += cost(st, u)
        st = update(st, u)
    print(f"replayed Σ $57 = {s} (layer max {m30}), final state {st}")

if __name__ == "__main__":
    main()
