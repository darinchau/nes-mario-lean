#!/usr/bin/env python3
"""Measure what page 7 ($0700-$07FF) actually does during the 4:54.032 TAS.

Purpose: the cheap "no-ACE" trick in notes/54 L6 is a rotation band
(r - init) mod 256 in {0,1,2} over all 256 bytes of page 7, justified by the
NMI's `lda #$00; sta $00-$076F` clear loop.  This script checks

  H1  bytes $0770-$07FF are never non-zero at a frame boundary
      (i.e. the NMI sweep really does bound page 7 from above at $076F),
  H2  which rotation deltas page 7 actually takes relative to boot init,
  H3  the max value each byte ever holds (the bound a store predicate needs).

Per byte it reports: distinct values seen, min/max, the set of
(before -> after) transitions across frame-boundary snapshots, and the same
for rotation delta mod 256.

Usage: python tools/noace_page7.py [--every N] [--head K]
"""
import argparse
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import replay  # noqa: E402
from fm2 import parse_fm2  # noqa: E402

PAGE7 = 0x0700


def rd(nes, addr, n):
    return bytes(nes[addr + i] for i in range(n))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--fm2", default=os.path.join(
        os.path.dirname(os.path.abspath(__file__)),
        "..", "happylee_4m54_032_official.fm2"))
    ap.add_argument("--every", type=int, default=1,
                    help="sample every N frames (1 = every frame)")
    ap.add_argument("--head", type=int, default=25,
                    help="how many worst bytes to print")
    a = ap.parse_args()

    frames_in = parse_fm2(a.fm2)
    nes = replay.boot()
    init = rd(nes, PAGE7, 256)

    vals = [set() for _ in range(256)]
    deltas = [collections.Counter() for _ in range(256)]
    trans = [collections.Counter() for _ in range(256)]
    prev = init
    frames = 0
    nonzero_high = collections.Counter()
    high_ever = {}

    for i, (_, m) in enumerate(frames_in):
        nes.controller = m
        nes.step()
        frames += 1
        if frames % a.every:
            continue
        cur = rd(nes, PAGE7, 256)
        for j in range(256):
            v = cur[j]
            vals[j].add(v)
            deltas[j][(v - init[j]) & 0xFF] += 1
            if v != prev[j]:
                trans[j][(prev[j], v)] += 1
            if j >= 0x70 and v:
                nonzero_high[j] += 1
                high_ever[j] = max(high_ever.get(j, 0), v)
        prev = cur

    print(f"frames replayed: {frames} (fm2 says {len(frames_in)}); "
          f"sampled every {a.every}")

    print("\nH1: bytes $0770-$07FF non-zero at a frame boundary?")
    if not nonzero_high:
        print("  confirmed: never non-zero -> NMI sweep bounds page 7 at $076F")
    else:
        for j, c in sorted(nonzero_high.items()):
            print(f"  REFUTED: ${PAGE7+j:04X} non-zero in {c} frames, "
                  f"max ${high_ever[j]:02X}")

    print("\nH2: rotation delta (r-init) mod 256, distinct values per byte")
    band = {0, 1, 2}
    viol = [j for j in range(256) if not set(deltas[j]) <= band]
    print(f"  bytes whose deltas all lie in {{0,1,2}}: {256-len(viol)}/256"
          f"  (violating: {len(viol)})")
    for j in viol[:a.head]:
        ds = sorted(deltas[j])
        print(f"  ${PAGE7+j:04X} init=${init[j]:02X}: {len(ds)} deltas, "
              f"min={min(ds)} max={max(ds)}, top={deltas[j].most_common(4)}")

    print("\nH3: per-byte value range and transition count")
    order = sorted(range(256), key=lambda j: -len(trans[j]))
    for j in order[:a.head]:
        vj = vals[j]
        print(f"  ${PAGE7+j:04X} init=${init[j]:02X} nvals={len(vj):3d} "
              f"min=${min(vj):02X} max=${max(vj):02X} "
              f"ntrans={len(trans[j]):3d} top={trans[j].most_common(3)}")

    mx = max(max(v) if v else 0 for v in vals)
    hist = collections.Counter((max(v) & 0xF0) if v else 0 for v in vals)
    print(f"\nmax value over whole page 7: ${mx:02X}")
    print("high-nibble histogram of per-byte max: "
          + ", ".join(f"${h:02X}:{c}" for h, c in sorted(hist.items())))


if __name__ == "__main__":
    main()
