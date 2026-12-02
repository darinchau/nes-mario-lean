#!/usr/bin/env python3
"""Mutate short windows of a known movie and check route transitions.

This is an empirical robustness probe around real level transitions.  Savestates are
captured at mutation-window starts during one baseline replay; each trial then changes
only a short controller window and follows the movie suffix briefly.  It is not a proof
that all inputs are covered.
"""
import argparse
import json
import random
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from fm2 import parse_fm2  # noqa: E402
from replay import boot  # noqa: E402
from route import census  # noqa: E402
from route.check_movie import key_of, valid  # noqa: E402


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--trials", type=int, default=40)
    ap.add_argument("--radius", type=int, default=100)
    ap.add_argument("--length", type=int, default=300)
    ap.add_argument("--seed", type=int, default=20260324)
    ap.add_argument("--json", type=Path, default=Path(".cache/route/fuzz_movie.json"))
    args = ap.parse_args(argv)
    movie = parse_fm2(args.movie)
    # Find baseline transitions and save states at every possible mutation start.
    nes = boot()
    previous = key_of(nes)
    transition_frames = []
    for frame, (_command, pad) in enumerate(movie):
        nes.controller = pad
        nes.step()
        current = key_of(nes)
        if current != previous:
            transition_frames.append(frame)
            previous = current
    starts = sorted({max(0, f - args.radius) for f in transition_frames})
    states = {}
    nes = boot()
    start_set = set(starts)
    if 0 in start_set:
        states[0] = nes.save()
    for frame, (_command, pad) in enumerate(movie):
        if frame in start_set:
            states[frame] = nes.save()
        nes.controller = pad
        nes.step()
    rng = random.Random(args.seed)
    stats = Counter()
    unknown = []
    invalid = []
    for trial in range(args.trials):
        start = rng.choice(starts)
        end = min(len(movie), start + args.length)
        nes.load(states[start])
        previous = key_of(nes)
        for frame in range(start, end):
            pad = movie[frame][1]
            if frame < start + args.radius * 2:
                # Mix local bit flips with fully random and directional alternatives.
                mode = trial % 4
                if mode == 0:
                    pad ^= 1 << rng.randrange(8)
                elif mode == 1:
                    pad = rng.randrange(256)
                elif mode == 2:
                    pad = rng.choice((0, 1, 1 | 128, 1 | 64, 16, 2, 4, 8))
                else:
                    if rng.random() < .35:
                        pad ^= 1 << rng.randrange(8)
            nes.controller = pad
            nes.step()
            current = key_of(nes)
            stats["frames"] += 1
            if not valid(current):
                stats["invalid"] += 1
                if len(invalid) < 30:
                    invalid.append({"trial": trial, "frame": frame,
                                    "key": list(current)})
            if current != previous:
                kinds = [kind for dest, kind in census.edges(previous)
                         if valid(previous) and dest == current]
                stats["transitions"] += 1
                if not kinds:
                    stats["unknown"] += 1
                    if len(unknown) < 50:
                        unknown.append({"trial": trial, "start": start,
                                        "frame": frame, "from": list(previous),
                                        "to": list(current), "pad": pad})
                previous = current
        stats["trials"] += 1
        if (trial + 1) % 10 == 0:
            print("trials", trial + 1, "frames", stats["frames"],
                  "invalid", stats["invalid"], "unknown", stats["unknown"], flush=True)
    result = {"movie": str(args.movie), "seed": args.seed,
              "baseline_transition_frames": transition_frames,
              "window_starts": starts, "stats": dict(stats),
              "invalid_examples": invalid, "unknown_examples": unknown,
              "note": "Empirical local movie mutations; not a coverage proof."}
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"stats": dict(stats), "unknown_examples": unknown[:3],
                      "invalid_examples": invalid[:3]}, indent=2))
    print("wrote", args.json)


if __name__ == "__main__":
    main()
