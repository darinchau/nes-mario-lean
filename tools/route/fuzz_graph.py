#!/usr/bin/env python3
"""Fuzz fixed-ROM boot runs against the candidate route graph.

This is an empirical falsification tool, not a Lean coverage proof.  It boots the
actual SMB ROM through the repository's deterministic cynes recipe, supplies varied
controller streams, and checks RAM (WorldNumber, LevelNumber, AreaNumber) at every
frame.  Invalid keys and changed-key transitions absent from census.edges are reported
with enough state to reproduce and classify them.
"""
import argparse
import json
import random
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import cynes  # noqa: E402
from replay import ROM, boot  # noqa: E402
from route import census  # noqa: E402


def key_of(nes):
    return (int(nes[0x75F]), int(nes[0x75C]), int(nes[0x760]))


def valid(key):
    w, level, area = key
    return w < 8 and level < 4 and area < census.world_sizes()[w]


def pad_for(rng, frame, mode):
    # cynes bits: A=128 B=64 Select=32 Start=16 Up=8 Down=4 Left=2 Right=1.
    if frame < 90:
        return 0
    if frame < 150:
        return 16 if frame % 12 == 0 else 0
    if mode == 0:
        pad = 1 if rng.random() < .78 else 0
        if rng.random() < .22:
            pad |= 128
        if rng.random() < .15:
            pad |= 64
        if rng.random() < .025:
            pad |= 16
        if rng.random() < .04:
            pad |= rng.choice((8, 4, 2))
        return pad
    if mode == 1:
        return rng.randrange(256)
    if mode == 2:
        return (1 | 128 | 64) if rng.random() < .8 else rng.randrange(256)
    return rng.choice((0, 0, 0, 1, 1 | 128, 1 | 64, 16, 2, 4, 8))


def state_info(nes):
    st = bytes(nes.save())
    pc = st[6] | (st[7] << 8) if len(st) >= 8 else None
    return {
        "key": list(key_of(nes)),
        "pc": pc,
        "oper_mode": int(nes[0x770]),
        "oper_task": int(nes[0x772]),
        "game_engine": int(nes[0x0E]),
        "area_pointer": int(nes[0x0750]),
        "area_type": int(nes[0x074E]),
        "player_state": int(nes[0x001D]),
    }


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--runs", type=int, default=100)
    ap.add_argument("--frames", type=int, default=600)
    ap.add_argument("--seed", type=int, default=20260324)
    ap.add_argument("--json", type=Path, default=Path(".cache/route/fuzz_graph.json"))
    args = ap.parse_args(argv)
    rng = random.Random(args.seed)
    stats = Counter()
    keys = Counter()
    transitions = Counter()
    invalid_examples = []
    unknown_examples = []
    for run in range(args.runs):
        nes = boot()
        previous = key_of(nes)
        mode = run % 4
        for frame in range(args.frames):
            pad = pad_for(rng, frame, mode)
            nes.controller = pad
            nes.step()
            current = key_of(nes)
            keys[current] += 1
            stats["frames"] += 1
            if not valid(current):
                stats["invalid_frames"] += 1
                if len(invalid_examples) < 40:
                    invalid_examples.append({"run": run, "frame": frame,
                                             "pad": pad, **state_info(nes)})
            if current != previous:
                transitions[(previous, current)] += 1
                edge_kinds = [kind for dest, kind in census.edges(previous)
                              if valid(previous) and dest == current]
                if not edge_kinds:
                    stats["unknown_transitions"] += 1
                    if len(unknown_examples) < 80:
                        unknown_examples.append({"run": run, "frame": frame,
                                                 "previous": list(previous),
                                                 "pad": pad, **state_info(nes)})
                else:
                    stats["known_transitions"] += 1
                previous = current
        stats["runs"] += 1
        if (run + 1) % 10 == 0:
            print("runs", run + 1, "frames", stats["frames"],
                  "invalid", stats["invalid_frames"],
                  "unknown", stats["unknown_transitions"], flush=True)
    payload = {
        "rom": str(Path(ROM).resolve()),
        "seed": args.seed,
        "runs": args.runs,
        "frames_per_run": args.frames,
        "stats": dict(stats),
        "unique_keys": len(keys),
        "top_keys": [[list(k), n] for k, n in keys.most_common(30)],
        "invalid_examples": invalid_examples,
        "unknown_examples": unknown_examples,
        "note": "Empirical fixed-ROM boot fuzzing; not a proof of reachability or coverage.",
    }
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: payload[k] for k in
                      ("stats", "unique_keys", "top_keys")}, indent=2))
    print("wrote", args.json)
    if invalid_examples:
        print("first invalid:", invalid_examples[0])
    if unknown_examples:
        print("first unknown:", unknown_examples[0])


if __name__ == "__main__":
    main()
