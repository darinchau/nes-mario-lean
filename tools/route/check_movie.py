#!/usr/bin/env python3
"""Check an FM2's RAM route projection against the ROM candidate graph."""
import argparse
import json
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from fm2 import parse_fm2  # noqa: E402
from replay import boot  # noqa: E402
from route import census  # noqa: E402


def key_of(nes):
    return (int(nes[0x75F]), int(nes[0x75C]), int(nes[0x760]))


def valid(key):
    w, level, area = key
    return w < 8 and level < 4 and area < census.world_sizes()[w]


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("movie", type=Path)
    ap.add_argument("--json", type=Path, default=Path(".cache/route/movie_graph.json"))
    args = ap.parse_args(argv)
    nes = boot()
    previous = key_of(nes)
    compressed = [previous]
    transitions = []
    invalid = []
    unknown = []
    counts = Counter()
    for frame, (command, pad) in enumerate(parse_fm2(args.movie)):
        # The repository replay recipe already performs the FM2 reset during boot.
        nes.controller = pad
        nes.step()
        current = key_of(nes)
        if not valid(current):
            invalid.append({"frame": frame, "key": list(current)})
        if current != previous:
            kinds = [kind for dest, kind in census.edges(previous)
                     if valid(previous) and dest == current]
            row = {"frame": frame, "from": list(previous), "to": list(current),
                   "kinds": kinds, "pad": pad}
            transitions.append(row)
            compressed.append(current)
            if not kinds:
                unknown.append(row)
            previous = current
        counts["frames"] += 1
    result = {
        "movie": str(args.movie),
        "stats": dict(counts),
        "compressed_keys": [list(k) for k in compressed],
        "transitions": transitions,
        "invalid": invalid,
        "unknown": unknown,
        "reference_path": [list(k) for k in census.reference_path()],
        "matches_reference": compressed == census.reference_path(),
    }
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: result[k] for k in
                      ("stats", "compressed_keys", "invalid", "unknown",
                       "matches_reference")}, indent=2))
    print("wrote", args.json)


if __name__ == "__main__":
    main()
