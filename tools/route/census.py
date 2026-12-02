#!/usr/bin/env python3
"""Enumerate candidate SMB area routes from the ROM's progression data.

This is deliberately a *candidate* census, not a proof of route coverage.  A key is
(WorldNumber, LevelNumber, AreaNumber), all zero-based.  Normal flagpole progression
increments LevelNumber and AreaNumber; an area pipe increments AreaNumber without
incrementing LevelNumber; a warp pipe sets the destination world and resets level/area
to zero (decompiled.html, PlayerEndLevel/NextArea and HandlePipeEntry).

The graph is finite and is useful for finding missing route cases and for supplying
future Lean data.  It is not yet an over-approximation of arbitrary machine runs:
RAM invariants, invalid table indices, alternate area pointers, and no-ACE must be
proved before its paths can be used as a global lower-bound coverage theorem.
"""

import argparse
import json
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import bounds_level as L  # noqa: E402

# $87f2: $04,$03,$02,$00, $24,$05,$24,$00, $08,$07,$06,$00.
# $24 is a blank/non-pipe placeholder, not world 36.
WARP_ZONE_NUMBERS = (4, 3, 2, 0, 0x24, 5, 0x24, 0, 8, 7, 6, 0)


def world_sizes():
    offsets = L.world_addr_offsets()
    return [offsets[i + 1] - offsets[i] for i in range(7)] + [36 - offsets[7]]


def key_ptr(key):
    world, _level, area = key
    return L.find_area_pointer(world, area)


def warp_control(key, ptr=None):
    """Return the control byte selected by ScrollLockObject_Warp ($96f2)."""
    world, _level, _area = key
    if world == 0:
        return 4
    if ptr is None:
        ptr = key_ptr(key)
    # $96fa: DEY; only AreaType = 1 (ground) selects the last table.
    if L.area_type(ptr) == 1:
        return 6
    return 5


def warp_destinations(key, ptr=None):
    """Return `(choice, destination)` pairs, retaining blank-pipe positions."""
    control = warp_control(key, ptr)
    base = (control & 3) * 4
    return [(choice, w - 1)
            for choice, w in enumerate(WARP_ZONE_NUMBERS[base:base + 3])
            if 1 <= w <= 8]


def has_warp_object_ptr(ptr):
    """Whether an area stream contains the warp scroll-lock object."""
    try:
        objs = L.decode_area(L.area_data_addr(ptr))
    except (IndexError, ValueError):
        return False
    return any(o.name == "ScrollLockObject_Warp" for o in objs)


def warp_ptrs(key):
    """Possible warp-room pointers associated with this key.

    ParseRow0e ($c231) can replace AreaPointer before the warp pipe is entered.  In
    particular, 4-2 has a $2f warp-room override; using only the base $41 pointer
    would incorrectly omit the TAS's 8-1 destination.
    """
    world, _level, _area = key
    ptr = key_ptr(key)
    out = [ptr] if has_warp_object_ptr(ptr) else []
    for w, dest, _page, _off in L.row0e_overrides(ptr):
        if w == world and has_warp_object_ptr(dest) and dest not in out:
            out.append(dest)
    return out


def edges(key):
    """Yield (destination, kind) candidate edges for a valid table key."""
    world, level, area = key
    size = world_sizes()[world]
    if level < 3 and area + 1 < size:
        # NextArea ($b315): both counters advance after an ordinary flagpole.
        yield (world, level + 1, area + 1), "flagpole"
    if area + 1 < size:
        # Pipe-driven NextArea: area advances while LevelNumber is unchanged.
        yield (world, level, area + 1), "pipe"
    if level == 3 and world < 7:
        # PlayerEndWorld ($8461): castle completion resets level/area.
        yield (world + 1, 0, 0), "world"
    for ptr in warp_ptrs(key):
        for choice, destination in warp_destinations(key, ptr):
            yield (destination, 0, 0), "warp-%s" % ("LMR"[choice])


def route_map(key):
    """Return explicit outgoing edges, or None for an absent/invalid source key."""
    if key not in all_keys():
        return None
    return list(edges(key))


def route_transition(before, after):
    """Return an edge kind only when the exact destination is present."""
    entries = route_map(before)
    if entries is None:
        return None
    return next((kind for dest, kind in entries if dest == after), None)


def all_keys():
    return [(w, level, area)
            for w, size in enumerate(world_sizes())
            for level in range(4)
            for area in range(size)]


def enumerate_paths(start=(0, 0, 0), goal=(7, 3, 3), max_depth=40,
                    max_paths=1000000):
    """Enumerate simple paths, retaining every edge kind in the result."""
    paths = []
    truncated = False

    def visit(key, keys, kinds):
        nonlocal truncated
        if truncated:
            return
        if key == goal:
            paths.append((list(keys), list(kinds)))
            if len(paths) >= max_paths:
                truncated = True
            return
        if len(keys) >= max_depth:
            return
        for dest, kind in edges(key):
            if dest in keys:
                continue  # simple-path census; loops are a separate proof obligation
            keys.append(dest)
            kinds.append(kind)
            visit(dest, keys, kinds)
            keys.pop()
            kinds.pop()

    visit(start, [start], [])
    return paths, truncated


def fmt_key(key):
    return "%d-%d/a%d" % (key[0] + 1, key[1] + 1, key[2])


def reference_path():
    """The area-key projection of the HappyLee route (notes/40)."""
    return [(0, 0, 0), (0, 1, 1), (0, 1, 2), (3, 0, 0),
            (3, 1, 1), (3, 1, 2), (7, 0, 0), (7, 1, 1),
            (7, 2, 2), (7, 3, 3)]


def reference_path_ok():
    keys = reference_path()
    return all(route_transition(cur, nxt) is not None
               for cur, nxt in zip(keys, keys[1:]))


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--max-depth", type=int, default=40)
    ap.add_argument("--max-paths", type=int, default=1000000)
    ap.add_argument("--json", type=Path, help="write complete census as JSON")
    args = ap.parse_args(argv)

    paths, truncated = enumerate_paths(max_depth=args.max_depth, max_paths=args.max_paths)
    kinds = Counter(k for _keys, ks in paths for k in ks)
    print("world sizes:", world_sizes())
    print("candidate keys:", len(all_keys()))
    print("reference path included:", reference_path_ok())
    assert route_transition((0, 1, 1), (4, 0, 0)) is None, \
        "1-2 must not acquire a fabricated 5-1 transition"
    print("missing transition is None: 1-2 -> 5-1")
    print("simple paths to 8-4:", len(paths), "(truncated=%s)" % truncated)
    print("edge uses:", dict(sorted(kinds.items())))
    if paths:
        shortest = min(len(ks) for _keys, ks in paths)
        print("fewest transitions:", shortest)
        print("paths with fewest transitions:")
        for keys, kinds in paths:
            if len(kinds) == shortest:
                print("  ", " -> ".join(fmt_key(k) for k in keys))
                print("   ", " ".join(kinds))
    if args.json:
        payload = {
            "status": "candidate only; not machine coverage",
            "world_sizes": world_sizes(),
            "start": [0, 0, 0],
            "goal": [7, 3, 3],
            "paths": [{"keys": [list(k) for k in keys], "edges": kinds}
                      for keys, kinds in paths],
            "truncated": truncated,
        }
        args.json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        print("wrote", args.json)


if __name__ == "__main__":
    main()
