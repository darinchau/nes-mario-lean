#!/usr/bin/env python3
"""Static census of stores / read-modify-writes that can reach the route bytes.

Walks every node of the dispatch-closed CFG (`static_cfg.build(dispatch_seeds=True)`) and
classifies each store (`STA STX STY SAX SHA SHX SHY TAS`) and memory RMW
(`ASL LSR ROL ROR INC DEC SLO RLA SRE RRA DCP ISC`, non-accumulator) by whether its
effective address can be WorldNumber `$075F`, LevelNumber `$075C`, AreaNumber `$0760`
(the route key) or NumberOfPlayers `$077A`, including the `$0800-$1FFF` mirrors:

  direct    absolute operand is exactly a watched byte (or a mirror of one)
  indexed   `abs,X` / `abs,Y` whose window base..base+255 contains a watched byte
  indirect  `(zp),Y` / `(zp,X)`: address is a RAM pointer, not determined statically
  safe      zero-page modes, or an absolute window that misses every watched byte

The `direct` list is a complete static fact. `indexed` and `indirect` sites need a run-time
index / pointer bound; `tools/pc_audit.py` with `AUDIT_WATCH=1` reports which pcs actually
changed a watched byte on a movie.

Usage: python tools/route/store_census.py [--json PATH]
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import static_cfg  # noqa: E402

STORE = set("STA STX STY SAX SHA SHX SHY TAS".split())
RMW = set("ASL LSR ROL ROR INC DEC SLO RLA SRE RRA DCP ISC".split())
WATCH = {0x75C: "LevelNumber", 0x75F: "WorldNumber", 0x760: "AreaNumber", 0x77A: "NumberOfPlayers"}
STACK_PAGE = {a: f"stack ${0x100 + (a & 0xFF):04X}" for a in range(0x100, 0x200)}
ABS = {"abr", "abw"}
ABS_IDX = {"axm", "axr", "axw", "aym", "ayr", "ayw"}
ZP = {"zpr", "zpw", "zxr", "zxw", "zyr", "zyw"}
IND = {"ixr", "ixw", "iym", "iyr", "iyw"}


def watched(addr: int, watch: dict = WATCH) -> int | None:
    if addr < 0x2000 and (addr & 0x7FF) in watch:
        return addr & 0x7FF
    return None


def census(watch: dict = WATCH) -> dict:
    prg, ops = static_cfg.load()
    cfg = static_cfg.build(dispatch_seeds=True)

    def byte(pc: int) -> int:
        return prg[(pc - 0x8000) % 0x8000]

    def word(pc: int) -> int:
        return byte(pc) | (byte((pc + 1) & 0xFFFF) << 8)

    rows: dict[str, list[dict]] = {"direct": [], "indexed": [], "indirect": []}
    totals = {"store": 0, "rmw": 0, "safe": 0}
    for pc in cfg["nodes"]:
        mn, mode = ops[byte(pc)]
        kind = "store" if mn in STORE else "rmw" if (mn in RMW and mode != "acc") else None
        if kind is None:
            continue
        totals[kind] += 1
        row = {"pc": pc, "mn": mn, "mode": mode, "kind": kind}
        if mode in ABS:
            hit = watched(word((pc + 1) & 0xFFFF), watch)
            if hit is not None:
                rows["direct"].append({**row, "addr": hit, "name": watch[hit]})
                continue
        elif mode in ABS_IDX:
            base = word((pc + 1) & 0xFFFF)
            hits = sorted({h for i in range(256) if (h := watched((base + i) & 0xFFFF, watch)) is not None})
            if hits:
                rows["indexed"].append({**row, "base": base, "addrs": hits,
                                        "index": "X" if mode.startswith("ax") else "Y"})
                continue
        elif mode in IND:
            rows["indirect"].append({**row, "zp": byte((pc + 1) & 0xFFFF)})
            continue
        elif mode not in ZP:
            raise SystemExit(f"unclassified store/RMW mode {mode} at ${pc:04X}")
        totals["safe"] += 1
    return {"nodes": len(cfg["nodes"]), "totals": totals, **rows}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", type=Path)
    ap.add_argument("--stack", action="store_true", help="census writes reaching page 1 instead")
    args = ap.parse_args()
    r = census(STACK_PAGE if args.stack else WATCH)
    if args.json:
        args.json.write_text(json.dumps(r, indent=2) + "\n")
    t = r["totals"]
    print(f"CFG nodes: {r['nodes']}; stores: {t['store']}; RMWs: {t['rmw']}; safe: {t['safe']}")
    print(f"direct: {len(r['direct'])}; indexed: {len(r['indexed'])}; indirect: {len(r['indirect'])}")
    for x in r["direct"]:
        print(f"  direct   ${x['pc']:04X} {x['mn']} {x['mode']} -> ${x['addr']:04X} {x['name']}")
    for x in r["indexed"]:
        a = x["addrs"]
        addrs = ",".join(f"${v:04X}" for v in a) if len(a) <= 6 else f"${a[0]:04X}-${a[-1]:04X} ({len(a)})"
        print(f"  indexed  ${x['pc']:04X} {x['mn']} ${x['base']:04X},{x['index']} reaches {addrs}")
    for x in r["indirect"]:
        print(f"  indirect ${x['pc']:04X} {x['mn']} {x['mode']} (${x['zp']:02X})")


if __name__ == "__main__":
    main()
