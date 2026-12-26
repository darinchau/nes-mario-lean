#!/usr/bin/env python3
"""Static + optional dynamic audit of the 8 mode/state JumpEngine dispatch targets
and the remaining `ReducedStepSide` obligations (`highStackAbsXSites`,
`highStackIywSites`, `nonJeIyrSites`).

Usage:
  python tools/route/mode_dispatch_audit.py
  python tools/route/mode_dispatch_audit.py --json .cache/route/mode_dispatch_audit.json
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import static_cfg  # noqa: E402

STORE = set("STA STX STY SAX SHA SHX SHY TAS".split())
RMW = set("ASL LSR ROL ROR INC DEC SLO RLA SRE RRA DCP ISC".split())

MODE_BYTES = {
    0x0770: "OperMode",
    0x0772: "OperMode_Task",
    0x073C: "ScreenRoutineTask",
    0x000E: "GameEngineSubroutine",
    0x001D: "Player_State",
}

EIGHT_DISPATCH_SITES = [
    (0x8215, 4, 0x0770, "OperMode"),
    (0x8234, 4, 0x0772, "OperMode_Task (Title, OperMode=0)"),
    (0x83A3, 5, 0x0772, "OperMode_Task (Victory, OperMode=2)"),
    (0x856A, 15, 0x073C, "ScreenRoutineTask"),
    (0x921B, 3, 0x0772, "OperMode_Task (GameOver, OperMode=3)"),
    (0xAEDF, 4, 0x0772, "OperMode_Task (Game, OperMode=1)"),
    (0xB04C, 13, 0x000E, "GameEngineSubroutine"),
    (0xB34E, 4, 0x001D, "Player_State"),
]

HIGH_STACK_ABSX = [
    0x84CE, 0x84D7, 0x84DB, 0x84FA, 0x8534, 0x8F80, 0x8F87, 0x8F91, 0xB8A2, 0xC9A0,
    0xC9A6, 0xD5A5, 0xD5AA, 0xD83C, 0xDA11, 0xDA16, 0xDA1B, 0xDA21, 0xDAED, 0xDB11,
]

HIGH_STACK_IYW = [
    0x871C, 0x90DC, 0x94F7, 0xB9B5, 0xBD4B, 0xBE35, 0xBEF4, 0xDE20, 0xE007,
]

ZP_DIRECT = {"zpr", "zpw"}
ZP_IDX = {"zxr", "zxw", "zyr", "zyw"}
ABS_DIRECT = {"abr", "abw"}
ABS_IDX = {"axm", "axr", "axw", "aym", "ayr", "ayw"}
IND = {"ixr", "ixw", "iym", "iyr", "iyw"}


def load_decomp_lines() -> dict[int, str]:
    text = (ROOT / "decompiled.html").read_text(encoding="utf-8", errors="replace")
    pat = re.compile(r"^([0-9a-f]{4}):\s+(.+)$")
    tag = re.compile(r"<[^>]+>")
    out: dict[int, str] = {}
    for line in text.splitlines():
        m = pat.match(line)
        if m:
            pc = int(m.group(1), 16)
            out[pc] = tag.sub("", m.group(2)).strip()
    return out


def mirror_hit(addr: int, target: int) -> bool:
    return addr < 0x2000 and (addr & 0x7FF) == target


def load_lean_array_u16(path: Path, defname: str) -> list[int]:
    text = path.read_text(encoding="utf-8")
    block = text.split(f"def {defname} : Array UInt16 := #[", 1)[1].split("]", 1)[0]
    return [int(x, 16) for x in re.findall(r"0x([0-9A-Fa-f]+)", block)]


def load_lean_edges(path: Path) -> list[tuple[int, int]]:
    text = path.read_text(encoding="utf-8")
    block = text.split("def cfgEdges : Array (UInt16 × UInt16) := #[", 1)[1].split("]", 1)[0]
    return [(int(a, 16), int(b, 16)) for a, b in re.findall(r"\(0x([0-9A-Fa-f]+),\s*0x([0-9A-Fa-f]+)\)", block)]


def load_non_irq_pcs() -> list[int]:
    text = (ROOT / "NesMario" / "Static" / "StackShapeData.lean").read_text(encoding="utf-8")
    block = text.split("def shapeTable : Array (UInt16 × UInt8 × UInt8) := #[", 1)[1].split("]", 1)[0]
    entries = re.findall(r"\(\s*0x([0-9A-Fa-f]+)\s*,\s*(\d+)\s*,\s*(\d+)\s*\)", block)
    return sorted({int(pc, 16) for pc, k, _ in entries if int(k) <= 2})


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", type=Path)
    args = ap.parse_args()

    prg, ops = static_cfg.load()
    cfg_data = ROOT / "NesMario" / "Static" / "CfgData.lean"
    cfg_pcs = load_lean_array_u16(cfg_data, "cfgNodes")
    cfg_edges = load_lean_edges(cfg_data)
    decomp = load_decomp_lines()

    def byte(pc: int) -> int:
        return prg[(pc - 0x8000) % 0x8000]

    def word(pc: int) -> int:
        return byte(pc) | (byte((pc + 1) & 0xFFFF) << 8)

    # Reverse predecessor map over cfg edges
    preds: dict[int, list[int]] = defaultdict(list)
    for u, v in cfg_edges:
        preds[v].append(u)

    def fmt_instr(pc: int) -> str:
        mn, mode = ops[byte(pc)]
        if mode in {"imp", "acc"}:
            return f"${pc:04X}: {mn}"
        if mode in {"abr", "abw", "axm", "axr", "axw", "aym", "ayr", "ayw", "ind"}:
            return f"${pc:04X}: {mn} {mode} ${word((pc + 1) & 0xFFFF):04X}"
        return f"${pc:04X}: {mn} {mode} ${byte((pc + 1) & 0xFFFF):02X}"

    def writer_census(targets: dict[int, str], pcs: list[int]) -> dict:
        direct: dict[int, list[dict]] = {t: [] for t in targets}
        indexed: dict[int, list[dict]] = {t: [] for t in targets}
        indirect: list[dict] = []
        for pc in pcs:
            mn, mode = ops[byte(pc)]
            kind = "store" if mn in STORE else "rmw" if (mn in RMW and mode != "acc") else None
            if kind is None:
                continue
            row = {"pc": pc, "mn": mn, "mode": mode, "kind": kind,
                   "decomp": decomp.get(pc, fmt_instr(pc)),
                   "preds": [p for p in sorted(preds.get(pc, []))]}
            if mode in ZP_DIRECT:
                op = byte((pc + 1) & 0xFFFF)
                if op in targets:
                    direct[op].append({**row, "addr": op})
            elif mode in ABS_DIRECT:
                op = word((pc + 1) & 0xFFFF)
                for t in targets:
                    if mirror_hit(op, t):
                        direct[t].append({**row, "addr": op})
            elif mode in ZP_IDX:
                op = byte((pc + 1) & 0xFFFF)
                for t in targets:
                    if t < 0x100:
                        indexed[t].append({**row, "base": op, "index": "X" if mode.startswith("zx") else "Y"})
            elif mode in ABS_IDX:
                base = word((pc + 1) & 0xFFFF)
                for t in targets:
                    if any(mirror_hit((base + i) & 0xFFFF, t) for i in range(256)):
                        indexed[t].append({**row, "base": base, "index": "X" if mode.startswith("ax") else "Y"})
            elif mode in IND:
                indirect.append({**row, "zp": byte((pc + 1) & 0xFFFF)})
        return {"direct": direct, "indexed": indexed, "indirect": indirect}

    non_irq = load_non_irq_pcs()
    print(f"cfgNodes: {len(cfg_pcs)}; nonIrqShapePcs: {len(non_irq)}")

    res_cfg = writer_census(MODE_BYTES, cfg_pcs)
    print("\n=== DIRECT WRITERS (cfgNodes) ===")
    for t, name in MODE_BYTES.items():
        rows = res_cfg["direct"][t]
        print(f"\n${t:04X} ({name}): {len(rows)} direct writers")
        for r in rows:
            pr = ",".join(f"${p:04X}" for p in r["preds"][:5])
            if len(r["preds"]) > 5:
                pr += f",+{len(r['preds'])-5}"
            print(f"  ${r['pc']:04X} {r['mn']} {r['mode']} -> ${r['addr']:04X}  preds=[{pr}]  | {r['decomp']}")

    print("\n=== INDEXED WRITERS (cfgNodes) ===")
    for t, name in MODE_BYTES.items():
        rows = res_cfg["indexed"][t]
        print(f"\n${t:04X} ({name}): {len(rows)} indexed writers")
        for r in rows:
            print(f"  ${r['pc']:04X} {r['mn']} {r['mode']} base=${r['base']:04X},{r['index']}  | {r['decomp']}")

    print(f"\n=== INDIRECT WRITES (cfgNodes): {len(res_cfg['indirect'])} ===")
    for r in res_cfg["indirect"]:
        print(f"  ${r['pc']:04X} {r['mn']} {r['mode']} (${r['zp']:02X})  | {r['decomp']}")

    # Audit nonJeIyrSites
    iyr_sites = [pc for pc in (non_irq or cfg_pcs) if ops[byte(pc)][1] == "iyr" and pc not in (0x8E0D, 0x8E12)]
    print(f"\n=== nonJeIyrSites ({len(iyr_sites)}) ===")
    zp_groups: dict[int, list[int]] = defaultdict(list)
    for pc in iyr_sites:
        zp = byte((pc + 1) & 0xFFFF)
        zp_groups[zp].append(pc)
        print(f"  ${pc:04X} {ops[byte(pc)][0]} (${zp:02X}),y  | {decomp.get(pc, '')}")
    print("\n  Grouped by ZP pointer:")
    for zp, pcs in sorted(zp_groups.items()):
        print(f"    ${zp:02X}/${zp+1:02X}: {len(pcs)} sites -> {[f'${p:04X}' for p in pcs]}")

    # Audit writers to ZP pointers used by highStackIywSites ($00/$01, $06/$07) and nonJeIyrSites
    iyr_zps = set()
    for zp in list(zp_groups.keys()) + [0x00, 0x06]:
        iyr_zps.add(zp)
        iyr_zps.add((zp + 1) & 0xFF)

    print(f"\n=== HIGH-STACK ABS,X ({len(HIGH_STACK_ABSX)}) ===")
    for pc in HIGH_STACK_ABSX:
        base = word((pc + 1) & 0xFFFF)
        max_safe_x = 0x1DC - base
        print(f"  ${pc:04X} {ops[byte(pc)][0]} ${base:04X},X (safe X <= 0x{max_safe_x:02X})  | {decomp.get(pc, '')}")

    print(f"\n=== HIGH-STACK (zp),Y WRITES ({len(HIGH_STACK_IYW)}) ===")
    for pc in HIGH_STACK_IYW:
        zp = byte((pc + 1) & 0xFFFF)
        print(f"  ${pc:04X} {ops[byte(pc)][0]} (${zp:02X}),Y  | {decomp.get(pc, '')}")

    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        out = {
            "mode_writers_cfg": {
                "direct": {f"{k:04X}": v for k, v in res_cfg["direct"].items()},
                "indexed": {f"{k:04X}": v for k, v in res_cfg["indexed"].items()},
                "indirect": res_cfg["indirect"],
            },
            "nonJeIyrSites": [f"{p:04X}" for p in iyr_sites],
            "iyrZpGroups": {f"{k:02X}": [f"{p:04X}" for p in v] for k, v in sorted(zp_groups.items())},
            "highStackAbsX": [f"{p:04X}" for p in HIGH_STACK_ABSX],
            "highStackIyw": [f"{p:04X}" for p in HIGH_STACK_IYW],
        }
        args.json.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
        print(f"\nwrote {args.json}")


if __name__ == "__main__":
    main()
