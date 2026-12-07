#!/usr/bin/env python3
"""Build a conservative direct-control-flow graph from the embedded SMB ROM.

This is an external census/generator, not a proof of machine reachability. Direct
branches, JSR return fallthrough, and both BRK vectors are over-approximated.
Indirect JMP, RTS/RTI, JAM, and out-of-ROM successors are recorded as unresolved.
The generated Lean certificate must separately establish its intended coverage.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ROM = ROOT / "super-mario.nes"
CPU = ROOT / "NesMario" / "Cpu.lean"

LINEAR = set("""AAL ADC ALR ANC AND ANE ARR ASL BIT CLC CLD CLI CLV CMP CPX CPY DCP DEC DEX DEY EOR INC INX INY ISC LAR LAS LAX LDA LDX LDY LSR LXA NOP ORA PHA PHP PLA PLP RAL RAR RLA ROL ROR RRA SAX SBC SBX SEC SED SEI SHA SHX SHY SLO SRE STA STX STY TAS TAX TAY TSX TXA TXS TYA USB""".split())
BRANCH = set("BCC BCS BEQ BMI BNE BPL BVC BVS".split())
JUMP_ENGINE = 0x8E04


def load() -> tuple[bytes, list[tuple[str, str]]]:
    raw = ROM.read_bytes()
    if len(raw) != 16 + 32768 + 8192:
        raise SystemExit(f"unexpected ROM size {len(raw)}")
    prg = raw[16:16 + 32768]
    text = CPU.read_text(encoding="utf-8")
    block = text.split("def opTable : Array (Mn × Mode) := #[", 1)[1]
    block = block.split("]", 1)[0]
    ops = re.findall(r"\(\.([A-Z]+), \.([a-z]+)\)", block)
    if len(ops) != 256:
        raise SystemExit(f"decoded {len(ops)} opcodes, expected 256")
    return prg, ops


def length(mode: str) -> int:
    if mode in {"imp", "acc"}:
        return 1
    if mode in {"abr", "abw", "axm", "axr", "axw", "aym", "ayr", "ayw", "ind"}:
        return 3
    return 2


def signed(x: int) -> int:
    return x - 256 if x & 0x80 else x


def build(dispatch_seeds: bool = False) -> dict:
    prg, ops = load()
    def byte(pc: int) -> int:
        return prg[(pc - 0x8000) % 0x8000]
    def word(pc: int) -> int:
        return byte(pc) | (byte((pc + 1) & 0xFFFF) << 8)
    reset = word(0xFFFC)
    # Hardware entry points only. Area-data pointers are data, not code addresses.
    # BRK/NMI vector targets are included by the BRK successor rule below.
    seed_set = {reset, word(0xFFFA), word(0xFFFE)}
    dispatch: list[int] = []
    if dispatch_seeds:
        # The 247 intended `JumpEngine` targets (exact `.dd2` lengths at 18 sites).
        # These are the only successors of `$8E16: jmp ($0006)` when every dispatch
        # index is in range; they are seeded so the graph is closed under dispatch.
        import sys
        sys.path.insert(0, str(ROOT / "tools"))
        import jumpengine_tables as je
        jprg, _ = je.load_rom()
        for site in je.sites():
            for a in range(je.table_length(jprg, site)):
                dispatch.append(je.target_at(jprg, site, a))
        seed_set |= set(dispatch)
    seeds = sorted(seed_set)
    queue = list(seeds)
    seen = set(seeds)
    edges: set[tuple[int, int]] = set()
    exits: set[tuple[int, int]] = set()
    out: dict[int, list[int]] = {}
    unresolved: dict[int, list[str]] = {}
    terminal: dict[int, str] = {}
    while queue:
        pc = queue.pop()
        if pc < 0x8000:
            unresolved.setdefault(pc, []).append("outside ROM")
            continue
        op = byte(pc)
        mn, mode = ops[op]
        n = (pc + length(mode)) & 0xFFFF
        succ: list[int] = []
        reasons: list[str] = []
        if mn in BRANCH:
            succ = [n, (n + signed(byte((pc + 1) & 0xFFFF))) & 0xFFFF]
        elif mn == "JSR":
            # Both the call target and possible return site are conservative,
            # except for `jsr JumpEngine` ($8E04): JumpEngine pops the return
            # address to locate its table, so pc+3 is table data, never a return.
            tgt = word((pc + 1) & 0xFFFF)
            succ = [tgt] if tgt == JUMP_ENGINE else [tgt, n]
        elif mn == "JMP":
            if mode == "ind":
                reasons.append("indirect JMP")
            else:
                succ = [word((pc + 1) & 0xFFFF)]
        elif mn == "BRK":
            succ = [word(0xFFFA), word(0xFFFE)]
        elif mn in {"RTS", "RTI"}:
            reasons.append(mn)
        elif mn == "JAM":
            terminal[pc] = mn
            # The CPU model advances pc past JAM before freezing, so the frozen pc
            # must be a node (`linearCfgSafe`), although JAM has no static edge.
            if n >= 0x8000 and n not in seen:
                seen.add(n)
                queue.append(n)
        else:
            succ = [n]
        if reasons:
            unresolved.setdefault(pc, []).extend(reasons)
        out[pc] = succ
        for dst in succ:
            if dst < 0x8000:
                exits.add((pc, dst))
                unresolved.setdefault(pc, []).append(f"outside ROM -> ${dst:04X}")
            else:
                edges.add((pc, dst))
                if dst not in seen:
                    seen.add(dst)
                    queue.append(dst)
    return {
        "rom_sha256": hashlib.sha256(ROM.read_bytes()).hexdigest(),
        "reset_vector": reset,
        "seeds": seeds,
        "dispatch_targets": sorted(set(dispatch)),
        "dispatch_entries": len(dispatch),
        "nodes": sorted(seen),
        "edges": sorted(edges),
        "exits": sorted(exits),
        "out": {f"{pc:04X}": out[pc] for pc in sorted(out)},
        "unresolved": {f"{pc:04X}": sorted(set(v)) for pc, v in sorted(unresolved.items())},
        "terminal": {f"{pc:04X}": terminal[pc] for pc in sorted(terminal)},
        "opcode_count": len({(byte(pc), ops[byte(pc)][0], ops[byte(pc)][1]) for pc in seen}),
    }


def emit_lean(result: dict, path: Path) -> None:
    def nums(values: list[int], per_line: int = 8) -> str:
        chunks = []
        for i in range(0, len(values), per_line):
            chunks.append("  " + ", ".join(f"0x{x:04X}" for x in values[i:i + per_line]))
        return ",\n".join(chunks)
    def pairs(values: list[tuple[int, int]]) -> str:
        return ",\n".join(f"  (0x{a:04X}, 0x{b:04X})" for a, b in values)
    out_items = [(int(pc, 16), vals) for pc, vals in result["out"].items()]
    out_lines = []
    for pc, vals in out_items:
        out_lines.append(f"  (0x{pc:04X}, [{', '.join(f'0x{x:04X}' for x in vals)}])")
    out_text = ",\n".join(out_lines)
    prg = ROM.read_bytes()[16:16 + 32768]
    prg_lines = []
    for i in range(0, len(prg), 16):
        prg_lines.append("  " + ", ".join(f"0x{x:02X}" for x in prg[i:i + 16]))
    prg_text = ",\n".join(prg_lines)
    text = f'''/-
  Generated by tools/route/static_cfg.py; do not edit.
  ROM SHA-256: {result["rom_sha256"]}
  Direct-control CFG: {len(result["nodes"])} nodes, {len(result["edges"])} ROM edges,
  {len(result["exits"])} exits. Seeds: hardware vectors plus {len(result["dispatch_targets"])} distinct
  JumpEngine targets ({result["dispatch_entries"]} intended entries); `jsr JumpEngine` has no
  return edge. RTS/RTI/`jmp ($0006)` successors are deliberately unresolved.
-/
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
namespace NesMario.Static

/-- Direct byte-array form used only by the static analyzer; pinned to the ROM hash above. -/
def cfgPrg : ByteArray := ByteArray.mk #[\n{prg_text}\n]

def cfgSeeds : Array UInt16 := #[\n{nums(result["seeds"])}\n]

def cfgNodes : Array UInt16 := #[\n{nums(result["nodes"])}\n]

def cfgEdges : Array (UInt16 × UInt16) := #[\n{pairs(result["edges"])}\n]

def cfgExits : Array (UInt16 × UInt16) := #[\n{pairs(result["exits"])}\n]

def cfgOut : Array (UInt16 × List UInt16) := #[\n{out_text}\n]

def cfgUnresolved : Array UInt16 := #[\n{nums([int(pc, 16) for pc in result["unresolved"]])}\n]

def cfgTerminal : Array UInt16 := #[\n{nums([int(pc, 16) for pc in result["terminal"]])}\n]

end NesMario.Static
'''
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", type=Path)
    ap.add_argument("--emit", type=Path, help="write generated Lean CFG data")
    ap.add_argument("--dispatch-seeds", action="store_true",
                    help="also seed the 247 intended JumpEngine targets")
    args = ap.parse_args()
    result = build(args.dispatch_seeds)
    if args.emit:
        emit_lean(result, args.emit)
    if args.json:
        args.json.write_text(json.dumps(result, indent=2) + "\n")
    print(f"ROM sha256: {result['rom_sha256']}")
    print(f"reset vector: ${result['reset_vector']:04X}")
    print(f"seeds: {len(result['seeds'])}; nodes: {len(result['nodes'])}; edges: {len(result['edges'])}; exits: {len(result['exits'])}")
    print(f"dispatch entries: {result['dispatch_entries']}; distinct targets: {len(result['dispatch_targets'])}")
    print(f"unresolved PCs: {len(result['unresolved'])}; terminal PCs: {len(result['terminal'])}")
    print("unresolved:")
    for pc, reasons in result["unresolved"].items():
        print(f"  ${pc}: {', '.join(reasons)}")


if __name__ == "__main__":
    main()
