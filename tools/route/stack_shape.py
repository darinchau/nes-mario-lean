#!/usr/bin/env python3
"""Static stack-shape analysis for the SMB ROM (per-node stack depth).

For every node reachable from the hardware vectors, compute `depth` = bytes pushed by the
current routine above its return address (or above the interrupt frame / stack root), and
the frame kind it runs in:

  root   reset code, under `ldx #$ff / txs`
  call   entered by `jsr` (or tail-dispatched by `JumpEngine` from a call frame)
  intr   entered by NMI / IRQ / BRK (3-byte interrupt frame below)

Transfer rules (the 6502 encoding):
  pha/php +1, pla/plp -1, jsr: callee entry depth 0 in a new `call` frame and fall-through
  keeps the caller's depth, rts/rti pop the frame, branches/linear keep depth.
`jsr JumpEngine` ($8E04) is a tail dispatch: JumpEngine pops the jsr return address, so
each in-table target of that site continues the *caller's* frame at the caller's depth.
JumpEngine's own body is analysed separately (its two `pla` are the expected exception).

Irregularities reported (each is an obligation for the Lean stack invariant):
  conflict     a node reached with two different (kind, depth) shapes
  pla_frame    pla/plp at depth 0 (pops a return-address / interrupt byte)
  rts_unbal    rts at depth != 0, or rts in a root/intr frame
  rti_unbal    rti at depth != 0, or rti outside an intr frame
  txs / tsx    explicit stack-pointer transfer
  negative     depth below 0

Usage: python tools/route/stack_shape.py [--json PATH]
"""
from __future__ import annotations

import argparse
import json
import sys
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))
import static_cfg  # noqa: E402
import jumpengine_tables as je  # noqa: E402

JUMP_ENGINE = 0x8E04
JE_END = 0x8E16
BRANCH = static_cfg.BRANCH

# Known-flag propagation (sound because interrupts save and RTI restores P).
BRANCH_FLAG = {"BCC": ("C", 0), "BCS": ("C", 1), "BEQ": ("Z", 1), "BNE": ("Z", 0),
               "BMI": ("N", 1), "BPL": ("N", 0), "BVC": ("V", 0), "BVS": ("V", 1)}
# Instructions that leave N, Z, C and V untouched.
FLAG_PRESERVING = set("STA STX STY SAX SHA SHX SHY TAS TXS JMP NOP PHA PHP SEI CLI CLD SED".split())
NO_FLAGS: frozenset = frozenset()


def flags_after(mn: str, mode: str, imm: int, flags: frozenset) -> frozenset:
    """Known (flag, value) pairs after a non-control instruction."""
    if mn in FLAG_PRESERVING:
        return flags
    if mn in ("LDA", "LDX", "LDY") and mode == "imm":
        keep = {(f, v) for f, v in flags if f in ("C", "V")}
        return frozenset(keep | {("Z", int(imm == 0)), ("N", int(imm >= 0x80))})
    if mn == "CLC":
        return frozenset({(f, v) for f, v in flags if f != "C"} | {("C", 0)})
    if mn == "SEC":
        return frozenset({(f, v) for f, v in flags if f != "C"} | {("C", 1)})
    if mn == "CLV":
        return frozenset({(f, v) for f, v in flags if f != "V"} | {("V", 0)})
    return NO_FLAGS


def stack_usage(byte, word, ops, site_targets, pruned, nmi):
    """Worst-case bytes below the entry sp used by each routine (body + callees).

    A routine body is explored intraprocedurally: branches (minus pruned edges), direct
    jmp, jsr fall-through, and `jsr JumpEngine` tail dispatch (targets continue the same
    frame). Returns usage per entry, the list of call cycles (recursion), and callees.
    """
    pruned = set(pruned)
    body_cache: dict[int, tuple[int, list[tuple[int, int]]]] = {}

    def body(entry: int) -> tuple[int, list[tuple[int, int]]]:
        """(max push depth inside the body, [(depth at jsr, callee)])."""
        if entry in body_cache:
            return body_cache[entry]
        seen: dict[int, int] = {}
        work = [(entry, 0)]
        calls: list[tuple[int, int]] = []
        maxd = 0
        while work:
            pc, d = work.pop()
            if pc < 0x8000 or seen.get(pc, -99) >= d:
                continue
            seen[pc] = d
            maxd = max(maxd, d)
            mn, mode = ops[byte(pc)]
            nxt = (pc + static_cfg.length(mode)) & 0xFFFF
            if pc == JE_END or mn in ("RTS", "RTI", "JAM", "BRK"):
                continue
            if mn in BRANCH:
                tk = (nxt + static_cfg.signed(byte((pc + 1) & 0xFFFF))) & 0xFFFF
                for s in (nxt, tk):
                    if (pc, s) not in pruned:
                        work.append((s, d))
            elif mn == "JSR":
                tgt = word((pc + 1) & 0xFFFF)
                if tgt == JUMP_ENGINE:
                    calls.append((d, JUMP_ENGINE))
                    work.extend((t, d) for t in site_targets.get(pc, []))
                else:
                    calls.append((d, tgt))
                    work.append((nxt, d))
            elif mn == "JMP":
                if mode != "ind":
                    work.append((word((pc + 1) & 0xFFFF), d))
            else:
                nd = d + 1 if mn in ("PHA", "PHP") else d - 1 if mn in ("PLA", "PLP") else d
                work.append((nxt, max(nd, 0)))
        body_cache[entry] = (maxd, calls)
        return body_cache[entry]

    usage: dict[int, int] = {}
    state: dict[int, int] = {}  # 1 = on stack, 2 = done
    cycles: list[list[int]] = []
    path: list[int] = []

    def walk(entry: int) -> int:
        if state.get(entry) == 2:
            return usage[entry]
        if state.get(entry) == 1:
            cycles.append(path[path.index(entry):] + [entry])
            return 0
        state[entry] = 1
        path.append(entry)
        maxd, calls = body(entry)
        u = maxd
        for d, callee in calls:
            u = max(u, d + 2 + walk(callee))
        path.pop()
        state[entry] = 2
        usage[entry] = u
        return u

    sys.setrecursionlimit(20000)
    walk(0x8000)
    walk(nmi)
    return usage, cycles, set(body_cache)


def analyse() -> dict:
    prg, ops = static_cfg.load()

    def byte(pc: int) -> int:
        return prg[(pc - 0x8000) % 0x8000]

    def word(pc: int) -> int:
        return byte(pc) | (byte((pc + 1) & 0xFFFF) << 8)

    jprg, _ = je.load_rom()
    site_targets: dict[int, list[int]] = {}
    for site in je.sites():
        site_targets[site] = [je.target_at(jprg, site, a) for a in range(je.table_length(jprg, site))]

    shape: dict[int, set[tuple[str, int]]] = defaultdict(set)
    flags_at: dict[tuple[int, str, int], frozenset] = {}
    irr: dict[str, set[int]] = defaultdict(set)
    pruned: set[tuple[int, int]] = set()
    work: list[tuple[int, str, int]] = []

    def visit(pc: int, kind: str, d: int, fl: frozenset = NO_FLAGS) -> None:
        if pc < 0x8000:
            irr["outside_rom"].add(pc)
            return
        if d < 0 and not (JUMP_ENGINE <= pc <= JE_END and d >= -2):
            irr["negative"].add(pc)
            return
        key = (pc, kind, d)
        if key in flags_at:
            joined = flags_at[key] & fl
            if joined == flags_at[key]:
                return
            flags_at[key] = joined
        else:
            flags_at[key] = fl
            shape[pc].add((kind, d))
        work.append(key)

    reset, nmi, irq = word(0xFFFC), word(0xFFFA), word(0xFFFE)
    visit(reset, "root", 0)
    visit(nmi, "intr", 0)
    visit(irq, "irq", 0)  # masked by the I flag; kept separate to expose that dependency
    visit(JUMP_ENGINE, "call", 0)  # JumpEngine body: its two pla pop its own return address

    while work:
        pc, kind, d = work.pop()
        fl = flags_at[(pc, kind, d)]
        mn, mode = ops[byte(pc)]
        nxt = (pc + static_cfg.length(mode)) & 0xFFFF
        if pc == JE_END:
            continue  # jmp ($0006): successors handled at each jsr JumpEngine site
        if mn in BRANCH:
            f, v = BRANCH_FLAG[mn]
            taken = (nxt + static_cfg.signed(byte((pc + 1) & 0xFFFF))) & 0xFFFF
            rest = frozenset((g, w) for g, w in fl if g != f)
            known = dict(fl).get(f)
            if known is None or known != v:
                visit(nxt, kind, d, rest | {(f, 1 - v)})
            else:
                pruned.add((pc, nxt))
            if known is None or known == v:
                visit(taken, kind, d, rest | {(f, v)})
            else:
                pruned.add((pc, taken))
        elif mn == "JSR":
            tgt = word((pc + 1) & 0xFFFF)
            if tgt == JUMP_ENGINE:
                for t in site_targets.get(pc, []):
                    visit(t, kind, d)
                if pc not in site_targets:
                    irr["unknown_dispatch_site"].add(pc)
            else:
                visit(tgt, "call", 0)
                visit(nxt, kind, d)
        elif mn == "JMP":
            if mode == "ind":
                irr["indirect_jmp"].add(pc)
            else:
                visit(word((pc + 1) & 0xFFFF), kind, d, fl)
        elif mn == "RTS":
            if kind != "call" or d != 0:
                irr["rts_unbal"].add(pc)
        elif mn == "RTI":
            if kind not in ("intr", "irq") or d != 0:
                irr["rti_unbal"].add(pc)
        elif mn == "BRK":
            irr["brk"].add(pc)
            visit(irq, "irq", 0)
        elif mn == "JAM":
            irr["jam"].add(pc)
        else:
            nd = d
            if mn in ("PHA", "PHP"):
                nd = d + 1
            elif mn in ("PLA", "PLP"):
                if d == 0 and not (JUMP_ENGINE <= pc < JE_END):
                    irr["pla_frame"].add(pc)
                nd = d - 1
            elif mn == "TXS":
                irr["txs"].add(pc)
            elif mn == "TSX":
                irr["tsx"].add(pc)
            if mn == "PLA" and d == 0 and pc in range(JUMP_ENGINE, JE_END):
                pass  # expected: JumpEngine discards its return address
            imm = byte((pc + 1) & 0xFFFF)
            visit(nxt, kind, nd, flags_after(mn, mode, imm, fl))

    for pc, s in shape.items():
        if len(s) > 1:
            irr["conflict"].add(pc)
    max_depth = max((d for s in shape.values() for _, d in s), default=0)
    site_depth = {f"{s:04X}": sorted(shape.get(s, set())) for s in site_targets}
    irq_only = sorted(pc for pc, s in shape.items() if all(k == "irq" for k, _ in s))
    usage, cycles, callees = stack_usage(byte, word, ops, site_targets, pruned, nmi)
    return {
        "nodes": len(shape),
        "max_depth": max_depth,
        "site_depth": site_depth,
        "irq_only": irq_only,
        "usage": {f"{k:04X}": v for k, v in sorted(usage.items())},
        "usage_reset": usage.get(reset),
        "usage_nmi": usage.get(nmi),
        "call_cycles": cycles,
        "routines": len(callees),
        "shape": {f"{pc:04X}": sorted(s) for pc, s in sorted(shape.items())},
        "flags": {f"{pc:04X}": sorted(flags_at[(pc, k, d)])
                  for pc, s in sorted(shape.items()) for (k, d) in s if flags_at[(pc, k, d)]},
        "sites": {f"{s:04X}": len(t) for s, t in sorted(site_targets.items())},
        "pruned": sorted(pruned),
        "irregular": {k: sorted(v) for k, v in sorted(irr.items())},
    }


KIND_CODE = {"root": 0, "call": 1, "intr": 2, "irq": 3}
FLAG_BIT = {"N": 0x80, "V": 0x40, "Z": 0x02, "C": 0x01}


def emit_lean(r: dict, path: Path) -> None:
    bad = [pc for pc, s in r["shape"].items() if len(s) != 1]
    if bad:
        raise SystemExit(f"cannot emit: {len(bad)} nodes with conflicting shapes")
    rows = []
    for pc, s in r["shape"].items():
        k, d = s[0]
        rows.append(f"(0x{int(pc, 16):04X}, {KIND_CODE[k]}, {d + 2})")
    frows = []
    for pc, fl in r["flags"].items():
        m = sum(FLAG_BIT[f] for f, _ in fl)
        v = sum(FLAG_BIT[f] for f, val in fl if val)
        frows.append(f"(0x{int(pc, 16):04X}, 0x{m:02X}, 0x{v:02X})")
    prows = [f"(0x{a:04X}, 0x{b:04X})" for a, b in r["pruned"]]
    srows = [f"(0x{int(s, 16):04X}, {n})" for s, n in r["sites"].items()]

    def block(items: list[str], per: int = 6) -> str:
        return ",\n".join("  " + ", ".join(items[i:i + per]) for i in range(0, len(items), per))

    text = f'''/-
  Generated by tools/route/stack_shape.py --emit; do not edit.
  Per-node stack shape (kind, depth + 2) for {len(rows)} nodes, known flags for {len(frows)} nodes,
  {len(prows)} flag-pruned branch edges, {len(srows)} JumpEngine sites.
  kind: 0 root, 1 call, 2 intr (NMI), 3 irq (IRQ/BRK, masked by the I flag).
  flags: (mask, values) over the 6502 P bits N=$80 V=$40 Z=$02 C=$01.
-/
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
namespace NesMario.Static

def shapeTable : Array (UInt16 × UInt8 × UInt8) := #[
{block(rows)}
]

def flagTable : Array (UInt16 × UInt8 × UInt8) := #[
{block(frows)}
]

def prunedEdges : Array (UInt16 × UInt16) := #[
{block(prows)}
]

def dispatchSites : Array (UInt16 × Nat) := #[
{block(srows)}
]

end NesMario.Static
'''
    path.write_text(text, encoding="utf-8", newline="\n")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", type=Path)
    ap.add_argument("--emit", type=Path, help="write the Lean shape/flag certificate data")
    args = ap.parse_args()
    r = analyse()
    if args.emit:
        emit_lean(r, args.emit)
    if args.json:
        args.json.write_text(json.dumps(r, indent=1) + "\n")
    cfg_nodes = set(static_cfg.build(dispatch_seeds=True)["nodes"])
    reached = {int(k, 16) for k in r["shape"]}
    print(f"shape nodes: {r['nodes']}; cfg nodes: {len(cfg_nodes)}; "
          f"cfg-not-shaped: {len(cfg_nodes - reached)}; shaped-not-cfg: {len(reached - cfg_nodes)}; "
          f"max depth: {r['max_depth']}; pruned branch edges: {len(r['pruned'])}")
    for k, v in r["irregular"].items():
        head = ", ".join(f"${x:04X}" for x in v[:16])
        print(f"  {k}: {len(v)}  {head}{' ...' if len(v) > 16 else ''}")
    print(f"irq-only nodes: {len(r['irq_only'])}")
    print(f"routines: {r['routines']}; call cycles: {len(r['call_cycles'])}; "
          f"stack usage below entry sp: reset {r['usage_reset']}, nmi {r['usage_nmi']}")
    print("dispatch site shapes: " + "; ".join(f"${s} {v}" for s, v in r["site_depth"].items()))


if __name__ == "__main__":
    main()
