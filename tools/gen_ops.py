#!/usr/bin/env python3
"""Generator for `NesMario/Gen/Ops.lean` (R2, see notes/39-codegen-model.md).

Emits one Lean function per opcode byte, with that opcode's *exact* bus-access sequence inlined
(the `addr`+`exec` pair of `NesMario/Cpu.lean`, which is itself cynes' `addr_*`/`op_*` order), plus
the 256-way dispatcher and `cpuTick`. Addressing modes still live as shared Lean definitions, but
their bus-access sequences are emitted straight-line into each opcode body (no interpreter loop, no
`Array (Mn × Mode)` lookup, no `StateM`).

Source of truth for the decode table: `NesMario/Cpu.lean`'s `opTable`, which is itself generated
from cynes `src/cpu.cpp` (`python tools/ace_opcodes.py --check`).

Usage:
    python tools/gen_ops.py            # (re)write NesMario/Gen/Ops.lean
    python tools/gen_ops.py --check    # verify the committed file is up to date
"""
import re
import sys
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
CPU = ROOT / "NesMario" / "Cpu.lean"
OUT = ROOT / "NesMario" / "Gen" / "Ops.lean"

MODES = ["abr", "abw", "acc", "axm", "axr", "axw", "aym", "ayr", "ayw", "imm", "imp", "ind",
         "ixr", "ixw", "iym", "iyr", "iyw", "rel", "zpr", "zpw", "zxr", "zxw", "zyr", "zyw"]

# Mnemonics whose exec consumes the fetched operand (`rm`) as an argument.
ARG = {"LDA", "LDX", "LDY", "ADC", "SBC", "USB", "AND", "ORA", "EOR", "CMP", "CPX", "CPY", "BIT",
       "LAX", "LXA", "LAS", "ANC", "ALR", "ARR", "SBX", "ANE"}


def parse_table():
    src = CPU.read_text(encoding="utf-8")
    m = re.search(r"def opTable : Array \(Mn × Mode\) := #\[(.*?)\n\]", src, re.S)
    if not m:
        sys.exit("gen_ops: cannot find opTable in NesMario/Cpu.lean")
    pairs = re.findall(r"\(\.(\w+), \.(\w+)\)", m.group(1))
    if len(pairs) != 256:
        sys.exit(f"gen_ops: expected 256 opcodes, got {len(pairs)}")
    for mn, md in pairs:
        if md not in MODES:
            sys.exit(f"gen_ops: unknown addressing mode {md}")
    return pairs


def exec_call(mn):
    return f"e_{mn} s s.rm" if mn in ARG else f"e_{mn} s"


def body(mn, md):
    """Lean statements for the addressing mode, ending in the exec call."""
    E = exec_call(mn)
    if md in ("imp", "acc"):
        return [f"let s := rdA s s.pc", E]
    if md == "imm":
        return ["let s := fch s", E]
    if md in ("abw", "abr"):
        st = ["let s := fch s", "let lo := s.rm", "let s := fch s",
              "let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }"]
        if md == "abr":
            st.append("let s := rdA s s.ta")
        return st + [E]
    if md in ("axr", "axw", "axm", "ayr", "ayw", "aym"):
        ix = "x" if md[1] == "x" else "y"
        fix = md.endswith("r")
        st = ["let s := fch s", "let lo := s.rm", "let s := fch s",
              f"let tr := lo.toUInt16 + s.{ix}.toUInt16",
              "let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)",
              "let s := rdA s ta"]
        if md.endswith("m"):
            # `axm`/`aym`: `addr` ends with `rdM ta` *after* the page-crossing `setTa`, so the
            # re-read happens at the adjusted effective address in **both** branches.
            return st + ["let s := if tr &&& 0xFF00 != 0 then { s with ta := ta + 0x100 } else { s with ta := ta }",
                         "let s := rdA s s.ta", E]
        st += ["if tr &&& 0xFF00 != 0 then",
               "  let s := { s with ta := ta + 0x100 }"]
        if fix:
            st.append("  let s := rdA s (ta + 0x100)")
        st += ["  " + E, "else", "  let s := { s with ta := ta }", "  " + E]
        return st
    if md in ("ixw", "ixr"):
        st = ["let s := fch s", "let p := s.rm", "let s := rdA s p.toUInt16",
              "let p := p + s.x", "let s := rdA s p.toUInt16", "let lo := s.rm",
              "let s := rdA s (p + 1).toUInt16",
              "let s := { s with ta := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8) }"]
        if md == "ixr":
            st.append("let s := rdA s s.ta")
        return st + [E]
    if md in ("iyw", "iyr", "iym"):
        fix = md == "iyr"
        st = ["let s := fch s", "let p := s.rm", "let s := rdA s p.toUInt16",
              "let lo := s.rm", "let tr := lo.toUInt16 + s.y.toUInt16",
              "let s := rdA s (p + 1).toUInt16",
              "let ta := (tr &&& (0xFF : UInt16)) ||| (s.rm.toUInt16 <<< 8)",
              "let s := rdA s ta"]
        if md == "iym":
            # `iym`: as `axm`, the trailing `rdM ta` is at the adjusted address in both branches.
            return st + ["let s := if tr &&& 0xFF00 != 0 then { s with ta := ta + 0x100 } else { s with ta := ta }",
                         "let s := rdA s s.ta", E]
        st += ["if tr &&& 0xFF00 != 0 then",
               "  let s := { s with ta := ta + 0x100 }"]
        if fix:
            st.append("  let s := rdA s (ta + 0x100)")
        st += ["  " + E, "else", "  let s := { s with ta := ta }", "  " + E]
        return st
    if md in ("zpw", "zpr"):
        st = ["let s := fch s", "let s := { s with ta := s.rm.toUInt16 }"]
        if md == "zpr":
            st.append("let s := rdA s s.ta")
        return st + [E]
    if md in ("zxw", "zxr", "zyw", "zyr"):
        ix = "x" if md[1] == "x" else "y"
        st = ["let s := fch s", "let z := s.rm", "let s := rdA s z.toUInt16",
              f"let s := {{ s with ta := (z + s.{ix}).toUInt16 }}"]
        if md.endswith("r"):
            st.append("let s := rdA s s.ta")
        return st + [E]
    if md == "rel":
        return ["let s := fch s", "let o := s.rm",
                "let s := { s with ta := (if o &&& 0x80 != 0 then o.toUInt16 ||| 0xFF00 else o.toUInt16) }",
                E]
    if md == "ind":
        return ["let s := fch s", "let lo := s.rm", "let s := fch s",
                "let ptr := lo.toUInt16 ||| (s.rm.toUInt16 <<< 8)",
                "let s := rdA s ptr", "let l := s.rm",
                "let s := rdA s (if ptr &&& 0xFF == 0xFF then ptr &&& 0xFF00 else ptr + 1)",
                "let s := { s with ta := l.toUInt16 ||| (s.rm.toUInt16 <<< 8) }",
                E]
    sys.exit(f"gen_ops: unhandled mode {md}")


HEADER = '''import NesMario.Gen.Exec

/-!
# Generated straight-line model (R2): per-opcode code

**Generated file — do not edit.** Produced by `tools/gen_ops.py` from the decode table in
`NesMario/Cpu.lean` (`opTable`, itself generated from cynes `src/cpu.cpp`). Regenerate with

```bash
python tools/gen_ops.py            # rewrite
python tools/gen_ops.py --check    # verify committed copy is current
```

Each `op_XX` is one 6502 opcode: the addressing-mode bus accesses of `NesMario/Cpu.lean`'s `addr`
are emitted straight-line (in cynes order, including dummy reads, dummy writes and the
page-crossing extra read), followed by the `exec` body from `NesMario/Gen/Exec.lean`. The
dispatcher is a 256-way `match`, which C compiles to a switch/jump table.
-/
namespace NesMario.Gen
'''


def generate(pairs):
    out = [HEADER]
    for i, (mn, md) in enumerate(pairs):
        out.append(f"/-- opcode {i:#04x}: {mn} {md} -/")
        out.append(f"def op_{i:02X} (s : St) : St :=")
        for line in body(mn, md):
            out.append("  " + line)
        out.append("")
    out.append("/-- Decode + execute one opcode byte. -/")
    out.append("def dispatch (opc : UInt8) (s : St) : St :=")
    out.append("  match opc with")
    for i in range(256):
        out.append(f"  | {i} => op_{i:02X} s")
    out.append('  | _ => s.setFault "gen: unreachable opcode"')
    out.append("")
    out.append("/-- `CPU::tick`: fetch, execute, then the interrupt sequence. -/")
    out.append("@[inline] def cpuTick (s0 : St) : St :=")
    out.append("  if s0.frozen then s0 else")
    out.append("  let s := fch s0")
    out.append("  let s := dispatch s.rm s")
    out.append("  if s.nmiDelay then interrupt s else s")
    out.append("")
    out.append("end NesMario.Gen")
    return "\n".join(out) + "\n"


def main():
    pairs = parse_table()
    text = generate(pairs)
    if "--check" in sys.argv:
        cur = OUT.read_text(encoding="utf-8") if OUT.exists() else ""
        if cur != text:
            sys.exit("gen_ops --check: NesMario/Gen/Ops.lean is stale, rerun tools/gen_ops.py")
        print("gen_ops --check: up to date")
        return
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(text, encoding="utf-8", newline="\n")
    print(f"gen_ops: wrote {OUT.relative_to(ROOT)} ({len(text.splitlines())} lines, {len(pairs)} opcodes)")


if __name__ == "__main__":
    main()
