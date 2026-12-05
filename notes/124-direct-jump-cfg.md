# 124 — Direct jump CFG linkage

## Scope

This is the next fixed-ROM reachability step under option (a). It proves exact
CPU linkage for direct absolute control flow, not the whole SMB route law.

## New proved results

`NesMario/Static/CfgJump.lean` imports the exact PC/addressing and static CFG
modules and proves:

- `jump_base_ta_formula`: absolute addressing installs the little-endian operand
  in `ta`.
- `jump_base_ta_rom`: for fixed PRG ROM, that operand is `romWordAt (pc + 1)`.
- `exec_jmp_pc` and `exec_jsr_pc`: the exact JMP and JSR bodies set the next PC
  to the current `ta`.
- `cpuTick_jmp_staticSuccessors`: a non-frozen, non-interrupting JMP tick lands
  in its statically decoded target.
- `cpuTick_jsr_staticSuccessors`: JSR lands in the call target; the static
  return edge is not an additional immediate next-PC outcome.

`NesMario/Proofs/PcM.lean` and `PcAddr.lean` contain the supporting exact
state-monad and absolute-address formulas. The root and `NesMario/All.lean`
import `CfgJump`.

## Boundary

`RTS` and `RTI` still need dynamic stack-derived successors; the static CFG
intentionally gives them no fixed ROM successor. BRK/NMI/IRQ and JAM/reset also
remain separate. The new direct-jump theorems do not prove route-byte safety,
full decode reachability, frame atomicity, or duration bounds.

## Validation

Direct `lake env lean NesMario/Static/CfgJump.lean` passed after rebuilding its
dependencies. The next full build and commit checkpoint include this module.
