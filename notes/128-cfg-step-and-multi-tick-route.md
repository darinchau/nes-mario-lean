# 128 — Unified single-tick CFG transition and multi-tick route boundaries

## Scope

This continues the fixed-ROM post-boot route/control-flow track (`notes/124`–`127`).
No global 17,671-frame optimality theorem or complete SMB `MachineRouteWalkLaw` is
claimed here.

## Direct jump mode fix

In `NesMario/Cpu.lean`, `opTable` assigns addressing mode `.abw` (not `.abr`) to
both direct `JMP` (`$4C`) and `JSR` (`$20`). `NesMario/Static/CfgJump.lean`
previously required `.abr` in `JumpBase`, `cpuTick_jmp_staticSuccessors`, and
`cpuTick_jsr_staticSuccessors`, making those hypotheses unreachable on real CPU
ticks. All three are updated to `.abw`, using `mAbw_ta` from `PcAddr.lean`.

## Unified single-tick CFG transition and dynamic return closure

`NesMario/Proofs/CpuStack.lean` adds `@[simp]` stack-pointer (`s`) and RAM
preservation lemmas across all PPU/bus helpers, `fetch`, `rd`, `rdM`, and
`addr .imp`/`.ind` (via a lightweight `RamM` combinator), plus exact bus-read
value projections (`busRead_rom`, `rd_rom_val`, `readCpu_ram_val`,
`rawRead_ram_val`, `busRead_ram_val`, `rd_ram_val`).

`NesMario/Static/CfgStep.lean` lifts the piecemeal `CfgLinear`/`CfgBranch`/`CfgJump`
lemmas into an unconditional single-tick CFG theorem:

- **Interrupts & BRK**: `interrupt_pc_rom` and `exec_brk_pc_rom` prove that NMI/IRQ
  and `BRK` land in `romWordAt 0xFFFA` or `romWordAt 0xFFFE`, both in `cfgSeeds`
  and hence in `cfgNodes.toList` (`interrupt_pc_mem_cfgNodes`,
  `exec_brk_pc_mem_cfgNodes`).
- **Finite `opTable` & CFG side-conditions**: `opTableModeOk_true` (kernel `decide`)
  pins the modes of branches, `JMP`, `JSR`, `BRK`, `RTS`, and `RTI`;
  `cfgSuccessorsRomCheck_true` and `cfgOperandBoundsCheck_true` (`native_decide`)
  certify ROM closure and operand bounds across all 1,084 `cfgNodes`.
- **Unified step**: `cpuTick_cfg_step` proves unconditionally for every
  `n.prg = smbPrg` and `n.pc ∈ cfgNodes.toList` (handling `frozen`, `nmiDelay`,
  all `LinearMn` opcodes including `JAM`, all 8 branches, `JSR`, `JMP .abw`/`.ind`,
  `BRK`, `RTS`, and `RTI`) that either `(cpuTick.run n).2.pc ∈ cfgNodes.toList` or
  `n.pc ∈ cfgUnresolved.toList`.
- **Dynamic transfer formulas**: `exec_rts_pc` / `cpuTick_rts_pc`,
  `exec_rti_pc` / `cpuTick_rti_pc`, and `cpuTick_jmp_ind_pc_ram` give exact
  RAM-word PC equations (`ramWord` / `stackAddr`); `cpuTick_jumpEngine_pc`
  specializes the indirect jump to SMB's sole site `$8E16: jmp ($0006)`.
- **Reachable PC closure**: `tickReachable_pc_mem_cfgNodes` and
  `tickReachable_pc_rom` close `TickReachable smbRom` and discharge the `hpc`
  premise of `Bounds.boot_machineRouteWalkLaw_of_official` solely from the
  dynamic-return obligation `hdyn` over `cfgUnresolved`.

## Multi-tick route counterexamples and sound frame invariant

`NesMario/Bounds/RouteBlock.lean` proves (with kernel `decide` and exact CPU
semantics, no `native_decide`) that single-tick `RouteStepOrReset` cannot hold on
SMB's real multi-instruction route updates:

- `nextArea_mid_not_routeStepOrReset` (`⟨0, 0, 0⟩ → ⟨0, 1, 0⟩`) and exact CPU
  witness `exec_inc_level_counterexample` (`exec .INC` at `$075c` on valid zeroed
  RAM, corresponding to `$b2fd` before `$b315` in `NextArea`);
- `nextWorld_mid_not_routeStepOrReset` (`⟨0, 3, 3⟩ → ⟨0, 3, 0⟩`, `$846f: STA $0760`);
- `warp_mid_not_routeStepOrReset` (`⟨0, 1, 2⟩ → ⟨3, 1, 2⟩`, `$df26: STY $075f`);
- `swapPlayers_2p_not_routeStepOrReset` (`⟨0, 0, 0⟩ → ⟨3, 1, 1⟩`, 2P `SwapPlayers` `$929e`).

Consequently, `TickRouteInvariant.tickRoute` and `MachineRouteAtomic` are too
strong for SMB. `RouteBlock.lean` introduces `FrameRouteInvariant` (`walkLaw`,
`valid`) and multi-tick `stepAux`/`step` splitting (`tickN`, `stepAux_split_tickN`,
`stepAux_routeKey_eq`, `stepAux_block_routeStepOrReset`,
`step_block_routeStepOrReset`), letting atomic multi-instruction writer blocks
combine directly into `MachineRouteWalkLaw`.

## Read-only audit findings (ROM CFG and `Dispatch.lean`)

- **Table-length overshoot in `NesMario/Bounds/Dispatch.lean` (unmodified)**:
  comparing the 18 `sXXXX` lists against `.cache/smb.asm` `.dd2` entries shows 16
  match exactly, while two overshoot by two entries into following instructions:
  `s9743` lists 5 entries instead of 3 (entries 3–4 read `$974c`–`$974e` inside
  `TreeLedge`) and `sC7A8` lists 8 entries instead of 6 (entries 6–7 read
  `$c7b7`–`$c7b9` inside `NoFrenzyCode`, including `$a060` in `E_GroundArea19`
  enemy data). Because downstream L6 files (`DispatchRam.lean`, `WriterEntry.lean`,
  `WriterObligation.lean`) depend on those definitions, `Dispatch.lean` was left
  untouched for a separate decision/cleanup.
- **Full-ROM CFG census observation** (`super-mario.nes` with exact 247 `.dd2`
  entries at the 18 `jsr JumpEngine` sites and naive both-branch exploration from
  `$8000` and `$8082`): 10,702 nodes, 0 `BRK`, 0 `CLI`, 1 `JMP (.ind)` (`$8E16`),
  5 unofficial opcodes (`$D965`, `$F34A`, `$F3B1`, `$F3BB`, `$F3BD`) all lying
  beyond two constant-load always-taken branches (`$D961: lda #$0b / bne` and
  `$F3AD: ldx #$08 / bne`), and 10 direct absolute writes/RMWs to route bytes
  `$075c`/`$075f`/`$0760`. These static facts still require formal dead-branch,
  stack-integrity, and indexed/indirect-store invariants in Lean before
  discharging `hdyn`, `hoff`, `hstore`, and `hrmw`.

## Verification

- `lake build NesMario.Static.CfgJump`: passed (**57 jobs**).
- `lake build NesMario.Proofs.CpuStack`: passed (**17 jobs**).
- `lake build NesMario.Static.CfgStep`: passed (**91 jobs**). Axiom audit:
  `cpuTick_rts_pc` and `cpuTick_rti_pc` use `[propext, Classical.choice, Quot.sound]`;
  `cpuTick_cfg_step`, `cpuTick_jumpEngine_pc`, and `tickReachable_pc_rom` use those
  plus the documented `native_decide` ROM/CFG certificates; zero `sorryAx`.
- `lake build NesMario.Bounds.RouteBlock`: passed (**89 jobs**). All seven
  exported counterexample and block-composition theorems use only
  `[propext, Classical.choice, Quot.sound]` (zero `native_decide`, zero `sorryAx`).
- Full `lake build` (with `NesMario.lean` and `NesMario/All.lean` updated to import
  `CpuStack`, `CfgBranch`, `CfgStep`, and `RouteBlock`): passed (**357 jobs**);
  `sorry` search across new/modified Lean files returned zero matches.
