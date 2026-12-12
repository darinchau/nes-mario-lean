# 133 — Dynamic Stack Shape, Saved Flag, and JumpEngine PC Invariant (`StackInv`)

## Summary

`NesMario/Proofs/StackInv.lean` closes the dynamic inductive invariant (`StackInv`) corresponding to the static abstract stack-shape and flag certificate in `NesMario/Static/StackShape.lean`. It proves that from boot (`smbBootState`) along every sequence of controller inputs, the NES CPU satisfies `StackInv`, never triggers unofficial/halted opcodes, never takes non-JumpEngine dynamic indirect jumps outside the certified CFG edges, and remains within the statically enumerated CFG (`TickReachable`).

## Key Components (`NesMario/Proofs/StackInv.lean`)

1. **Static Certificate Soundness Bridge**
   - `staticStackCert_true`, `shapeAt_nodeStaticOk`, `shapeAt_flags_mask_c3`, `dispatchSites_cert`: connects `shapeTable`, `flagsAt`, `dispatchSites` (`siteTarget`, `siteLength`), and `prunedSoundCheck` to usable hypotheses per CFG node.
2. **Dynamic Stack Model & Predicate (`StackInv`)**
   - `Frame`, `Frame.bytes`, `StackMatches`: connects the concrete 6502 stack bytes in RAM (`$0100..$01FF`) and stack pointer `s` to the abstract stack shape at `pc`.
   - `NotLiveStackAddr`: identifies RAM addresses outside the currently live stack slots (`$0100 + s + 1 .. $01FF`).
   - `FlagsHold`: tracks saved `P`/`I` flag bits masked with `0xC3`.
   - `InNmi` & `FramesTailWF` / `FramesWF`: enforces NMI nesting discipline and well-formed stack return frames.
   - `JumpEnginePcInv`: certifies the dynamic indirect jump (`JMP ($0004)` inside `JumpEngine` at `$8E04..$8E18`) by tracking return addresses pushed onto the stack and the 10 certified `dispatchSites`.
3. **Inductive Preservation & Corollaries**
   - `stackInv_boot`: establishes `StackInv` on `smbBootState`.
   - `stackInv_pc_mem_cfgNodes`, `stackInv_pc_rom`, `stackInv_pc_end_lt`: derives ROM bounds and CFG membership from `StackInv`.
   - `stackInv_raw_official`, `stackInv_official`: every reachable instruction is an official 6502 mnemonic (`OfficialMn`).
   - `stackInv_hdyn_step`: preserves dynamic indirect-jump safety across execution.
   - `stackInv_cpuTick`: single-step preservation of `StackInv` across `NesMario.cpuTick` (including non-`JumpEngine` official instructions via `NonStackLinearMn`, stack/branch/jump/return opcodes, and NMI `interrupt` transitions via `apply_interrupt_inv`).
   - `tickReachable_of_stackInv`: every `StackInv` state satisfies `TickReachable`.

## Build & Axiom Audit

- Command: `lake build NesMario.Proofs.StackInv`
- Result: `EXIT=0` (`Built NesMario.Proofs.StackInv (137s)`, `Build completed successfully (119 jobs).`).
- `#print axioms` (`staticStackCert_true`, `stackInv_boot`, `stackInv_pc_mem_cfgNodes`, `stackInv_official`, `stackInv_hdyn_step`, `stackInv_cpuTick`, `tickReachable_of_stackInv`): zero `sorryAx`; only `[propext, Classical.choice, Quot.sound]` plus explicit `native_decide` kernel witnesses (`staticStackCert_true`, `jeMnCheck_true`, `stackPushPullModeCheck_true`, `Static.cfgPrg_eq_smbPrg`, `Static.shapeLocalCheck_true`, `Static.flagLocalCheck_true`, `Static.prunedSoundCheck_true`, `Static.shape_mem_cfgNodes`, `Static.cfg_*`, and boot checks).
