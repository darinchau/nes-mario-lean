# 137 — Global Stack/APU/Route Step Closure and Caller/Entry Dispatch Guards

- **Status**: `current`
- **Modules**: [NesMario/Proofs/StackStepClosure.lean](../NesMario/Proofs/StackStepClosure.lean), [NesMario/Proofs/DispatchGuards.lean](../NesMario/Proofs/DispatchGuards.lean), [NesMario/Proofs/DispatchClosure.lean](../NesMario/Proofs/DispatchClosure.lean)
- **Wired into**: [NesMario.lean](../NesMario.lean), [NesMario/All.lean](../NesMario/All.lean)

## Summary

Executed Side A (global `StackStepSide` / SP headroom / fault-freedom / watched-route step closure) and Side B (caller-side entry invariants and symbolic `Bounds.tickN` execution guards across all 10 guarded/data-driven dispatch sites) in parallel, then joined them in `DispatchClosure`:

1. **Side A — Global Stack, Root/Pre-`$8046`, APU/DMA & Watched-Byte Closure ([NesMario/Proofs/StackStepClosure.lean](../NesMario/Proofs/StackStepClosure.lean), 7,749 lines)**:
   - **Static Certificates (`stackClosureCert_true`)**: bundles `noNmiCert_true` (`98` PCs in `noNmiNodes`, `noNmiBudget pc + (d.toNat - 2) ≤ 4`), `bootPrefixCert_true` (`isBootPrefixPc` `$8000..$8009`), `pre8046Cert_true` (`isPre8046Pc` `$8000..$8045 ∪ $90CC..$90E6`), `budgetCert_true` (`callerBudget pc + (d.toNat - 2) ≤ 35`, `dispatchSites` `callerBudget site + 2 ≤ 26`), `apuDmaCert_true` (`watchedApuDmaPcs`, `$80B3`/`$4015`/`$F38D..$F3AF` predecessor bytes), and `iyrCensusCert_true` (`nonJeIyrSites`, `0` `.ixr`/`.ixw`/`.iym` sites in `nonIrqShapePcs`).
   - **Stack-Frame Uniqueness & `0xDC` Headroom**: `stackMatches_prefix_eq`, `framesTailWF_unique`, and `notLiveStackAddr_of_isHighStackAddr_false_ge` / `notLiveStackAddr_of_highStack_safe_ge` (relaxing `0xDC < n.s.toNat` in `EffectiveAddr` to `0xDC ≤ n.s.toNat`).
   - **Closure Invariant & `StackStepSide` Discharge**: `StackClosureInv`, `ReducedStepSide`, `stackClosureInv_sp_ge_dc` (`0xDC ≤ n.s.toNat`), `stackClosureInv_boot`, `stackStepSide_of_stackClosureInv` (discharging `NotLiveStackAddr`, push/JSR/interrupt headroom, `inJumpEngine s2.pc = false`, `¬ InNmi k fs` from root-only `k = 0` NMI delivery, and fault-freedom `(cpuTick.run n).2.frozen = false`), `stackClosureInv_cpuTick`, `stackClosureInv_pad1`, `stackClosureInv_watched_step`, and `onePlayerFrameCase_of_routeQuietInv`.

2. **Side B — Caller-Side Entry & Dispatch Guards ([NesMario/Proofs/DispatchGuards.lean](../NesMario/Proofs/DispatchGuards.lean), 3,620 lines)**:
   - **Part A (`$BDB1→$BDBD`)**: `bdf8_loop_exec` and `guard_bdb1_exec` unconditionally prove in `1 ≤ k ≤ 68` `Bounds.tickN` ticks from `0xBDB1` (with `LocalClean`, `ram.size = 2048`, `2 ≤ s.toNat`) that execution either branches cleanly to `0xBDE7` or enters `0xBDBD` with `a.toNat < 9`, discharging `n.y.toNat ≤ 13` at `$BDB6`.
   - **Part B (`$071F` Global Invariance & `$92B0`/`$92BF`)**: `smbBootState_071F_le_8`, `areaParser071FCert_true` (unique direct writers `[0x92B7, 0x92BF]`, `w071fIndexedSites` in `$06A1..$06FC`, empty overlap in `0x92C8` forward closure), `guard_92c8_exec_pos` (`1 ≤ ram[0x71F] ≤ 8`, `m.a.toNat < 8`), `step_92bf_dec_exec` (`DEC $071F` reduces `ram[0x71F] ≤ 7`), and `cpuTick_preserves_071F_outside`.
   - **Part C (Enemy & Level Entry Guards)**: `guard_c7a0_to_c7a8_exec`, `guard_c882_to_c88f_exec` (with `$C8E0`/`$C965` target ID splits), `guard_c905_to_c907_exec`, `writer_c998_zp16_zero`, `writer_d9b7_zp16_le_1`, `writer_e02b_zp16_le_1`, `guard_c982_to_c987_exec`, `guard_c26c_to_c27f_exec` (including `$C7A0` split), `guard_9740_to_9743_exec`, unconditional `writer_9c94_areaStyle_lt_3` (`8` or `10` ticks at `$9C94..$9CA5` keeping `ram[0x733] < 3`), and `guard_965f_to_9664_exec`.

3. **Joint Bridge ([NesMario/Proofs/DispatchClosure.lean](../NesMario/Proofs/DispatchClosure.lean), 94 lines)**:
   - `guard_bdb1_of_stackClosure`: discharges `n.ram.size = 2048` and `2 ≤ n.s.toNat` directly from `StackClosureInv n` (`stackClosureInv_sp_ge_dc`).
   - `stackClosure_preserves_071F_outside` & `stackClosure_step_preserves_071F_outside`: compose `StackClosureInv` preservation with `cpuTick_preserves_071F_outside`.
   - `dispatchSites_partition_cert` & `dispatchSafe_of_ten_and_eight`: partition all `18` `dispatchSites` into the `10` `checkedDispatchSites` (`sevenDispatchSites ++ [(0x92C8, 8), (0xBDBD, 9), (0xD2E5, 5)]`) and the `8` mode/state sites (`eightModeDispatchSites = [(0x8215, 4), (0x8234, 4), (0x83A3, 5), (0x856A, 15), (0x921B, 3), (0xAEDF, 4), (0xB04C, 13), (0xB34E, 4)]`).

## Verification

- `lake build NesMario.Proofs.StackStepClosure NesMario.Proofs.DispatchGuards NesMario.Proofs.DispatchClosure`: `BUILD_EXIT=0`, `Build completed successfully (131 jobs)` in `13m34s` (`Built NesMario.Proofs.DispatchGuards (812s)`, `Built NesMario.Proofs.StackStepClosure (812s)`). Zero warnings in `StackStepClosure.lean` and `DispatchGuards.lean`.
- Full `lake build` (after removing the single unused `simp` arg in `DispatchClosure.lean` and wiring all three modules into `NesMario.lean` and `NesMario/All.lean`): `FULL_EXIT=0`, `Build completed successfully (402 jobs)` (`Built NesMario.Proofs.DispatchClosure (963ms)`, `Built NesMario (1.1s)`, `Built NesMario.All (1.2s)`, `Built nesmario:exe (712ms)`, `Built allgate:exe (714ms)`), zero warnings in `DispatchClosure.lean`, `SORRY_COUNT=0`.
- `#print axioms` across all audited theorems in `StackStepClosure`, `DispatchGuards`, and `DispatchClosure`: zero `sorryAx`; only `[propext, Classical.choice, Quot.sound]` plus explicit `native_decide` kernel witnesses.
