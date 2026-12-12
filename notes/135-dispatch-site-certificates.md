# 135 — ROM Level/Enemy Dispatch Certificates and Local `JumpEngine` Guards

- **Status**: `current`
- **Modules**: [NesMario/Static/DispatchCert.lean](../NesMario/Static/DispatchCert.lean), [tools/route/level_dispatch.py](../tools/route/level_dispatch.py)
- **Wired into**: [NesMario.lean](../NesMario.lean), [NesMario/All.lean](../NesMario/All.lean)

## Summary

`NesMario/Static/DispatchCert.lean` formalizes and kernel-checks (`native_decide` plus symbolic `Bounds.tickN` proofs under `NesMario.cpuTick`) all 10 audited `JumpEngine` dispatch sites from `tools/route/level_dispatch.py`, split into two parts:

1. **Part A — 7 data-driven dispatch sites** (`sevenDispatchSites`, `checkedDispatchSites`, `dispatchSites.size == 18`):
   - `sevenDispatchSites_lengths_cert` & `allDispatchSites_lengths_cert`: confirm exact `siteLength` entries and `JSR $8E04` opcodes/targets at `[(0x9664, 47), (0x9743, 3), (0xC27F, 55), (0xC7A8, 6), (0xC88F, 34), (0xC907, 21), (0xC987, 7)]` plus `[(0x92C8, 8), (0xBDBD, 9), (0xD2E5, 5)]`.
   - `areaPointers_closed_cert`: bounded fixpoint closure from `$9CBC..$9CDF` (`36` world/area entries) through enemy table row-`$0E` links yields `39` unique reachable `AreaPointer`s (`23` unique row-`$0E` pointers), every one mapping to `ptrIdx < 34` for both area (`$9D28`) and enemy (`$9CE0`) tables.
   - `areaData_row0D_cert`: all `34` area tables (`$9D2C`/`$9D4E`, `512`-step bounded scan until `0xFD`) have all row-`$0D` `d6=1` values `≤ 11` (so `$9664` index `34 + v ≤ 45 < 47`).
   - `enemyData_ids_cert`: all `34` enemy tables (bounded scan until `0xFF`) produce `Enemy_ID ≤ 0x35` or `0x37 ≤ Enemy_ID ≤ 0x3E`, plus auxiliary ROM tables `SwimCC_IDData` (`$C69A`, `[0x0A, 0x0B]`), `BowserIdentities` (`$D736`, 8 IDs), and `FrenzyIDData` (`$9728`, `[0x14, 0x17, 0x18]`).
   - `groupEnemies_and_areaStyle_rom_cert`: certifies `HandleGroupEnemies` (`$C71B..$C731`, `$C75B..$C75E`) spawns only `{0x00, 0x02, 0x06}` and `AreaStyle` (`$9C9A..$9CA5`) guards `STA $0733` via `CMP #$03`.
   - `enemyDispatch_cfg_and_x08_cert`: verifies `cfgEdges` predecessor closures for `$C7A0` (`[]`), `$C8E0` (`[]`), `$C965` (`[]`), `$C905` (`[0xC8FF]`), `$C982` (`[0xC976]`); verifies jump-table indices targeting `$C7A0`/`$C8E0`/`$C965` and ROM bytes (`$C7A0..$C7AA`, `$C8FD..$C909`, `$C975..$C989`); verifies forward closures `rC8E0` and `rC965` contain zero `dispatchSites` PCs, zero writers in `rC965`, exact `3` `isLiteralZp16Write` hits in `rC8E0` (`[0xC99C, 0xD9B9, 0xE02D]`), and exact `5` `mayTouchZp16` hits in `rC8E0` (`[0xC99A, 0xC99C, 0xD9B9, 0xE007, 0xE02D]`) with certified zero/AND-1 stores (`$C998..$C99D`, `$E005..$E008`, `$D9B7..$D9BA`, `$E02B..$E02E`); and proves intra-procedural `X = mem[$08]` restoration across all 9 immediate callees (`[0xF1AF, 0xF152, 0xE87D, 0xE243, 0xDFC1, 0xDA33, 0xD853, 0xE273, 0xDB45]`, including `$F1F6` `STX $04` / `$F221` `LDX $04`).

2. **Part B — 3 local-guard dispatch sites (`$D2E5`, `$BDBD`, `$92C8`)**:
   - `localGuards_rev_cfg_cert`: certifies exact `cfgPreds` predecessor chains, exact ROM bytes at `$D2DE..$D2E7`, `$BDB1..$BDBF`, `$BDF6..$BE01`, `$92B0..$92CA`, unique direct `$071F` writers `[0x92B7, 0x92BF]`, and that all `mayHitIndexedTarget 0x071F` writes in `cfgNodes` have bases in page `$06` (`0x06A1..0x06FC`).
   - `guard_d2e5_exec`: under `LocalClean n` from `n.pc = 0xD2E1`, in `2` `Bounds.tickN` steps `LocalClean` holds and control enters `0xD2E5` with `a = n.a` if `n.a.toNat < 5`, else branches to `0xD311`.
   - `guard_bdbd_exec`: under `LocalClean n`, `n.pc = 0xBDB6`, and `n.y.toNat ≤ 13`, in `k ∈ {3, 4}` ticks `LocalClean` holds and control enters `0xBDBD` with `a.toNat < 9`.
   - `guard_92c8_exec`: under `LocalClean n`, `n.pc = 0x92B0`, `n.ram.size = 2048`, and `(n.ram.get! 0x71F).toNat ≤ 8`, in `k ∈ {5, 7}` ticks `LocalClean` holds, `ram.size = 2048`, `(ram.get! 0x71F).toNat ≤ 8`, and control enters `0x92C8` with `a.toNat < 8`.

## Verification

- `lake build NesMario.Static.DispatchCert`: `EXIT=0`, built in `46s` (`125 jobs`, total elapsed `47s`), zero warnings in `DispatchCert.lean`.
- `python tools/route/level_dispatch.py`: `PY_EXIT=0`, all `8` `[OK]` checks passed.
- Full `lake build`: `EXIT=0`, `Build completed successfully (387 jobs)` in `28s` (`NesMario`, `NesMario.All`, `nesmario:exe`, `allgate:exe`).
- `#print axioms` (`sevenDispatchSites_lengths_cert`, `areaPointers_closed_cert`, `enemyDispatch_cfg_and_x08_cert`, `localGuards_rev_cfg_cert`, `guard_d2e5_exec`, `guard_bdbd_exec`, `guard_92c8_exec`): standard Lean axioms `[propext, Classical.choice, Quot.sound]` plus explicit `native_decide` kernel witnesses (`cfgPrg_eq_smbPrg`, `opTable_local_cert`, `flagC_cert`, `sbc5_cert`, `pred8_cert`, `stack_cert`, `rom_*_cert`, and certificate `_native.native_decide.ax_1` atoms); zero `sorry` / zero `sorryAx`.
