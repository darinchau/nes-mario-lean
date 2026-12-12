# 134 — Symbolic Effective-Address Lemmas and Store-Safety Reductions (`EffectiveAddr`)

## Summary

`NesMario/Proofs/EffectiveAddr.lean` formalizes post-fetch symbolic target-address (`ta`) formulas across 6502 addressing modes and pairs them with kernel-checked static censuses over `shapeTable`, `cfgNodes`, and `cfgEdges` to prove watched route/player byte preservation outside `routeStoreSites` and high-stack / `$4014` / `$4015` write-safety reductions under `StackInv`.

## Key Components (`NesMario/Proofs/EffectiveAddr.lean`)

1. **Part A — Symbolic Effective-Address (`ta`) Lemmas**
   - `u16_lo_hi_toNat`, `mAbsIdx_ta_math`: `BitVec`-verified 16-bit byte-combine and indexed page-cross arithmetic.
   - `postFetch_addr_zpw_ta`, `postFetch_addr_zpr_ta`, `postFetch_addr_zxw_ta`, `postFetch_addr_zxr_ta`, `postFetch_addr_zyw_ta`, `postFetch_addr_zyr_ta`: exact post-fetch `ta` values `< 0x100` for zero-page and zero-page indexed modes.
   - `postFetch_addr_abw_ta`, `postFetch_addr_abr_ta`: exact `romWordAt (n.pc + 1)` target address for absolute modes.
   - `postFetch_addr_absX_ta`, `postFetch_addr_absY_ta`: exact `romWordAt (n.pc + 1) + idx.toUInt16` for `.axw`/`.axr`/`.axm` and `.ayw`/`.ayr`/`.aym`.
   - `postFetch_addr_iy_ta`: exact `(ramWordAt ram zp) + n.y.toUInt16` for `(zp),Y` modes (`.iyw`/`.iyr`/`.iym`).
2. **Part B — Watched-Byte Preservation Outside `routeStoreSites`**
   - `opTable_writesMem_modes`, `opTable_official_partition`: kernel-checked `opTable` mode and instruction-class partitions over all 256 opcodes.
   - `mayHitWatched_of_watchedAddr`, `mem_routeStoreSites_of_watchedAddr`, `ta_not_watched_of_not_routeStoreSite`: proves that under `StackInv n`, any memory-writing official instruction whose runtime `ta` satisfies `watchedAddr` lies in `routeStoreSites`.
   - `routeAddressSafe_of_watchedAddr_false`, `nonRouteStoreAddr_of_not_routeStoreSite`: bridges `watchedAddr` safety directly to `Bounds.RouteAddressSafe` and `Bounds.NonRouteStoreAddr`.
   - `WatchedEq`, `cpuTick_watchedEq_of_not_routeStoreSite`, `cpuTick_watched_preserved_of_not_routeStoreSite`, `cpuTick_isOnePlayer_iff_of_not_routeStoreSite`: proves via `InvW` (`push`, `JSR`, `BRK`, `interrupt`), `RoutePureMn`, `RouteStoreMn`, `RouteRmwMn`, stack/jump/return, and branch cases that whenever `StackInv n` and `n.pc ∉ routeStoreSites`, a `NesMario.cpuTick` step preserves `ram.size = 2048`, `Bounds.machineRouteKey`, `Bounds.numPlayers`, and `Bounds.IsOnePlayer`.
3. **Part C — High-Stack (`>$01DC`) & `$4014`/`$4015` Censuses + `NotLiveStackAddr`**
   - Censuses over `nonIrqShapePcs` (`shapeTable` entries with `k ≤ 2`):
     - `highStack_direct_empty`: `0` direct high-stack writes;
     - `highStack_absX_exact` & `highStack_absX_props`: exact `20` sites (`0x84CE..0xDB11`), all `.axw`/`.axm` with `0x110 ≤ romWordAt (pc + 1) ≤ 0x134`;
     - `highStack_absY_empty`: `0` `abs,Y` high-stack writes;
     - `highStack_iyw_exact` & `highStack_iyw_props`: exact `9` `.iyw` indirect write sites (`0x871C` using ZP `0x00`; `[0x90DC, 0x94F7, 0xB9B5, 0xBD4B, 0xBE35, 0xBEF4, 0xDE20, 0xE007]` using ZP `0x06`).
   - `$4014`/`$4015` censuses over `cfgNodes` & `cfgEdges`:
     - `r4014_direct_empty`, `r4014_indexed_empty`, `r4015_direct_empty`, `r4015_indexed_empty`: all `[]`;
     - `w4014_direct_exact` (`[0x80B3]`) & `w4014_pred_exact` (`[(0x80B1, 0x80B3)]`, `0x80B1: LDA #$02`, `0x80B3: STA $4014`);
     - `w4014_indexed_exact` (`[0xF393, 0xF39B]`), `w4015_direct_exact` (12 sites), `w4015_indexed_exact` (`[0xF393, 0xF39B]`).
   - `cfgNode_shapeAt_highStack_sound`, `notLiveStackAddr_of_isHighStackAddr_false`, `notLiveStackAddr_of_highStack_safe`: reduces `NotLiveStackAddr n.s ta` under `StackInv n` and `0xDC < n.s.toNat` to `n.x.toNat ≤ 0xA8` at `highStackAbsXSites` and `isHighStackAddr = false` at `highStackIywSites`.

## Build & Axiom Audit

- Command: `lake build NesMario.Proofs.EffectiveAddr`
- Result: `EXIT=0` (`Built NesMario.Proofs.EffectiveAddr (79s)`, `Build completed successfully (123 jobs).`, total elapsed `1m21s`).
- `#print axioms` (`mayHitWatched_of_watchedAddr`, `cpuTick_watched_preserved_of_not_routeStoreSite`, `notLiveStackAddr_of_highStack_safe`, `highStack_absX_exact`, `highStack_iyw_exact`, `w4014_pred_exact`): zero `sorryAx`; only `[propext, Classical.choice, Quot.sound]` plus explicit `native_decide` kernel witnesses.
