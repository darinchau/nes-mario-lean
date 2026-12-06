# 129 — Dispatch table `.dd2` fix, TAS baseline audit, and 1P frame route invariant

## Scope

Focusing on 1-player mode (`NumberOfPlayers` at `$077A` = `0`), this round completed two milestones toward a full machine optimality proof:
1. Fixing the two over-long `JumpEngine` dispatch tables using exact `.dd2` listing lengths, regenerating downstream static bounds/call-graph modules, and auditing all 17,868 frames of `happylee_4m54_032_official.fm2`.
2. Formalizing multi-tick 1P CPU register/RAM preservation (`NesMario/Proofs/CpuRegs.lean`) and proving exact `tickN` transitions for `TransposePlayers` skip and all five 1P route-writer blocks, assembled into `onePlayerFrameRouteInvariant` (`NesMario/Bounds/RouteOnePlayer.lean`).

No global `hdyn`, `hoff`/`hstore`/`hrmw`, or unconditional `Inv` instantiation over all 17,868 frames is claimed yet; those are the next phase.

## Phase 1: `JumpEngine` `.dd2` length fix and HappyLee TAS verification (`ccb5429`)

### Static table & CFG regeneration

- **Exact `.dd2` parser (`tools/jumpengine_tables.py`)**: replaced the `starts`-heuristic `table_length` with `_parse_dd2_table_lengths` cross-checked against PRG ROM bytes, and added `first_wild(prg, site)`.
  - Across `40960` PRG bytes and `18` `jsr JumpEngine` sites, intended dispatch slots dropped from `251` to `247` (of `2304`):
    - `$9743` (`AreaStyleObject@9740`): length `3` (was `5`), first wild `A = 5` (`$0730`), off-table ROM entry `s9743_offtable_rom` at `$BB20`.
    - `$C7A8` (`InitEnemyFrenzy@C7A0`): length `6` (was `8`), first wild `A = 8` (`$0016`), off-table ROM entry `sC7A8_offtable_rom` at `$A060`.
- **Lean & provenance emitters (`tools/jumpengine_lean.py`, `tools/page0_provenance.py`)**: derived table lengths dynamically via `jt.table_length(_prg, s)`, fixed CLI entry handling in `jumpengine_lean.py`, updated totals to `247`, and emitted `s9743_offtable_rom`, `sC7A8_offtable_rom`, and `sXXXX_tight` tight bounds at `first_wild`.
- **Regenerated L6 artifacts & bitmaps**:
  - `NesMario/Bounds/Dispatch.lean`: `18` sites, `247` intended entries.
  - `NesMario/Bounds/DispatchRam.lean`: `333` distinct RAM PCs (`599` slots), `294` reachable (`496` slots).
  - `tools/pc_map.py`: `.cache/smb_starts.bin` and `.cache/allstarts_full.bin` (`10701` instruction starts, `1910` data-directive lines skipped).
  - `NesMario/Bounds/CallGraph.lean`: `163` dispatch edges over `18` sites, removing the two fake `AreaStyleObject@9740` edges (`BumpBlock@BD9B`, `SetHSpd@BAF3`) and two fake `InitEnemyFrenzy@C7A0` edges (`DownJSpr@B8D5`, `GetAreaDataAddrs@9C22`).
  - `NesMario/Bounds/WriterEntry.lean`: `292` lines, `32` theorems, `offTableEntries` length `44`.
  - `NesMario/Bounds/WriterObligation.lean`: `2` sites in-table, `16` off-table obligations.

### 17,868-frame HappyLee TAS baseline audits

Rebuilt native `cynes` auditors (`CYNES_SRC=".cache/cynes" sh tools/cynes_trace/build.sh`) and `.cache/nxt.bin` (`12610` listed lines via `tools/next_map.py`), then verified `happylee_4m54_032_official.fm2` for all `17868` frames:

- `python tools/dispatch_hist.py happylee_4m54_032_official.fm2 --frames 17868`:
  - `AUDIT frames=17868 instr=171367607 min_pc=8000 max_pc=F90C ram=0 io=0 offmap=0 frozen_f=-1`
  - `$9743`: `len=3, max=2, distinct=2, in-table`; `$C7A8`: `len=6, max=3, distinct=3, in-table`; `off-table sites: 0`.
- `AUDIT_COVER=.cache/cover.bin python tools/pc_audit.py happylee_4m54_032_official.fm2 --frames 17868` + `cover_check.py`:
  - `COVER marks=8240`, `verdict: CLEAN: pc stayed in ROM at instruction starts`
  - `blocks=585 executed=477 predicted=584 executed_not_predicted=0`, `writers=29 executed=29`.
- `AUDIT_NEXT=.cache/nxt.bin AUDIT_XFERS=.cache/xfers.bin python tools/pc_audit.py happylee_4m54_032_official.fm2 --frames 17868` + `xfer_check.py`:
  - `XFERS n=2421`, `transfers=2421 intra=738 edge=958 return=603 dispatch=121 interrupt=1 unknown=0`.

## Phase 2: 1P CPU register preservation and multi-tick `FrameRouteInvariant`

### `NesMario/Proofs/CpuRegs.lean`

- Parameterized primitive CPU register projections (`Nes.a`, `Nes.x`, `Nes.y`) with `mk_bus_reg_pres` (`ite_p`, `dmaLoop_p`, `busRead_cpuRegs`, `rawWrite_cpuRegs`) so bus/PPU helper proofs do not stall on bundled record reduction.
- Added `RamM` (RAM preservation across all addressing modes and `branch`) and `RegsM` (`regs` preservation across `rd`, `fetch`, `rdM`, and `addr`), plus operand helpers (`addr_imm_rm`, `addr_zpw_ta`, `addr_abw_ta_rom`, `addr_abr_ta_rom`, `addr_abr_rm_ram`) and flag tests (`setFlag_N_Z_test`, `setFlag_Z_test`, `setFlag_C_Z_test`, `setNZ_Z_test`, `uint8_sub_eq_zero`).
- Proved `TickClean` and single-tick execution lemmas: `cpuTick_pure_linear`, `cpuTick_lda_imm`, `cpuTick_ldx_imm`, `cpuTick_lda_abr_ram`, `cpuTick_cmp_imm`, `cpuTick_sta_abw_ram`, `cpuTick_stx_abw_ram`, `cpuTick_sty_abw_ram`, `cpuTick_sta_zpw`, `cpuTick_inc_abr_ram`, and `cpuTick_branch_exact`.

### `NesMario/Bounds/RouteOnePlayer.lean`

- **1P mode & block hygiene**: `numPlayers` (`$077A`), `IsOnePlayer`, `smb_boot_isOnePlayer` (`native_decide`), and `BlockClean` (`TickClean` for `k` ticks).
- **Verified multi-tick `tickN` transitions on `NesMario.cpuTick`**:
  - `tickN_transposePlayers_1p_skip`: in 1P mode (`numPlayers n.ram = 0`), `TransposePlayers` (`$9282`) takes `3` ticks to branch directly to `$92A9` with `ram` unchanged, never reaching 2P `SwapPlayers` (`$929E`).
  - `tickN_pipe_nextArea`: `1` tick (`$B315 → $B318`), producing `.pipe` `RouteStep` and preserving `numPlayers`.
  - `tickN_nextWorld`: `5` ticks (`$846D → $847B`), producing `.world` `RouteStep` and preserving `numPlayers`.
  - `tickN_goContinue`: `4` ticks (`$830E → $8319`), landing at `⟨n.a.toNat, 0, 0⟩` with `RouteStepOrReset` and preserving `numPlayers`.
  - `tickN_nextArea_flagpole`: `nextAreaTicks n` (`5`, `9`, or `10` ticks via `nextAreaTicks_mem`) from `$B2FD → $B318`, yielding `.flagpole` `RouteStep` and preserving `numPlayers`.
  - `tickN_handlePipeEntry_warp_key` / `tickN_handlePipeEntry_warp_edge` / `tickN_handlePipeEntry_warp_stepOrReset`: `10` ticks (`$DF26 → $DF41`), yielding `⟨n.y.toNat, 0, 0⟩`, graph warp `RouteStep` / `RouteStepOrReset`, and preserving `numPlayers`.
- **Frame assembly (`OnePlayerFrameCase` → `FrameRouteInvariant smbBootState`)**:
  - `OnePlayerBlock` covers the five 1P writer routines plus `initReset` (`onePlayerBlock_routeStepOrReset`).
  - `OnePlayerFrameCase` and `onePlayerFrameRouteInvariant` construct a `FrameRouteInvariant smbBootState` from any 1P invariant `Inv` satisfying `IsOnePlayer` and `OnePlayerFrameCase`, yielding `onePlayer_isOnePlayer`, `onePlayer_walkLaw`, `onePlayer_valid`, and `onePlayer_last_segment_mem_routePaths`.

## Verification

- `lake build NesMario.Bounds.Dispatch NesMario.Bounds.DispatchRam NesMario.Bounds.CallGraph NesMario.Bounds.WriterEntry NesMario.Bounds.WriterObligation NesMario.Bounds.RamPcRefine NesMario.Bounds.Hcov NesMario.Bounds.IndexWriters`: passed (**25 jobs**).
- `lake build NesMario.Proofs.CpuRegs`: passed (**107 jobs**), zero warnings.
- `lake build NesMario.Bounds.RouteOnePlayer`: passed (**111 jobs**), zero warnings in `RouteOnePlayer.lean`.
- Axiom audit (`#print axioms` on `tickN_transposePlayers_1p_skip`, `tickN_nextArea_flagpole`, `tickN_nextWorld`, `tickN_goContinue`, `tickN_handlePipeEntry_warp_edge`, `onePlayerFrameRouteInvariant`, `onePlayer_last_segment_mem_routePaths`): only `[propext, Classical.choice, Quot.sound]` plus the explicit `native_decide` ROM/boot certificates (`NesMario.smb_boot_routeKey_valid`, `NesMario.Bounds.smb_boot_isOnePlayer`, `NesMario.Static.cfgPrg_eq_smbPrg`, and the private `romByte_*` / `romWord_*` bytes); **zero `sorryAx`**.
- Full `lake build` (with `NesMario.lean` and `NesMario/All.lean` updated to import `CpuRegs` and `RouteOnePlayer`): passed (**363 jobs**). `Select-String` for `sorry` in `NesMario/Proofs/CpuRegs.lean` and `NesMario/Bounds/RouteOnePlayer.lean` returned zero matches.

## Next phase obligations

1. **`hdyn`**: close dynamic return PCs and indirect jump `$8E16: jmp ($0006)` over `cfgUnresolved`, plus runtime index bounds ensuring all `JumpEngine` dispatches stay within the `247` `.dd2` entries.
2. **`hoff` / `hstore` / `hrmw`**: formally eliminate dead off-table/unreachable branches and prove that no non-block store/RMW (including indexed/indirect writes) mutates route keys (`$075C`/`$075F`/`$0760`) or `NumberOfPlayers` (`$077A`).
3. **Discharge `Inv` and `OnePlayerFrameCase`**: instantiate `Inv` over reachable 1P frames and prove `BlockClean` / per-frame step bounds so `onePlayerFrameRouteInvariant` holds unconditionally from `smbBootState`.
