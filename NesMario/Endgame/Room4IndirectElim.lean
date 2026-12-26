import NesMario.Proofs.ModeStateClosure
import NesMario.Endgame.Room4ClosureBridge

/-!
# Eliminating All 9 Indirect Stores in Room 4 Gameplay (`Room4IndirectElim`)

Closes the remaining 2/9 `highStackIywSites` (`$871C` `OutputTScr` and `$90DC` `InitializeMemory`)
left open by `Room4ClosureBridge.lean` during World 8-4 Room 4 gameplay
(`OperMode = 1`, `OperMode_Task = 3`, `GameEngineRoutine[8] = PlayerCtrlRoutine $B0E9`).

## Contents

1. **Kernel-checked CFG reachability certificate (`room4IndirectCfgCert_true`)** over
   `cfgNodes`/`cfgEdges` (stopping expansion at `RTS`/`RTI`/`JMP (ind)`/`JSR JumpEngine`;
   verifies all regular `JSR`s carry both callee+fallthrough edges and all `RTS` carry 0 out-edges):
   - Forward CFG from **`0xAEEA` (`GameMode[3]`)** AND from **all 13 `gameEngineTargets`**
     (including `0xB0E9 = PlayerCtrlRoutine`, `GE[8]`) reaches **neither `0x871C` nor `0x90DC`**.
   - Reverse CFG from `0x871C` hits only `[0x86FF]` (`DrawTitleScreen`, `ScreenRoutine[12]`) with
     zero orphans, and ROM bytes at `0x86FF..0x8703` are `AD 70 07 D0 4A` (`LDA $0770; BNE +$4A`).
   - Reverse CFG from `0x90DC` hits only `[0x90CC]` (`InitializeMemory`) with zero orphans, and
     the only static `JSR`/`JMP` callers of `0x90CC` in `cfgNodes` are `[0x802B, 0x8FD1, 0x8FE6]`
     (`ColdBoot`, `TitleMode[0]`, `GameMode[0]`) — none in `GameMode[3]` or any `GameEngineRoutine`.
2. **Symbolic `Bounds.tickN` guard (`drawTitleScreen_skips_if_operMode_nz`)**:
   if `ram[0x0770] ≠ 0` (`OperMode ≠ 0`), executing `DrawTitleScreen` (`$86FF`) skips `$871C`
   in 2 ticks, jumping directly to `$874E`.
3. **Complete 9/9 indirect-store elimination (`allNineIyw_avoids_room4_in_gameplay`)**:
   combines `room4IndirectCfgCert_true` + `Room4ClosureBridge.blockBufIyw_avoids_room4` to
   eliminate ALL 9/9 `highStackIywSites` whenever `n.pc` is in the forward-CFG closure of any
   gameplay entry (`0xAEEA :: gameEngineTargets`, including `0xB0E9` = `GE[8]`).
4. **Refined preservation and `Room4EntryOnly` bridges** (`cpuTick_preserves_room4Bytes_in_gameplay`,
   `cpuTick_preserves_room4Pos_in_gameplay`, `tickN_preserves_room4Pos_in_gameplay`,
   `frameLaw_of_gameplayPosWindow`, `no_entry_before_696_no_indirect`): zero `highStackIywSites`,
   zero `hnot871C`, and zero `hnot90DC` obligations remain!

Note: CFG reachability covers static intra-procedural + callee-entry transfers inside `cfgNodes`;
dynamic return-address / `JumpEngine` integrity remains guarded by `StackClosureInv` /
`DispatchSafe` (as in `ModeStateClosure.lean`).

No `sorry`, no custom `axiom`, no `unsafe`.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace NesMario.Endgame.Room4IndirectElim

open NesMario NesMario.Static NesMario.Bounds NesMario.Proofs
open NesMario.Room4Simulation NesMario.Room4Induction NesMario.Room4EntryOnly
open NesMario.Endgame.Room4ClosureBridge

/-! ## Section 1: Kernel-Checked Gameplay CFG Reachability Certificate -/

/-- All active gameplay CFG entry points: `GameMode[3]` (`$AEEA`) plus all 13
`GameEngineRoutine` targets (including `GE[8] = PlayerCtrlRoutine = $B0E9`). -/
def gameplayEntrySites : List UInt16 :=
  0xAEEA :: gameEngineTargets

private def isCfgStopR4 (pc : UInt16) : Bool :=
  romByteAt pc == 0x60 || romByteAt pc == 0x40 || romByteAt pc == 0x6C ||
    (romByteAt pc == 0x20 && romWordAt (pc + 1) == 0x8E04)

private def buildAdjR4 (rev : Bool) : Array (List UInt16) :=
  Id.run do
    let mut adj : Array (List UInt16) := Array.replicate 32768 []
    for (u, v) in cfgEdges do
      let src := if rev then v else u
      let dst := if rev then u else v
      if src ≥ 0x8000 then
        let idx := src.toNat - 0x8000
        adj := adj.set! idx (dst :: adj[idx]!)
    return adj

/-- Forward reachability over `cfgEdges`, stopping expansion at `RTS`/`RTI`/`JMP (ind)`/`JumpEngine`. -/
def cfgFwdReachR4 (adj : Array (List UInt16)) (start : UInt16) : Array Bool :=
  Id.run do
    let mut vis : Array Bool := Array.replicate 32768 false
    if start < 0x8000 then return vis
    vis := vis.set! (start.toNat - 0x8000) true
    let mut q : List UInt16 := [start]
    for _ in List.range 12000 do
      match q with
      | [] => break
      | u :: rest =>
        q := rest
        if !isCfgStopR4 u && u ≥ 0x8000 then
          for v in adj[u.toNat - 0x8000]! do
            if v ≥ 0x8000 then
              let idx := v.toNat - 0x8000
              if !vis[idx]! then
                vis := vis.set! idx true
                q := v :: q
    return vis

private def cfgRevReachR4 (radj : Array (List UInt16)) (start : UInt16) (stops : List UInt16) :
    List UInt16 × List UInt16 :=
  Id.run do
    let mut vis : Array Bool := Array.replicate 32768 false
    let mut hits : List UInt16 := []
    let mut orphans : List UInt16 := []
    if start < 0x8000 then return ([], [start])
    vis := vis.set! (start.toNat - 0x8000) true
    let mut q : List UInt16 := [start]
    for _ in List.range 12000 do
      match q with
      | [] => break
      | v :: rest =>
        q := rest
        if stops.contains v then
          if !hits.contains v then hits := v :: hits
        else
          let preds := (radj[v.toNat - 0x8000]!).filter (fun u => !isCfgStopR4 u)
          if preds.isEmpty then
            if !orphans.contains v then orphans := v :: orphans
          else
            for u in preds do
              if u ≥ 0x8000 then
                let idx := u.toNat - 0x8000
                if !vis[idx]! then
                  vis := vis.set! idx true
                  q := u :: q
    return (hits, orphans)

/-- Static forward-CFG reachability predicate from `entry` to `pc`. -/
def inGameplayCfg (entry pc : UInt16) : Bool :=
  let vis := cfgFwdReachR4 (buildAdjR4 false) entry
  pc ≥ 0x8000 && vis[pc.toNat - 0x8000]!

private def inReachVis (vis : Array Bool) (pc : UInt16) : Bool :=
  pc ≥ 0x8000 && vis[pc.toNat - 0x8000]!

/-- Combined kernel-checked CFG certificate excluding `$871C` (`OutputTScr`) and `$90DC`
(`InitializeMemory`) from `GameMode[3]` (`$AEEA`) and all 13 `GameEngineRoutine` targets
(including `GE[8] = PlayerCtrlRoutine = $B0E9`). -/
def checkRoom4IndirectCfg : Bool :=
  let fadj := buildAdjR4 false
  let radj := buildAdjR4 true
  let jsrOk := cfgNodes.all fun pc =>
    if romByteAt pc == 0x20 && romWordAt (pc + 1) != 0x8E04 then
      let out := fadj[pc.toNat - 0x8000]!
      out.contains (pc + 3) && out.contains (romWordAt (pc + 1))
    else if romByteAt pc == 0x60 then
      (fadj[pc.toNat - 0x8000]!).isEmpty
    else true
  let ge8Ok := gameEngineTargets[8]! == 0xB0E9
  let gameplayOk := gameplayEntrySites.all fun e =>
    let vis := cfgFwdReachR4 fadj e
    !inReachVis vis 0x871C && !inReachVis vis 0x90DC
  let srNoInitOk := screenRoutineTargets.all fun e =>
    let vis := cfgFwdReachR4 fadj e
    !inReachVis vis 0x90DC
  let rev871c := cfgRevReachR4 radj 0x871C [0x86FF]
  let rev871cOk := rev871c.2.isEmpty && rev871c.1 == [0x86FF]
  let rev90dc := cfgRevReachR4 radj 0x90DC [0x90CC]
  let rev90dcOk := rev90dc.2.isEmpty && rev90dc.1 == [0x90CC]
  let initCallers := cfgNodes.toList.filter fun pc =>
    (romByteAt pc == 0x20 || romByteAt pc == 0x4C) && romWordAt (pc + 1) == 0x90CC
  let initCallersOk := initCallers == [0x802B, 0x8FD1, 0x8FE6]
  let drawGuardBytes :=
    romByteAt 0x86FF == 0xAD && romByteAt 0x8700 == 0x70 && romByteAt 0x8701 == 0x07 &&
    romByteAt 0x8702 == 0xD0 && romByteAt 0x8703 == 0x4A
  let gm3AndGeTablesOk :=
    jeTableTargets 0xAEDF 4 == gameModeTargets &&
    jeTableTargets 0xB04C 13 == gameEngineTargets
  jsrOk && ge8Ok && gameplayOk && srNoInitOk && rev871cOk && rev90dcOk &&
    initCallersOk && drawGuardBytes && gm3AndGeTablesOk

theorem room4IndirectCfgCert_true : checkRoom4IndirectCfg = true := by
  native_decide

theorem gameplay_cfg_ne_871C {entry pc : UInt16}
    (he : entry ∈ gameplayEntrySites) (hr : inGameplayCfg entry pc = true) :
    pc ≠ 0x871C := by
  intro heq; subst heq
  have hc := room4IndirectCfgCert_true
  dsimp only [checkRoom4IndirectCfg] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have h1 := List.all_eq_true.mp hc.1.1.1.1.1.1.2 entry he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  change inReachVis (cfgFwdReachR4 (buildAdjR4 false) entry) 0x871C = true at hr
  rw [h1.1] at hr
  exact absurd hr (by decide)

theorem gameplay_cfg_ne_90DC {entry pc : UInt16}
    (he : entry ∈ gameplayEntrySites) (hr : inGameplayCfg entry pc = true) :
    pc ≠ 0x90DC := by
  intro heq; subst heq
  have hc := room4IndirectCfgCert_true
  dsimp only [checkRoom4IndirectCfg] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have h1 := List.all_eq_true.mp hc.1.1.1.1.1.1.2 entry he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  change inReachVis (cfgFwdReachR4 (buildAdjR4 false) entry) 0x90DC = true at hr
  rw [h1.2] at hr
  exact absurd hr (by decide)

/-! ## Section 2: `DrawTitleScreen` (`$86FF`) Guard During Active Gameplay (`OperMode ≠ 0`) -/

private theorem rom_86FF_bytes :
    romByteAt 0x86FF = 0xAD ∧ romByteAt 0x8700 = 0x70 ∧ romByteAt 0x8701 = 0x07 ∧
    romByteAt 0x8702 = 0xD0 ∧ romByteAt 0x8703 = 0x4A := by
  have hc := room4IndirectCfgCert_true
  dsimp only [checkRoom4IndirectCfg] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  exact ⟨hc.1.2.1.1.1.1, hc.1.2.1.1.1.2, hc.1.2.1.1.2, hc.1.2.1.2, hc.1.2.2⟩

/-- Even if `ScreenRoutine[12]` (`DrawTitleScreen`, `$86FF`) were entered with `OperMode ≠ 0`
(`ram[0x0770] ≠ 0`), it immediately branches to `$874E` in 2 ticks without reaching `$871C`. -/
theorem drawTitleScreen_skips_if_operMode_nz (n : Nes) (hc : LocalClean n)
    (hpc : n.pc = 0x86FF) (hmode : n.ram.get! 0x0770 ≠ 0) :
    (tickN 2 n).pc = 0x874E ∧ (tickN 2 n).ram = n.ram := by
  obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := rom_86FF_bytes
  have hraw_fz : ∀ (s : Nes) (a : UInt16), a ≠ 0x4015 → (rawRead s a).1.frozen = s.frozen := by
    intro s a hne
    change (poll (Ppu.tick { (readCpu (ppu3pre (apuTick s)) a).1 with openBus := _ })).frozen = s.frozen
    dsimp only [poll]; rw [Ppu_tick_frozen]; change (readCpu (ppu3pre (apuTick s)) a).1.frozen = s.frozen
    rw [readCpu_frozen_ne _ a hne]; unfold ppu3pre; rw [Ppu_tick_frozen, Ppu_tick_frozen]; rfl
  have hraw_dma : ∀ (s : Nes) (a : UInt16), (rawRead s a).1.dmaPending = s.dmaPending := by
    intro s a
    change (poll (Ppu.tick { (readCpu (ppu3pre (apuTick s)) a).1 with openBus := _ })).dmaPending = s.dmaPending
    dsimp only [poll]; rw [Ppu_tick_dmaPending]; change (readCpu (ppu3pre (apuTick s)) a).1.dmaPending = s.dmaPending
    rw [readCpu_dmaPending]; unfold ppu3pre; rw [Ppu_tick_dmaPending, Ppu_tick_dmaPending]; rfl
  have hbus_fz : ∀ (s : Nes) (a : UInt16), s.dmaPending = false → a ≠ 0x4015 →
      (busRead s a).1.frozen = s.frozen := by
    intro s a hd hne; unfold busRead; simp only [hd, Bool.false_eq_true, ↓reduceIte]; exact hraw_fz s a hne
  have hbus_dma : ∀ (s : Nes) (a : UInt16), s.dmaPending = false →
      (busRead s a).1.dmaPending = false := by
    intro s a hd; unfold busRead; simp only [hd, Bool.false_eq_true, ↓reduceIte]; rw [hraw_dma, hd]
  have hbus_ram : ∀ (s : Nes) (a : UInt16), s.dmaPending = false → (busRead s a).1.ram = s.ram := by
    intro s a hd; exact busRead_ram s a
  have h1_step : (cpuTick.run n).2 =
      let (opc, ft1) := fetch.run n
      let (_, s1) := (addr (opTable[opc.toNat]!.2)).run ft1
      let (_, s2) := (exec (opTable[opc.toNat]!.1)).run s1
      if s2.nmiDelay then (interrupt.run s2).2 else s2 := by
    have hf : n.frozen = false := hc.2.1
    unfold cpuTick
    simp only [StateT.run_bind, StateT.run_get, bindId, pureId, hf, Bool.false_eq_true, ↓reduceIte]
    cases hft : fetch.run n with
    | mk opc ft1 =>
      dsimp only
      cases ha : (addr opTable[opc.toNat]!.2).run ft1 with
      | mk _ s1 =>
        dsimp only
        cases he : (exec opTable[opc.toNat]!.1).run s1 with
        | mk _ s2 =>
          dsimp only
          cases hnd : s2.nmiDelay <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl
  have hop1 : opTable[(romByteAt n.pc).toNat]! = (.LDA, .abr) := by
    rw [hpc, hb0]; exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  have hw1 : romWordAt (n.pc + 1) = 0x0770 := by
    rw [hpc]; unfold romWordAt; rw [show (0x86FF : UInt16) + 1 = 0x8700 by decide,
      show (0x8700 : UInt16) + 1 = 0x8701 by decide, hb1, hb2]; decide
  have hft1_val : (fetch.run n).1 = romByteAt n.pc := fetch_eq_romByteAt n (by rw [hpc]; decide) hc.1
  have hft1_pc : (fetch.run n).2.pc = n.pc + 1 := fetch_run_pc n
  have hft1_prg : (fetch.run n).2.prg = smbPrg := (fetch_run_prg n).trans hc.1
  have hft1_fz : (fetch.run n).2.frozen = false := by
    change (busRead { n with pc := n.pc + 1 } n.pc).1.frozen = false
    rw [hbus_fz { n with pc := n.pc + 1 } n.pc hc.2.2.1 (by rw [hpc]; decide)]; exact hc.2.1
  have hft1_dma : (fetch.run n).2.dmaPending = false := by
    change (busRead { n with pc := n.pc + 1 } n.pc).1.dmaPending = false
    exact hbus_dma { n with pc := n.pc + 1 } n.pc hc.2.2.1
  have hft1_q : NmiQuiet (fetch.run n).2 := by
    change NmiQuiet (busRead { n with pc := n.pc + 1 } n.pc).1
    exact busRead_nmiQuiet _ n.pc hc.2.2.2
  have hfetch_cl : ∀ (s : Nes), s.prg = smbPrg → s.pc ≥ 0x8000 → s.frozen = false → s.dmaPending = false → NmiQuiet s →
      (fetch.run s).2.pc = s.pc + 1 ∧ (fetch.run s).2.prg = smbPrg ∧
      (fetch.run s).2.frozen = false ∧ (fetch.run s).2.dmaPending = false ∧ NmiQuiet (fetch.run s).2 := by
    intro s hp hsp hf hd hq
    refine ⟨fetch_run_pc s, (fetch_run_prg s).trans hp, ?_, ?_, ?_⟩
    · change (busRead { s with pc := s.pc + 1 } s.pc).1.frozen = false
      rw [hbus_fz { s with pc := s.pc + 1 } s.pc hd (by intro he; rw [he] at hsp; exact absurd hsp (by decide))]; exact hf
    · change (busRead { s with pc := s.pc + 1 } s.pc).1.dmaPending = false
      exact hbus_dma { s with pc := s.pc + 1 } s.pc hd
    · change NmiQuiet (busRead { s with pc := s.pc + 1 } s.pc).1
      exact busRead_nmiQuiet _ s.pc hq
  obtain ⟨o1, ft1, hft1⟩ : ∃ o1 ft1, fetch.run n = (o1, ft1) := ⟨_, _, rfl⟩
  rw [hft1] at hft1_val hft1_pc hft1_prg hft1_fz hft1_dma hft1_q
  obtain ⟨o2, ft2, hft2⟩ : ∃ o2 ft2, fetch.run ft1 = (o2, ft2) := ⟨_, _, rfl⟩
  have hf2 := hfetch_cl ft1 hft1_prg (by rw [hft1_pc, hpc]; decide) hft1_fz hft1_dma hft1_q
  rw [hft2] at hf2
  obtain ⟨o3, ft3, hft3⟩ : ∃ o3 ft3, fetch.run ft2 = (o3, ft3) := ⟨_, _, rfl⟩
  have hf3 := hfetch_cl ft2 hf2.2.1 (by rw [hf2.1, hft1_pc, hpc]; decide) hf2.2.2.1 hf2.2.2.2.1 hf2.2.2.2.2
  rw [hft3] at hf3
  have hta1 : ((addr .abw).run ft1).2.ta = 0x0770 := by
    have := postFetch_addr_abw_ta n hc.1 (by rw [hpc]; decide) (by rw [hpc]; decide)
    rw [hft1] at this; rw [this, hw1]
  have hram_m : ((addr .abw).run ft1).2.ram = n.ram := by
    rw [addr_run_ram, show n.ram = ft1.ram by rw [← fetch_run_ram n, hft1]]
  have hm_eq : (addr .abw).run ft1 = ((), { ft3 with ta := o2.toUInt16 ||| (o3.toUInt16 <<< 8) }) := by
    change (mAbw.run ft1) = _
    unfold mAbw; rw [StateT.run_bind, bindId, hft2]; dsimp only
    rw [StateT.run_bind, bindId, hft3]; dsimp only
    rfl
  obtain ⟨m, hm⟩ : ∃ m, (addr .abw).run ft1 = m := ⟨_, rfl⟩
  have hm_fz : m.2.frozen = false := by
    rw [← hm, hm_eq]; exact hf3.2.2.1
  have hm_dma : m.2.dmaPending = false := by
    rw [← hm, hm_eq]; exact hf3.2.2.2.1
  have hm_q : NmiQuiet m.2 := by
    rw [← hm, hm_eq]; exact hf3.2.2.2.2
  have hm_pc : m.2.pc = 0x8702 := by
    rw [← hm, hm_eq]; change ft3.pc = 0x8702; rw [hf3.1, hf2.1, hft1_pc, hpc]; decide
  have hm_prg : m.2.prg = smbPrg := by
    rw [← hm, hm_eq]; exact hf3.2.1
  rw [hm] at hta1 hram_m
  have hbind : addr .abr = (addr .abw >>= fun _ => do let a ← getTa; rdM a) := rfl
  obtain ⟨u1, s1, hs1⟩ : ∃ u1 s1, (addr .abr).run ft1 = (u1, s1) := ⟨_, _, rfl⟩
  have hs1_eq : s1 = { (busRead m.2 m.2.ta).1 with rm := (busRead m.2 m.2.ta).2 } := by
    have hs1' : ((addr .abr).run ft1).2 = s1 := by rw [hs1]
    rw [← hs1', hbind, StateT.run_bind, bindId, hm, StateT.run_bind, bindId]
    rfl
  have hrm1 : s1.rm = n.ram.get! 0x0770 := by
    rw [hs1_eq]; dsimp only; rw [hta1, busRead_ram_val _ _ (by decide), hram_m]; rfl
  have hs1_fz : s1.frozen = false := by
    rw [hs1_eq]; dsimp only; rw [hbus_fz _ _ hm_dma (by rw [hta1]; decide)]; exact hm_fz
  have hs1_dma : s1.dmaPending = false := by
    rw [hs1_eq]; dsimp only; exact hbus_dma _ _ hm_dma
  have hs1_q : NmiQuiet s1 := by
    rw [hs1_eq]; exact busRead_nmiQuiet m.2 m.2.ta hm_q
  have hs1_pc : s1.pc = 0x8702 := by
    rw [hs1_eq]; change (busRead m.2 m.2.ta).1.pc = 0x8702
    rw [busRead_pc, hm_pc]
  have hs1_prg : s1.prg = smbPrg := by
    rw [hs1_eq]; change (busRead m.2 m.2.ta).1.prg = smbPrg
    exact (busRead_prg m.2 m.2.ta).trans hm_prg
  have hs1_ram : s1.ram = n.ram := by
    rw [hs1_eq]; change (busRead m.2 m.2.ta).1.ram = n.ram
    rw [hbus_ram _ _ hm_dma, hram_m]
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  have hn1_eq : n1 = { s1 with a := s1.rm, p := setNZ s1.p s1.rm } := by
    rw [← hn1, h1_step, hft1]
    dsimp only at hft1_val ⊢
    rw [hft1_val, hop1]; dsimp only; rw [hs1]
    have hnd : s1.nmiDelay = false := hs1_q.2.2.2
    change (if ({ s1 with a := s1.rm, p := setNZ s1.p s1.rm } : Nes).nmiDelay then _ else _) = _
    simp [hnd]
  have hp_z : (n1.p &&& Flag.Z) = 0 := by
    rw [hn1_eq]; dsimp only; rw [hrm1]
    have hv_b : (n.ram.get! 0x0770 == 0) = false := beq_eq_false_iff_ne.mpr hmode
    unfold setNZ Flag.Z Flag.N
    simp only [hv_b]
    change ((setFlag (s1.p &&& ~~~Flag.Z) Flag.N (n.ram.get! 0x0770 &&& 0x80 != 0)) &&& 0x02) = 0
    unfold setFlag Flag.Z Flag.N
    by_cases hsign : (n.ram.get! 0x0770 &&& 0x80 != 0) = true
    · simp only [hsign, ↓reduceIte]
      apply UInt8.toNat.inj; rw [UInt8.toNat_and, UInt8.toNat_or, UInt8.toNat_and]
      change ((s1.p.toNat &&& 0xFD) ||| 0x80) &&& 0x02 = 0
      simp [Nat.and_or_distrib_right, Nat.and_assoc]
    · simp only [hsign, Bool.false_eq_true, ↓reduceIte]
      apply UInt8.toNat.inj; rw [UInt8.toNat_and, UInt8.toNat_and, UInt8.toNat_and]
      change ((s1.p.toNat &&& 0xFD) &&& 0x7F) &&& 0x02 = 0
      simp [Nat.and_assoc]
  have hpc1 : n1.pc = 0x8702 := by rw [hn1_eq]; exact hs1_pc
  have hram1 : n1.ram = n.ram := by rw [hn1_eq]; exact hs1_ram
  have hcl1 : LocalClean n1 := by
    rw [hn1_eq]; exact ⟨hs1_prg, hs1_fz, hs1_dma, hs1_q⟩
  have hop2 : opTable[(romByteAt n1.pc).toNat]! = (.BNE, .rel) := by
    rw [hpc1, hb3]; exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
  have hbr2 := ModeStep.step_branch n1 hcl1 (by rw [hpc1]; decide) (by rw [hpc1]; decide)
    (by rw [hpc1]; decide) .BNE (by decide) hop2
  have hcond2 : BranchCond .BNE n1.p = true := by
    dsimp [BranchCond]; rw [hp_z]; rfl
  have hstep2 : tickN 2 n = (cpuTick.run n1).2 := by
    rw [show (2 : Nat) = 1 + 1 by rfl, tickN_succ, hn1, show tickN 1 n1 = (cpuTick.run n1).2 by simp [tickN]]
  rw [hstep2]
  refine ⟨?_, ?_⟩
  · rw [hbr2.1, ite_eq_left hcond2, hpc1, show (0x8702 : UInt16) + 1 = 0x8703 by decide, hb4]; decide
  · rw [hbr2.2.2.2.2.2.2.1, hram1]

/-! ## Section 3: Complete 9/9 Indirect-Store Elimination in Gameplay -/

/-- **All 9/9 `highStackIywSites` are provably disjoint from all 9 Room 4 bytes** at every
PC in the forward-CFG closure of any gameplay entry (`0xAEEA` or any of the 13
`GameEngineRoutine` entries, including `GE[8] = PlayerCtrlRoutine = $B0E9`). -/
theorem allNineIyw_avoids_room4_in_gameplay (n : Nes) (hw : IywPtrSafeWeak n)
    {entry : UInt16} (he : entry ∈ gameplayEntrySites) (hr : inGameplayCfg entry n.pc = true)
    (hmem : n.pc ∈ highStackIywSites) :
    iyTarget n < 0x2000 → ∀ t ∈ room4NineAddrs, (iyTarget n &&& 0x7FF).toNat ≠ t.toNat := by
  have hc := highStackIyw_partition_cert
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hpart := List.all_eq_true.mp hc.1.1.1.2 n.pc hmem
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hpart
  rcases hpart with (h871c | h90dc) | hbb
  · exact absurd h871c (gameplay_cfg_ne_871C he hr)
  · exact absurd h90dc (gameplay_cfg_ne_90DC he hr)
  · exact blockBufIyw_avoids_room4 n hw hbb

/-- **9-byte Room 4 preservation in gameplay with ALL 9/9 indirect sites eliminated**
(no `hnot871C`, no `hnot90DC`, no `highStackIywSites` hypothesis!). -/
theorem cpuTick_preserves_room4Bytes_in_gameplay (n : Nes) (h : StackInv n) (hw : IywPtrSafeWeak n)
    {entry : UInt16} (he : entry ∈ gameplayEntrySites) (hr : inGameplayCfg entry n.pc = true)
    (hnot : n.pc ∉ wRoom4DirectSites)
    (hidx : n.pc ∈ wRoom4ZpIndexedSites ∨ n.pc ∈ wRoom4AbsIndexedSites →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → ∀ t ∈ room4NineAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat)
    (hiyw_ta : n.pc ∈ blockBufIywSites →
      ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta = iyTarget n) :
    Room4Eq n.ram (NesMario.cpuTick.run n).2.ram :=
  cpuTick_preserves_room4Bytes_of_weak n h hw hnot
    (gameplay_cfg_ne_871C he hr) (gameplay_cfg_ne_90DC he hr) hidx hiyw_ta

/-- **3-byte Room 4 position preservation in gameplay with ALL 9/9 indirect sites eliminated.** -/
theorem cpuTick_preserves_room4Pos_in_gameplay (n : Nes) (h : StackInv n) (hw : IywPtrSafeWeak n)
    {entry : UInt16} (he : entry ∈ gameplayEntrySites) (hr : inGameplayCfg entry n.pc = true)
    (hnot : n.pc ∉ wRoom4PosDirectSites)
    (hidx : n.pc ∈ wRoom4ZpIndexedSites ∨ n.pc ∈ wRoom4PosAbsIndexedSites →
      let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
      ta < 0x2000 → ∀ t ∈ room4PosAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat)
    (hiyw_ta : n.pc ∈ blockBufIywSites →
      ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta = iyTarget n) :
    Room4PosEq n.ram (NesMario.cpuTick.run n).2.ram := by
  refine cpuTick_preserves_room4Pos_outside n h hnot ?_
  intro hcase
  rcases hcase with hzp | hab | hind
  · exact hidx (Or.inl hzp)
  · exact hidx (Or.inr hab)
  · have hc := highStackIyw_partition_cert
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hpart := List.all_eq_true.mp hc.1.1.1.2 n.pc hind
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hpart
    rcases hpart with (h871c | h90dc) | hbb
    · exact absurd h871c (gameplay_cfg_ne_871C he hr)
    · exact absurd h90dc (gameplay_cfg_ne_90DC he hr)
    · dsimp only
      rw [hiyw_ta hbb]
      intro hlt t ht
      refine blockBufIyw_avoids_room4 n hw hbb hlt t ?_
      simp only [room4PosAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht
      simp only [room4NineAddrs, List.mem_cons, List.not_mem_nil, or_false]
      rcases ht with rfl | rfl | rfl <;> simp

private theorem tickN_succ_r' (k : Nat) (s : Nes) :
    Bounds.tickN (k + 1) s = (NesMario.cpuTick.run (Bounds.tickN k s)).2 := by
  induction k generalizing s with
  | zero => simp [Bounds.tickN]
  | succ k' ih =>
    rw [tickN_succ (k' + 1) s, ih (NesMario.cpuTick.run s).2, ← tickN_succ k' s]

/-- Multi-tick position preservation in gameplay with zero indirect-store assumptions. -/
theorem tickN_preserves_room4Pos_in_gameplay (k : Nat) (n : Nes) (hsz : n.ram.size = 2048)
    (hstep : ∀ j < k,
      let s := Bounds.tickN j n
      StackInv s ∧ IywPtrSafeWeak s ∧
      (∃ entry ∈ gameplayEntrySites, inGameplayCfg entry s.pc = true) ∧
      s.pc ∉ wRoom4PosDirectSites ∧
      (s.pc ∈ wRoom4ZpIndexedSites ∨ s.pc ∈ wRoom4PosAbsIndexedSites →
        let ta := ((addr (staticMode s.pc)).run (fetch.run s).2).2.ta
        ta < 0x2000 → ∀ t ∈ room4PosAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat) ∧
      (s.pc ∈ blockBufIywSites →
        ((addr (staticMode s.pc)).run (fetch.run s).2).2.ta = iyTarget s)) :
    Room4PosEq n.ram (Bounds.tickN k n).ram := by
  induction k with
  | zero => exact room4PosEq_of_eq hsz rfl
  | succ k' ih =>
    have ihk := ih (fun j hj => hstep j (by omega))
    obtain ⟨hinv, hw, ⟨entry, he, hr⟩, hnot, hidx, hta⟩ := hstep k' (by omega)
    have hcur := cpuTick_preserves_room4Pos_in_gameplay (Bounds.tickN k' n) hinv hw he hr hnot hidx hta
    rw [tickN_succ_r']
    exact room4PosEq_trans ihk hcur

/-! ## Section 4: `Room4EntryOnly` Bridge with 0/9 Indirect Stores Remaining -/

/-- Like `Room4ClosureBridge.PosWindowCert`, but with ALL 9/9 `highStackIywSites` eliminated
by `IywPtrSafeWeak` + `gameplayEntrySites` forward-CFG reachability. -/
structure GameplayPosWindowCert (m : Nes) (pad : UInt8) (k1 k2 k3 : Nat) : Prop where
  step_eq : NesMario.step pad m = Bounds.tickN (k1 + k2 + k3) m
  ram_sz : m.ram.size = 2048
  mid_sz : (Bounds.tickN k2 (Bounds.tickN k1 m)).ram.size = 2048
  pre_safe : ∀ j < k1,
    let s := Bounds.tickN j m
    StackInv s ∧ IywPtrSafeWeak s ∧
    (∃ entry ∈ gameplayEntrySites, inGameplayCfg entry s.pc = true) ∧
    s.pc ∉ wRoom4PosDirectSites ∧
    (s.pc ∈ wRoom4ZpIndexedSites ∨ s.pc ∈ wRoom4PosAbsIndexedSites →
      let ta := ((addr (staticMode s.pc)).run (fetch.run s).2).2.ta
      ta < 0x2000 → ∀ t ∈ room4PosAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat) ∧
    (s.pc ∈ blockBufIywSites →
      ((addr (staticMode s.pc)).run (fetch.run s).2).2.ta = iyTarget s)
  move_eq :
    let sPre := Bounds.tickN k1 m
    let sMid := Bounds.tickN k2 sPre
    let sEnd := Bounds.tickN k3 sMid
    x24 sMid.ram = movePos (Smb.r8 sEnd.ram 0x57) (Smb.r8 sPre.ram 0x6D)
      (Smb.r8 sPre.ram 0x86) (Smb.r8 sPre.ram 0x400)
  post_safe : ∀ j < k3,
    let s := Bounds.tickN j (Bounds.tickN k2 (Bounds.tickN k1 m))
    StackInv s ∧ IywPtrSafeWeak s ∧
    (∃ entry ∈ gameplayEntrySites, inGameplayCfg entry s.pc = true) ∧
    s.pc ∉ wRoom4PosDirectSites ∧
    (s.pc ∈ wRoom4ZpIndexedSites ∨ s.pc ∈ wRoom4PosAbsIndexedSites →
      let ta := ((addr (staticMode s.pc)).run (fetch.run s).2).2.ta
      ta < 0x2000 → ∀ t ∈ room4PosAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat) ∧
    (s.pc ∈ blockBufIywSites →
      ((addr (staticMode s.pc)).run (fetch.run s).2).2.ta = iyTarget s)

private theorem toPosWindowCert {m : Nes} {pad : UInt8} {k1 k2 k3 : Nat}
    (c : GameplayPosWindowCert m pad k1 k2 k3) :
    PosWindowCert m pad k1 k2 k3 := by
  have hconv : ∀ (s : Nes),
      IywPtrSafeWeak s →
      (∃ entry ∈ gameplayEntrySites, inGameplayCfg entry s.pc = true) →
      (s.pc ∈ wRoom4ZpIndexedSites ∨ s.pc ∈ wRoom4PosAbsIndexedSites →
        let ta := ((addr (staticMode s.pc)).run (fetch.run s).2).2.ta
        ta < 0x2000 → ∀ t ∈ room4PosAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat) →
      (s.pc ∈ blockBufIywSites →
        ((addr (staticMode s.pc)).run (fetch.run s).2).2.ta = iyTarget s) →
      (s.pc ∈ wRoom4ZpIndexedSites ∨ s.pc ∈ wRoom4PosAbsIndexedSites ∨
       s.pc ∈ highStackIywSites →
        let ta := ((addr (staticMode s.pc)).run (fetch.run s).2).2.ta
        ta < 0x2000 → ∀ t ∈ room4PosAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat) := by
    intro s hw ⟨entry, he, hr⟩ hidx hta hcase
    rcases hcase with hzp | hab | hind
    · exact hidx (Or.inl hzp)
    · exact hidx (Or.inr hab)
    · have hc := highStackIyw_partition_cert
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hpart := List.all_eq_true.mp hc.1.1.1.2 s.pc hind
      simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hpart
      rcases hpart with (h871c | h90dc) | hbb
      · exact absurd h871c (gameplay_cfg_ne_871C he hr)
      · exact absurd h90dc (gameplay_cfg_ne_90DC he hr)
      · dsimp only
        rw [hta hbb]
        intro hlt t ht
        refine blockBufIyw_avoids_room4 s hw hbb hlt t ?_
        simp only [room4PosAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht
        simp only [room4NineAddrs, List.mem_cons, List.not_mem_nil, or_false]
        rcases ht with rfl | rfl | rfl <;> simp
  exact {
    step_eq := c.step_eq
    ram_sz := c.ram_sz
    mid_sz := c.mid_sz
    pre_safe := fun j hj => by
      obtain ⟨hi, hw, hgr, hn, hidx, hta⟩ := c.pre_safe j hj
      exact ⟨hi, hn, hconv _ hw hgr hidx hta⟩
    move_eq := c.move_eq
    post_safe := fun j hj => by
      obtain ⟨hi, hw, hgr, hn, hidx, hta⟩ := c.post_safe j hj
      exact ⟨hi, hn, hconv _ hw hgr hidx hta⟩
  }

/-- Derives `Room4Induction.FrameLaw` from `GameplayPosWindowCert` (0/9 indirect stores left). -/
theorem frameLaw_of_gameplayPosWindow {m : Nes} {pad : UInt8} {k1 k2 k3 : Nat}
    (c : GameplayPosWindowCert m pad k1 k2 k3) :
    Room4Induction.FrameLaw m pad :=
  frameLaw_of_posWindow (toPosWindowCert c)

/-- **Room 4 lower bound (`696 ≤ n`) with ALL 9/9 indirect stores eliminated.** -/
theorem no_entry_before_696_no_indirect (entry : Nes) (pad : Nat → UInt8) {n pos i row : Nat}
    (e : EntryOk entry)
    (hwin : ∀ t, ∃ k1 k2 k3, GameplayPosWindowCert (machine entry pad t) (pad t) k1 k2 k3)
    (hlocal : ∀ t,
      Smb.r8 (NesMario.step (pad t) (machine entry pad t)).ram 0x6D ≤ 254 ∧
      2048 ≤ X24 (NesMario.step (pad t) (machine entry pad t)) ∧
      velocity (NesMario.step (pad t) (machine entry pad t)) ≤ 24 * 256)
    (hAt : Room4SpeedLaw.AtEntry (machine entry pad))
    (hStep : Room4SpeedLaw.Step (machine entry pad) n)
    (contact : pos = X24 (machine entry pad n))
    (hi : WaterRoom.SideIndex i) (hit : ((pos / 256 + Bounds.xA i) / 16, row) ∈ WaterRoom.pipeBottoms) :
    696 ≤ n :=
  no_entry_before_696_of_closure entry pad e
    (fun t => let ⟨k1, k2, k3, hc⟩ := hwin t; ⟨k1, k2, k3, toPosWindowCert hc⟩)
    hlocal hAt hStep contact hi hit

#print axioms room4IndirectCfgCert_true
#print axioms gameplay_cfg_ne_871C
#print axioms gameplay_cfg_ne_90DC
#print axioms drawTitleScreen_skips_if_operMode_nz
#print axioms allNineIyw_avoids_room4_in_gameplay
#print axioms cpuTick_preserves_room4Bytes_in_gameplay
#print axioms cpuTick_preserves_room4Pos_in_gameplay
#print axioms tickN_preserves_room4Pos_in_gameplay
#print axioms frameLaw_of_gameplayPosWindow
#print axioms no_entry_before_696_no_indirect

end NesMario.Endgame.Room4IndirectElim
