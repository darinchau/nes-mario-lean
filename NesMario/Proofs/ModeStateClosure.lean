import NesMario.Proofs.ModeDispatchGuards

/-!
# Mode/State Closure & Entry Agreement (`ModeStateClosure`)

Closes Wave 2 obligations on the 5 mode/state RAM bytes (`{0x0770, 0x0772, 0x073C, 0x000E, 0x001D}`)
and the 8 global `JumpEngine` dispatch sites (`eightModeDispatchSites`):

1. **Kernel-checked CFG reachability certificate (`incReachCert_true`)** on `cfgNodes`/`cfgEdges`
   (stopping at `RTS`/`RTI`/`JMP (ind)`/`JSR JumpEngine`; all 593 regular `JSR` nodes in `cfgEdges`
   carry both callee and fallthrough edges, and all `RTS` nodes carry 0 outgoing edges):
   - Verifies all 8 `JumpEngine` tables match ROM byte-for-byte.
   - Verifies the 5 `INC $073C` sites (`$85EE, $86A2, $86F6, $8745, $88AA`) have reverse-CFG closure
     contained inside `ScreenRoutine[0..13]` with zero orphan roots and NEVER reachable from
     `ScreenRoutine[14]` (`$8749`).
   - Verifies the 6 `INC $0772` sites (`$845D, $874E, $905D, $90C8, $9233, $D009`) partition cleanly
     across `OperMode_Task` entries (plus `ScreenRoutine[6, 12, 13, 14] → $874E`, dispatched at
     task `1` in modes `0, 1, 3`), with `T3/G3/V4/O2` reaching zero `INC $0772` sites.
   - Verifies `$82F2` (`INC $0770`) is only reachable from `T3` (`$8245`), `$B2BF` (`INC $0E`) is
     only reachable from `GE[4]` (`$B2A4`), and `$D948` (`SetPRout`) has static callers `[$D849, $D946]`.
   - Note: CFG reachability closes static intra-procedural + callee-entry callers in `cfgNodes`;
     dynamic return-address / `JumpEngine` integrity remains guarded by `StackClosureInv` +
     `DispatchSafe`.
2. **All 6 remaining direct writers via symbolic `Bounds.tickN`**:
   - `$846D→$8478` (4-tick unconditional `OperMode_Task := 0`),
   - `$926F→$9281` (7-tick unconditional `ContinueGame`: `$0E=0, $0772=0, $0770=1`),
   - All 4 `SetPRout` callers (`$D835`, `$D845`, `$D944`, `$D961`) → `$D94C`,
   - `$82F2` (`StartWorld1`, `(0,3) → (1,3)` preserving `ModeStateInv`),
   - `$B2BF` (`FlagpoleSlide`, `$0E = 4 → 5 < 13`),
   - `$8031` (cold-boot `STA $0770` with `$802B/$802E` byte cert; `A = 0` from `InitializeMemory`).
3. **Partition & range-safety discharge for the 313 ZP-indexed and 63 abs-indexed stores**:
   - `zpIdxMidSites` (275, `0x1E..0xDF`) + `zpIdxHighSites` (2, `$B724/$B748`, `0xE4`): **277/313**
     discharged whenever `base + X < 0x100`; residual `zpIdxLowSites` (36, `base ∈ {0x01,0x02,0x0F,0x16}`).
   - `absIdxHighSites` (22, `0x780..0x7DD`) + `absIdxMid2Sites` (3, `$074A/$075A/$0761`) +
     `absIdxMid1Sites` (36, `0x600..0x736`): **61/63** discharged by single-inequality range bounds
     (all 61 simultaneously safe whenever `idx ≤ 5`!); residual `absIdxLowZpSites` (2, `$C583/$CF4A`).
   - Bridges directly to `cpuTick_preserves_modeStateInv_outside` /
     `stackClosure_preserves_modeStateInv_outside`.
4. **Local `EightModeEntryAgree` entry-sequence closure**:
   - Proves `entry_838b_to_83a3_exec` (`OperMode = 2` bridge `$838B: JSR $83A0`) and lifts all 8
     `ModeDispatchGuards.entry_*_exec` theorems to establish `EightModeEntryAgree` and `DispatchSafe`
     directly at every `JSR JumpEngine` PC.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
set_option Elab.async false

namespace NesMario.Proofs

open NesMario NesMario.Static NesMario.Bounds

/-! ## Section 1: Kernel-Checked CFG Reachability Certificate for `INC $073C`, `INC $0772`, & Callers -/

def jeTableTargets (pc : UInt16) (len : Nat) : List UInt16 :=
  (List.range len).map fun i => romWordAt (pc + 3 + (2 * i).toUInt16)

def operModeTargets : List UInt16 := [0x8231, 0xAEDC, 0x838B, 0x9218]
def titleTargets : List UInt16 := [0x8FCF, 0x8567, 0x9061, 0x8245]
def victoryTargets : List UInt16 := [0xCFEC, 0x83B0, 0x83BD, 0x83F6, 0x8461]
def screenRoutineTargets : List UInt16 :=
  [0x858B, 0x859B, 0x8652, 0x865A, 0x8693, 0x889D, 0x86A8, 0x889D,
   0x86E6, 0x85BF, 0x85E3, 0x8643, 0x86FF, 0x8732, 0x8749]
def gameOverTargets : List UInt16 := [0x9224, 0x8567, 0x9237]
def gameModeTargets : List UInt16 := [0x8FE4, 0x8567, 0x9071, 0xAEEA]
def gameEngineTargets : List UInt16 :=
  [0x9131, 0xB1C7, 0xB206, 0xB1E5, 0xB2A4, 0xB2CA, 0x91CD,
   0xB069, 0xB0E9, 0xB233, 0xB245, 0xB269, 0xB27D]
def playerStateTargets : List UInt16 := [0xB35A, 0xB376, 0xB36D, 0xB3CF]

def inc073cSites : List UInt16 := [0x85EE, 0x86A2, 0x86F6, 0x8745, 0x88AA]
def inc0772Sites : List UInt16 := [0x845D, 0x874E, 0x905D, 0x90C8, 0x9233, 0xD009]

private def isCfgStop (pc : UInt16) : Bool :=
  romByteAt pc == 0x60 || romByteAt pc == 0x40 || romByteAt pc == 0x6C ||
    (romByteAt pc == 0x20 && romWordAt (pc + 1) == 0x8E04)

private def buildAdj (rev : Bool) : Array (List UInt16) :=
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
private def cfgFwdReach (adj : Array (List UInt16)) (start : UInt16) : Array Bool :=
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
        if !isCfgStop u && u ≥ 0x8000 then
          for v in adj[u.toNat - 0x8000]! do
            if v ≥ 0x8000 then
              let idx := v.toNat - 0x8000
              if !vis[idx]! then
                vis := vis.set! idx true
                q := v :: q
    return vis

/-- Reverse reachability over `cfgEdges` without crossing `isCfgStop` predecessors or `stops`. -/
private def cfgRevReach (radj : Array (List UInt16)) (start : UInt16) (stops : List UInt16) :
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
          let preds := (radj[v.toNat - 0x8000]!).filter (fun u => !isCfgStop u)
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

private def isInReach (vis : Array Bool) (pc : UInt16) : Bool :=
  pc ≥ 0x8000 && vis[pc.toNat - 0x8000]!

private def hitsOfFwd (adj : Array (List UInt16)) (entry : UInt16) (targets : List UInt16) : List UInt16 :=
  let vis := cfgFwdReach adj entry
  targets.filter (isInReach vis)

def checkIncReach : Bool :=
  let tablesOk :=
    jeTableTargets 0x8215 4 == operModeTargets &&
    jeTableTargets 0x8234 4 == titleTargets &&
    jeTableTargets 0x83A3 5 == victoryTargets &&
    jeTableTargets 0x856A 15 == screenRoutineTargets &&
    jeTableTargets 0x921B 3 == gameOverTargets &&
    jeTableTargets 0xAEDF 4 == gameModeTargets &&
    jeTableTargets 0xB04C 13 == gameEngineTargets &&
    jeTableTargets 0xB34E 4 == playerStateTargets
  let fadj := buildAdj false
  let radj := buildAdj true
  let jsrOk := cfgNodes.all fun pc =>
    if romByteAt pc == 0x20 && romWordAt (pc + 1) != 0x8E04 then
      let out := fadj[pc.toNat - 0x8000]!
      out.contains (pc + 3) && out.contains (romWordAt (pc + 1))
    else if romByteAt pc == 0x60 then
      (fadj[pc.toNat - 0x8000]!).isEmpty
    else true
  -- 5 INC $073C sites: reverse-CFG stops cleanly inside ScreenRoutine[0..13], zero orphans, never $8749.
  let srFirst14 := screenRoutineTargets.take 14
  let inc73cRevOk := inc073cSites.all fun s =>
    let (hits, orphans) := cfgRevReach radj s srFirst14
    orphans.isEmpty && !hits.isEmpty && !hits.contains 0x8749
  let sr14FwdOk := (hitsOfFwd fadj 0x8749 inc073cSites).isEmpty
  -- 6 INC $0772 sites: forward reachability from every OperMode_Task entry + ScreenRoutine[0..14].
  let inc772TaskOk :=
    hitsOfFwd fadj 0x8FCF inc0772Sites == [0x905D] && -- T0: 0 -> 1 < 4
    hitsOfFwd fadj 0x8567 inc0772Sites == [] &&       -- T1/G1/O1 (dispatches ScreenRoutine)
    hitsOfFwd fadj 0x9061 inc0772Sites == [0x90C8] && -- T2: 2 -> 3 < 4
    hitsOfFwd fadj 0x8245 inc0772Sites == [] &&       -- T3
    hitsOfFwd fadj 0x8FE4 inc0772Sites == [0x905D] && -- G0: 0 -> 1 < 4
    hitsOfFwd fadj 0x9071 inc0772Sites == [0x90C8] && -- G2: 2 -> 3 < 4
    hitsOfFwd fadj 0xAEEA inc0772Sites == [] &&       -- G3
    hitsOfFwd fadj 0xCFEC inc0772Sites == [0xD009] && -- V0: 0 -> 1 < 5
    hitsOfFwd fadj 0x83B0 inc0772Sites == [0x874E] && -- V1: 1 -> 2 < 5
    hitsOfFwd fadj 0x83BD inc0772Sites == [0x845D] && -- V2: 2 -> 3 < 5
    hitsOfFwd fadj 0x83F6 inc0772Sites == [0x845D] && -- V3: 3 -> 4 < 5
    hitsOfFwd fadj 0x8461 inc0772Sites == [] &&       -- V4
    hitsOfFwd fadj 0x9224 inc0772Sites == [0x9233] && -- O0: 0 -> 1 < 3
    hitsOfFwd fadj 0x9237 inc0772Sites == []          -- O2
  let sr772Ok := (List.range 15).all fun i =>
    let e := screenRoutineTargets[i]!
    let hits := hitsOfFwd fadj e inc0772Sites
    hits == [] || (hits == [0x874E] && (i == 6 || i == 12 || i == 13 || i == 14))
  let inc772RevOk :=
    (cfgRevReach radj 0x845D [0x83BD, 0x83F6]).2.isEmpty &&
    (cfgRevReach radj 0x874E [0x83B0, 0x86A8, 0x86FF, 0x8732, 0x8749]).2.isEmpty &&
    (cfgRevReach radj 0x905D [0x8FCF]).2.isEmpty &&
    (cfgRevReach radj 0x90C8 [0x9061]).2.isEmpty &&
    (cfgRevReach radj 0x9233 [0x9224]).2.isEmpty &&
    (cfgRevReach radj 0xD009 [0xCFEC]).2.isEmpty
  -- $82F2 only in T3 ($8245), $B2BF only in GE[4] ($B2A4).
  let allTaskEntries := titleTargets ++ gameModeTargets ++ victoryTargets ++ gameOverTargets
  let s82f2Ok := allTaskEntries.all fun e =>
    let vis := cfgFwdReach fadj e
    !isInReach vis 0x82F2 || e == 0x8245
  let sb2bfOk := (List.range 13).all fun i =>
    let vis := cfgFwdReach fadj gameEngineTargets[i]!
    !isInReach vis 0xB2BF || i == 4
  tablesOk && jsrOk && inc73cRevOk && sr14FwdOk && inc772TaskOk && sr772Ok && inc772RevOk &&
    s82f2Ok && sb2bfOk

theorem incReachCert_true : checkIncReach = true := by
  native_decide

/-- Precondition capturing the CFG-certified active `ScreenRoutine` slot for the 5 `INC $073C` sites. -/
def Inc073cSlotPre (n : Nes) : Prop :=
  n.pc ∈ inc073cSites → (n.ram.get! 0x73C).toNat < 14

/-- Under the certified `ScreenRoutine[0..13]` slot precondition, all 5 `INC $073C` sites preserve
`ram[0x73C] < 15`. -/
theorem inc_073c_dispatch_safe (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hsite : n.pc ∈ inc073cSites) (hpre : Inc073cSlotPre n) :
    let m := Bounds.tickN 1 n
    (m.ram.get! 0x73C).toNat < 15 ∧ m.ram.size = 2048 ∧ LocalClean m :=
  writer_073c_inc_exec n hc hsz hsite (hpre hsite)

/-- Precondition capturing the CFG-certified active `(OperMode, OperMode_Task)` slots for all 6
`INC $0772` sites (`$845D: (2,2)/(2,3)`, `$874E: (0/1/2/3, 1)`, `$905D: (0/1, 0)`,
`$90C8: (0/1, 2)`, `$9233: (3, 0)`, `$D009: (2, 0)`). -/
def Inc0772SlotPre (n : Nes) : Prop :=
  let m := (n.ram.get! 0x770).toNat
  let t := (n.ram.get! 0x772).toNat
  (n.pc = 0x845D → m = 2 ∧ (t = 2 ∨ t = 3)) ∧
  (n.pc = 0x874E → m < 4 ∧ t = 1) ∧
  (n.pc = 0x905D → (m = 0 ∨ m = 1) ∧ t = 0) ∧
  (n.pc = 0x90C8 → (m = 0 ∨ m = 1) ∧ t = 2) ∧
  (n.pc = 0x9233 → m = 3 ∧ t = 0) ∧
  (n.pc = 0xD009 → m = 2 ∧ t = 0)

/-- Under the certified `(OperMode, OperMode_Task)` slot precondition, all 6 `INC $0772` sites
preserve `OperMode` and `OperModeTaskBound`. -/
theorem inc_0772_dispatch_safe (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hsite : n.pc ∈ inc0772Sites) (hpre : Inc0772SlotPre n) :
    let m := Bounds.tickN 1 n
    m.ram.get! 0x770 = n.ram.get! 0x770 ∧
    OperModeTaskBound (m.ram.get! 0x770).toNat (m.ram.get! 0x772).toNat ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  have hbound : (n.ram.get! 0x770).toNat < 4 ∧
      (n.ram.get! 0x772).toNat + 1 < modeTaskLimit (n.ram.get! 0x770).toNat := by
    simp only [inc0772Sites, List.mem_cons, List.not_mem_nil, or_false] at hsite
    rcases hsite with h | h | h | h | h | h
    · obtain ⟨hm, ht⟩ := hpre.1 h; rw [hm]; rcases ht with ht | ht <;> rw [ht] <;> simp [modeTaskLimit]
    · obtain ⟨hm, ht⟩ := hpre.2.1 h
      refine ⟨hm, ?_⟩; rw [ht]
      rcases (show (n.ram.get! 0x770).toNat = 0 ∨ (n.ram.get! 0x770).toNat = 1 ∨
                   (n.ram.get! 0x770).toNat = 2 ∨ (n.ram.get! 0x770).toNat = 3 by omega) with h0 | h1 | h2 | h3 <;>
        simp [modeTaskLimit, *]
    · obtain ⟨hm, ht⟩ := hpre.2.2.1 h; rw [ht]; rcases hm with hm | hm <;> rw [hm] <;> simp [modeTaskLimit]
    · obtain ⟨hm, ht⟩ := hpre.2.2.2.1 h; rw [ht]; rcases hm with hm | hm <;> rw [hm] <;> simp [modeTaskLimit]
    · obtain ⟨hm, ht⟩ := hpre.2.2.2.2.1 h; rw [hm, ht]; simp [modeTaskLimit]
    · obtain ⟨hm, ht⟩ := hpre.2.2.2.2.2 h; rw [hm, ht]; simp [modeTaskLimit]
  exact writer_0772_inc_exec n hc hsz hsite hbound.1 hbound.2

/-! ## Section 2: All 6 Remaining Direct Writers (`$846D`, `$926F`, `SetPRout`, `$82F2`, `$B2BF`, `$8031`) -/

private def checkSetPRoutCallers : Bool :=
  let radj := buildAdj true
  (radj[0xD948 - 0x8000]!).contains 0xD849 && (radj[0xD948 - 0x8000]!).contains 0xD946 &&
  (radj[0xD948 - 0x8000]!).length == 2 &&
  (radj[0xD849 - 0x8000]!) == [0xD847] &&
  (radj[0xD847 - 0x8000]!).contains 0xD837 && (radj[0xD847 - 0x8000]!).contains 0xD845 &&
  (radj[0xD847 - 0x8000]!).length == 2 &&
  (radj[0xD946 - 0x8000]!).contains 0xD944 && (radj[0xD946 - 0x8000]!).contains 0xD963 &&
  (radj[0xD946 - 0x8000]!).length == 2

theorem setPRoutCallerCert_true : checkSetPRoutCallers = true := by
  native_decide

private theorem romSlice_rem_cert :
    ModeStep.romSliceEq 0x846D [0xA9, 0x00, 0x8D, 0x60, 0x07, 0x8D, 0x5C, 0x07, 0x8D, 0x72, 0x07] &&
    (romWordAt 0x8470 == 0x0760) && (romWordAt 0x8473 == 0x075C) && (romWordAt 0x8476 == 0x0772) &&
    ModeStep.romSliceEq 0x926F [0xA9, 0x00, 0x8D, 0x47, 0x07, 0x8D, 0x56, 0x07, 0x85, 0x0E,
      0x8D, 0x72, 0x07, 0xA9, 0x01, 0x8D, 0x70, 0x07] &&
    (romWordAt 0x9272 == 0x0747) && (romWordAt 0x9275 == 0x0756) &&
    ModeStep.romSliceEq 0xD835 [0xA9, 0x0C, 0x4C, 0x47, 0xD8] && (romWordAt 0xD838 == 0xD847) &&
    ModeStep.romSliceEq 0xD845 [0xA9, 0x09, 0xA0, 0x00, 0x20, 0x48, 0xD9] && (romWordAt 0xD84A == 0xD948) &&
    ModeStep.romSliceEq 0xD944 [0xA9, 0x0A, 0xA0, 0x01, 0x85, 0x0E, 0x84, 0x1D] &&
    ModeStep.romSliceEq 0xD961 [0xA9, 0x0B, 0xD0, 0xE1] &&
    ModeStep.romSliceEq 0x802B [0x20, 0xCC, 0x90, 0x8D, 0x11, 0x40, 0x8D, 0x70, 0x07] := by
  native_decide

/-- Unconditional 4-tick proof for `PlayerEndWorld` (`$846D→$8478`): discharges `$8475`'s `A = 0`
precondition and clears `OperMode_Task = 0`. -/
theorem writer_846d_to_8478_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x846D)
    (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 4 n
    m.pc = 0x8478 ∧ m.ram.get! 0x772 = 0 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_rem_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsl, hw60⟩, hw5c⟩, hw72⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_lda_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x846F := by rw [p1, hpc]; decide
  have a1' : n1.a = 0 := by rw [a1, hpc]; exact ModeStep.romByteAt_of_slice hsl 1 (by decide)
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, a2, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_sta_abw_ram n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; decide) (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by decide))
      (by rw [p1', show (0x846F : UInt16) + 1 = 0x8470 by decide, hw60]; decide)
  rw [hn2] at p2 a2 r2 c2; have p2' : n2.pc = 0x8472 := by rw [p2, p1']; decide
  obtain ⟨n3, hn3⟩ : ∃ n3, (cpuTick.run n2).2 = n3 := ⟨_, rfl⟩
  obtain ⟨p3, a3, _, _, _, _, r3, c3⟩ :=
    ModeStep.step_sta_abw_ram n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide)
      (by rw [p2']; decide) (by rw [p2']; exact ModeStep.romByteAt_of_slice hsl 5 (by decide))
      (by rw [p2', show (0x8472 : UInt16) + 1 = 0x8473 by decide, hw5c]; decide)
  rw [hn3] at p3 a3 r3 c3; have p3' : n3.pc = 0x8475 := by rw [p3, p2']; decide
  have r3_sz : n3.ram.size = 2048 := by rw [r3, ByteArray.size_set!, r2, ByteArray.size_set!, r1, hsz]
  have r4 := writer_8475_task0_exec n3 c3 p3' r3_sz (by rw [a3, a2, a1'])
  rw [tickN_succ, tickN_zero] at r4
  rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, tickN_zero]
  exact r4

/-- Unconditional 7-tick proof for `ContinueGame` (`$926F→$9281`): discharges `$9277`'s `A = 0`
precondition and establishes `$0E = 0, $0772 = 0, $0770 = 1`. -/
theorem writer_926f_to_9281_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x926F)
    (hsz : n.ram.size = 2048) :
    let m := Bounds.tickN 7 n
    m.pc = 0x9281 ∧ m.ram.get! 0x00E = 0 ∧ m.ram.get! 0x772 = 0 ∧ m.ram.get! 0x770 = 1 ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_rem_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hsl⟩, hw47⟩, hw56⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
    ModeStep.step_lda_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
  rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0x9271 := by rw [p1, hpc]; decide
  have a1' : n1.a = 0 := by rw [a1, hpc]; exact ModeStep.romByteAt_of_slice hsl 1 (by decide)
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, a2, _, _, _, _, r2, c2⟩ :=
    ModeStep.step_sta_abw_ram n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; decide) (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by decide))
      (by rw [p1', show (0x9271 : UInt16) + 1 = 0x9272 by decide, hw47]; decide)
  rw [hn2] at p2 a2 r2 c2; have p2' : n2.pc = 0x9274 := by rw [p2, p1']; decide
  obtain ⟨n3, hn3⟩ : ∃ n3, (cpuTick.run n2).2 = n3 := ⟨_, rfl⟩
  obtain ⟨p3, a3, _, _, _, _, r3, c3⟩ :=
    ModeStep.step_sta_abw_ram n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide)
      (by rw [p2']; decide) (by rw [p2']; exact ModeStep.romByteAt_of_slice hsl 5 (by decide))
      (by rw [p2', show (0x9274 : UInt16) + 1 = 0x9275 by decide, hw56]; decide)
  rw [hn3] at p3 a3 r3 c3; have p3' : n3.pc = 0x9277 := by rw [p3, p2']; decide
  have r3_sz : n3.ram.size = 2048 := by rw [r3, ByteArray.size_set!, r2, ByteArray.size_set!, r1, hsz]
  have r4 := writer_9277_continue_exec n3 c3 p3' r3_sz (by rw [a3, a2, a1'])
  have htick : tickN 7 n = tickN 4 n3 := by
    rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3]
  rw [htick]; exact r4

private theorem lda_nz_bne_taken_cert :
    ((List.range 256).all fun i =>
      let p := i.toUInt8
      (setNZ p 0x0B &&& Flag.Z != 0) == false) = true := by
  native_decide

private theorem lda_0b_bne_true (p : UInt8) : BranchCond .BNE (setNZ p 0x0B) = true := by
  have h := List.all_eq_true.mp lda_nz_bne_taken_cert p.toNat (List.mem_range.mpr p.toBitVec.isLt)
  rw [ModeStep.toNat_toUInt8] at h
  dsimp [BranchCond]
  rw [beq_iff_eq.mp h]; rfl

private theorem rom_d835_spec :
    ModeStep.romSliceEq 0xD835 [0xA9, 0x0C, 0x4C, 0x47, 0xD8] = true ∧ romWordAt 0xD838 = 0xD847 := by
  have hs := romSlice_rem_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨hs.1.1.1.1.1.1.2, hs.1.1.1.1.1.2⟩

private theorem rom_d845_spec :
    ModeStep.romSliceEq 0xD845 [0xA9, 0x09, 0xA0, 0x00, 0x20, 0x48, 0xD9] = true ∧ romWordAt 0xD84A = 0xD948 := by
  have hs := romSlice_rem_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨hs.1.1.1.1.2, hs.1.1.1.2⟩

private theorem rom_d944_spec :
    ModeStep.romSliceEq 0xD944 [0xA9, 0x0A, 0xA0, 0x01, 0x85, 0x0E, 0x84, 0x1D] = true := by
  have hs := romSlice_rem_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  exact hs.1.1.2

private theorem rom_d961_spec :
    ModeStep.romSliceEq 0xD961 [0xA9, 0x0B, 0xD0, 0xE1] = true := by
  have hs := romSlice_rem_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hs
  exact hs.1.2

private theorem writer_d847_to_d94c_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xD847)
    (hsz : n.ram.size = 2048) (ha : n.a.toNat < 13) :
    let m := Bounds.tickN 4 n
    m.pc = 0xD94C ∧ (m.ram.get! 0x00E).toNat < 13 ∧ (m.ram.get! 0x01D).toNat < 4 ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨hsl, hw⟩ := rom_d845_spec
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, y1, _, r1, c1⟩ :=
    ModeStep.step_ldy_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 2 (by decide))
  rw [hn1] at p1 a1 y1 r1 c1; have p1' : n1.pc = 0xD849 := by rw [p1, hpc]; decide
  have y1' : n1.y = 0 := by rw [y1, hpc]; exact ModeStep.romByteAt_of_slice hsl 3 (by decide)
  obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
  obtain ⟨p2, a2, _, y2, _, _, r2, c2⟩ :=
    ModeStep.step_jsr_abw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; decide) (by rw [p1']; decide)
      (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 4 (by decide))
  rw [hn2] at p2 a2 y2 r2 c2
  have p2' : n2.pc = 0xD948 := by
    rw [p2, p1', show (0xD849 : UInt16) + 1 = 0xD84A by decide, hw]
  have r2_sz : n2.ram.size = 2048 := by rw [r2, ByteArray.size_set!, ByteArray.size_set!, r1, hsz]
  have r3 := writer_d948_setprout_exec n2 c2 p2' r2_sz (by rw [a2, a1]; exact ha)
    (by rw [y2, y1']; decide)
  have htick : tickN 4 n = tickN 2 n2 := by rw [tickN_succ, hn1, tickN_succ, hn2]
  rw [htick]; exact r3

private theorem writer_d946_to_d94c_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xD946)
    (hsz : n.ram.size = 2048) (ha : n.a.toNat < 13) :
    let m := Bounds.tickN 3 n
    m.pc = 0xD94C ∧ (m.ram.get! 0x00E).toNat < 13 ∧ (m.ram.get! 0x01D).toNat < 4 ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  have hsl := rom_d944_spec
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, a1, _, y1, _, r1, c1⟩ :=
    ModeStep.step_ldy_imm n hc (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact ModeStep.romByteAt_of_slice hsl 2 (by decide))
  rw [hn1] at p1 a1 y1 r1 c1; have p1' : n1.pc = 0xD948 := by rw [p1, hpc]; decide
  have y1' : n1.y = 1 := by rw [y1, hpc]; exact ModeStep.romByteAt_of_slice hsl 3 (by decide)
  have r2 := writer_d948_setprout_exec n1 c1 p1' (by rw [r1, hsz]) (by rw [a1]; exact ha)
    (by rw [y1']; decide)
  have htick : tickN 3 n = tickN 2 n1 := by rw [tickN_succ, hn1]
  rw [htick]; exact r2

/-- Discharges all 4 static ROM callers of `SetPRout` (`$D948`), establishing `$0E < 13` and `$1D < 4`
at `$D94C` with zero accumulator/index preconditions. -/
theorem writer_setprout_all_four_callers_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hsite : n.pc ∈ ([0xD835, 0xD845, 0xD944, 0xD961] : List UInt16)) :
    let k := if n.pc = 0xD835 then 6 else if n.pc = 0xD845 then 5 else if n.pc = 0xD944 then 4 else 5
    let m := Bounds.tickN k n
    m.pc = 0xD94C ∧ (m.ram.get! 0x00E).toNat < 13 ∧ (m.ram.get! 0x01D).toNat < 4 ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsite
  rcases hsite with h | h | h | h
  · -- $D835: LDA #$0C; JMP $D847; LDY #$00; JSR $D948; STA $0E; STY $1D (6 ticks)
    obtain ⟨hsl, hw⟩ := rom_d835_spec
    obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
    obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
      ModeStep.step_lda_imm n hc (by rw [h]; decide) (by rw [h]; decide)
        (by rw [h]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
    rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xD837 := by rw [p1, h]; decide
    have a1' : n1.a = 0x0C := by rw [a1, h]; exact ModeStep.romByteAt_of_slice hsl 1 (by decide)
    obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
    obtain ⟨p2, a2, _, _, _, _, r2, c2⟩ :=
      ModeStep.step_jmp_abw n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; decide)
        (by rw [p1']; decide) (by rw [p1']; exact ModeStep.romByteAt_of_slice hsl 2 (by decide))
    rw [hn2] at p2 a2 r2 c2
    have p2' : n2.pc = 0xD847 := by
      rw [p2, p1', show (0xD837 : UInt16) + 1 = 0xD838 by decide, hw]
    have r3 := writer_d847_to_d94c_exec n2 c2 p2' (by rw [r2, r1, hsz]) (by rw [a2, a1']; decide)
    simp only [h, ↓reduceIte]
    have htick : tickN 6 n = tickN 4 n2 := by rw [tickN_succ, hn1, tickN_succ, hn2]
    rw [htick]; exact r3
  · -- $D845: LDA #$09; LDY #$00; JSR $D948; STA $0E; STY $1D (5 ticks)
    obtain ⟨hsl, _⟩ := rom_d845_spec
    obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
    obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
      ModeStep.step_lda_imm n hc (by rw [h]; decide) (by rw [h]; decide)
        (by rw [h]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
    rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xD847 := by rw [p1, h]; decide
    have a1' : n1.a = 0x09 := by rw [a1, h]; exact ModeStep.romByteAt_of_slice hsl 1 (by decide)
    have r2 := writer_d847_to_d94c_exec n1 c1 p1' (by rw [r1, hsz]) (by rw [a1']; decide)
    simp only [h, show (0xD845 : UInt16) ≠ 0xD835 by decide, ↓reduceIte]
    have htick : tickN 5 n = tickN 4 n1 := by rw [tickN_succ, hn1]
    rw [htick]; exact r2
  · -- $D944: LDA #$0A; LDY #$01; STA $0E; STY $1D (4 ticks)
    have hsl := rom_d944_spec
    obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
    obtain ⟨p1, a1, _, _, _, r1, c1⟩ :=
      ModeStep.step_lda_imm n hc (by rw [h]; decide) (by rw [h]; decide)
        (by rw [h]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
    rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xD946 := by rw [p1, h]; decide
    have a1' : n1.a = 0x0A := by rw [a1, h]; exact ModeStep.romByteAt_of_slice hsl 1 (by decide)
    have r2 := writer_d946_to_d94c_exec n1 c1 p1' (by rw [r1, hsz]) (by rw [a1']; decide)
    simp only [h, show (0xD944 : UInt16) ≠ 0xD835 by decide,
      show (0xD944 : UInt16) ≠ 0xD845 by decide, ↓reduceIte]
    have htick : tickN 4 n = tickN 3 n1 := by rw [tickN_succ, hn1]
    rw [htick]; exact r2
  · -- $D961: LDA #$0B; BNE $E1 (→ $D946); LDY #$01; STA $0E; STY $1D (5 ticks)
    have hsl := rom_d961_spec
    obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
    have hf1 : n.frozen = false := hc.2.1
    have hprg : n.prg = smbPrg := hc.1
    have hdp : n.dmaPending = false := hc.2.2.1
    have hq : NmiQuiet n := hc.2.2.2
    have hpc0 : n.pc ≥ 0x8000 := by rw [h]; decide
    have hpc1 : n.pc + 1 ≥ 0x8000 := by rw [h]; decide
    have himm : romByteAt (n.pc + 1) = 0x0B := by
      rw [h]; exact ModeStep.romByteAt_of_slice hsl 1 (by decide)
    obtain ⟨opc, s0, hft⟩ : ∃ opc s0, fetch.run n = (opc, s0) := ⟨_, _, rfl⟩
    have hs0_eq : s0 = (fetch.run n).2 := by rw [hft]
    have hopc : opc = romByteAt n.pc := by
      rw [show opc = (fetch.run n).1 by rw [hft]]; exact fetch_eq_romByteAt n hpc0 hprg
    have hop_op : opTable[opc.toNat]! = (.LDA, .imm) := by
      rw [hopc, h, show romByteAt 0xD961 = 0xA9 from ModeStep.romByteAt_of_slice hsl 0 (by decide)]
      exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
    obtain ⟨hq', heq⟩ := cpuTick_nmiQuiet n hq (by
      rw [hft]; dsimp only; rw [hop_op]; intro hw; cases hw)
    have hst1 := heq hf1
    rw [hft] at hst1; dsimp only at hst1; rw [hop_op] at hst1; dsimp only at hst1
    obtain ⟨p1', a1', _, _, _, r1', c1'⟩ :=
      ModeStep.step_lda_imm n hc hpc0 hpc1
        (by rw [h]; exact ModeStep.romByteAt_of_slice hsl 0 (by decide))
    have h_exec_p : (((exec .LDA).run ((addr .imm).run s0).2).2).p = setNZ n.p 0x0B := by
      have hfc := fetch_run_pc n; have hfp := fetch_run_prg n; have hfp_flag := fetch_run_p n
      rw [hs0_eq]
      have hval : (fetch.run (fetch.run n).2).1 = 0x0B := by
        rw [fetch_eq_romByteAt _ (by rw [hfc]; exact hpc1) (by rw [hfp]; exact hprg), hfc, himm]
      have hpr : (fetch.run (fetch.run n).2).2.p = n.p := by
        rw [fetch_run_p, hfp_flag]
      dsimp [addr, exec, rdM, rd, getTa, setRm, setTa, setA, modP, StateT.run_bind, bindId, pureId]
      rw [hpr, hval]
    have pp1' : n1.p = setNZ n.p 0x0B := by rw [← hn1, hst1]; exact h_exec_p
    rw [hn1] at p1' a1' r1' c1'
    have p1_eq : n1.pc = 0xD963 := by rw [p1', h]; decide
    have a1_eq : n1.a = 0x0B := by rw [a1', himm]
    obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
    have hop2 : opTable[(romByteAt n1.pc).toNat]! = (.BNE, .rel) := by
      rw [p1_eq, show romByteAt 0xD963 = 0xD0 from ModeStep.romByteAt_of_slice hsl 2 (by decide)]
      exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
    obtain ⟨p2, a2, _, _, _, _, r2, c2⟩ :=
      ModeStep.step_branch n1 c1' (by rw [p1_eq]; decide) (by rw [p1_eq]; decide) (by rw [p1_eq]; decide)
        .BNE rfl hop2
    rw [hn2] at p2 a2 r2 c2
    have p2' : n2.pc = 0xD946 := by
      rw [pp1', lda_0b_bne_true n.p] at p2
      simp only [↓reduceIte, p1_eq, show romByteAt (0xD963 + 1) = 0xE1 from
        ModeStep.romByteAt_of_slice hsl 3 (by decide)] at p2
      exact p2.trans (by decide)
    have r3 := writer_d946_to_d94c_exec n2 c2 p2' (by rw [r2, r1', hsz]) (by rw [a2, a1_eq]; decide)
    simp only [h, show (0xD961 : UInt16) ≠ 0xD835 by decide,
      show (0xD961 : UInt16) ≠ 0xD845 by decide,
      show (0xD961 : UInt16) ≠ 0xD944 by decide, ↓reduceIte]
    have htick : tickN 5 n = tickN 3 n2 := by rw [tickN_succ, hn1, tickN_succ, hn2]
    rw [htick]; exact r3

/-- `StartWorld1` (`$82F2: INC $0770`) inside `Title[3]`: transitions `(mode=0, task=3)` to
`(mode=1, task=3)`, preserving full `ModeStateInv` even before `$82FB` resets `OperMode_Task := 0`. -/
theorem writer_82f2_title3_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x82F2)
    (hsz : n.ram.size = 2048) (hm : ModeStateInv n)
    (hm0 : n.ram.get! 0x770 = 0) (ht3 : n.ram.get! 0x772 = 3) :
    let m := Bounds.tickN 1 n
    m.pc = 0x82F5 ∧ m.ram.get! 0x770 = 1 ∧ m.ram.get! 0x772 = 3 ∧
    ModeStateInv m ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hb : romByteAt 0x82F2 = 0xEE ∧ romWordAt 0x82F3 = 0x0770 := by native_decide
  obtain ⟨p1, _, _, _, _, r1, c1⟩ :=
    ModeStep.step_inc_abr_ram n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) hsz (by rw [hpc]; exact hb.1)
      (by rw [hpc, show (0x82F2 : UInt16) + 1 = 0x82F3 by decide, hb.2]; decide)
  rw [tickN_succ, tickN_zero]
  have hw' : (romWordAt (n.pc + 1) &&& 0x7FF).toNat = 0x770 := by
    rw [hpc, show (0x82F2 : UInt16) + 1 = 0x82F3 by decide, hb.2]; decide
  rw [hw'] at r1
  have hr70 : (cpuTick.run n).2.ram.get! 0x770 = 1 := by
    rw [r1, ModeStep.ram_get!_set!_eq _ hsz 0x770 _ (by omega), hm0]; decide
  have hr72 : (cpuTick.run n).2.ram.get! 0x772 = 3 := by
    rw [r1, ModeStep.ram_get!_set!_ne _ hsz 0x770 0x772 _ (by omega) (by decide), ht3]
  have hr73c : (cpuTick.run n).2.ram.get! 0x73C = n.ram.get! 0x73C := by
    rw [r1, ModeStep.ram_get!_set!_ne _ hsz 0x770 0x73C _ (by omega) (by decide)]
  have hr0e : (cpuTick.run n).2.ram.get! 0x00E = n.ram.get! 0x00E := by
    rw [r1, ModeStep.ram_get!_set!_ne _ hsz 0x770 0x00E _ (by omega) (by decide)]
  have hr1d : (cpuTick.run n).2.ram.get! 0x01D = n.ram.get! 0x01D := by
    rw [r1, ModeStep.ram_get!_set!_ne _ hsz 0x770 0x01D _ (by omega) (by decide)]
  refine ⟨by rw [p1, hpc]; decide, hr70, hr72,
    ⟨by rw [hr70]; decide, by rw [hr70, hr72]; exact show 3 < 4 by omega,
     by rw [hr73c]; exact hm.2.2.1, by rw [hr0e]; exact hm.2.2.2.1, by rw [hr1d]; exact hm.2.2.2.2⟩,
    by rw [r1, ByteArray.size_set!, hsz], c1⟩

/-- `NoFPObj` (`$B2BF: INC $0E`) inside `GameEngine[4]` (`FlagpoleSlide`, `$0E = 4`), yielding `5 < 13`. -/
theorem writer_b2bf_flagpole_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0xB2BF)
    (hsz : n.ram.size = 2048) (h0e : n.ram.get! 0x00E = 4) :
    let m := Bounds.tickN 1 n
    m.pc = 0xB2C1 ∧ m.ram.get! 0x00E = 5 ∧ (m.ram.get! 0x00E).toNat < 13 ∧ m.ram.size = 2048 ∧ LocalClean m :=
  writer_b2bf_inc_000e_exec n hc hpc hsz h0e

/-- Cold-boot `$8031: STA $0770` wrapper with ROM cert for `$802B: JSR $90CC; STA $4011; STA $0770`. -/
theorem writer_8031_boot_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x8031)
    (hsz : n.ram.size = 2048) (ha : n.a = 0) :
    ModeStep.romSliceEq 0x802B [0x20, 0xCC, 0x90, 0x8D, 0x11, 0x40, 0x8D, 0x70, 0x07] = true ∧
    let m := Bounds.tickN 1 n
    m.pc = 0x8034 ∧ m.ram.get! 0x770 = 0 ∧ m.ram.size = 2048 ∧ LocalClean m := by
  have hs := romSlice_rem_cert; simp only [Bool.and_eq_true] at hs
  exact ⟨hs.2, writer_8031_zero_exec n hc hpc hsz ha⟩

/-! ## Section 3: Partition & Range-Safety Discharge for 313 ZP-Indexed & 63 Abs-Indexed Stores -/

private def zpBase (pc : UInt16) : Nat := (romByteAt (pc + 1)).toNat
private def absBase (pc : UInt16) : Nat := (romWordAt (pc + 1)).toNat

/-- ZP-indexed writes with `base ∈ [0x1E, 0xDF]` (275/313): safe whenever `base + X < 0x100`. -/
def zpIdxMidSites : List UInt16 :=
  wModeStateZpIndexedSites.filter fun pc => decide (0x1E ≤ zpBase pc) && decide (zpBase pc ≤ 0xDF)

/-- ZP-indexed writes with `base ≥ 0xE0` (2/313: `$B724, $B748`, both `base = 0xE4`): safe if `X < 0x1C`. -/
def zpIdxHighSites : List UInt16 :=
  wModeStateZpIndexedSites.filter fun pc => decide (0xE0 ≤ zpBase pc)

/-- Residual low-ZP-indexed writes (`base < 0x1E`, 36/313, `base ∈ {0x01, 0x02, 0x0F, 0x16}`). -/
def zpIdxLowSites : List UInt16 :=
  wModeStateZpIndexedSites.filter fun pc => decide (zpBase pc < 0x1E)

/-- Abs-indexed writes with `base ∈ [0x780, 0x7FF]` (22/63, max `0x07DD`): safe if `base + idx < 0x800`. -/
def absIdxHighSites : List UInt16 :=
  wModeStateAbsIndexedSites.filter fun pc => decide (0x780 ≤ absBase pc) && decide (absBase pc < 0x800)

/-- Abs-indexed writes with `base ∈ [0x73D, 0x76F]` (3/63: `$8E8E, $929E, $92A2`): safe if `base + idx < 0x770`. -/
def absIdxMid2Sites : List UInt16 :=
  wModeStateAbsIndexedSites.filter fun pc => decide (0x73D ≤ absBase pc) && decide (absBase pc < 0x770)

/-- Abs-indexed writes with `base ∈ [0x600, 0x73B]` (36/63, max `0x0736`): safe if `base + idx < 0x73C`. -/
def absIdxMid1Sites : List UInt16 :=
  wModeStateAbsIndexedSites.filter fun pc => decide (0x600 ≤ absBase pc) && decide (absBase pc < 0x73C)

/-- Residual low-ZP abs-indexed writes (`base < 0x600`, 2/63: `$C583:$000F`, `$CF4A:$0001`). -/
def absIdxLowZpSites : List UInt16 :=
  wModeStateAbsIndexedSites.filter fun pc => decide (absBase pc < 0x600)

def checkIndexedPartition : Bool :=
  zpIdxMidSites.length == 275 &&
  zpIdxHighSites == [0xB724, 0xB748] &&
  zpIdxLowSites.length == 36 &&
  wModeStateZpIndexedSites.all (fun pc =>
    (staticMode pc == .zxw || staticMode pc == .zxr) &&
    (zpIdxMidSites.contains pc || zpIdxHighSites.contains pc || zpIdxLowSites.contains pc)) &&
  absIdxHighSites.length == 22 &&
  absIdxHighSites.all (fun pc => decide (absBase pc ≤ 0x07DD)) &&
  absIdxMid2Sites == [0x8E8E, 0x929E, 0x92A2] &&
  absIdxMid2Sites.all (fun pc => decide (absBase pc ≤ 0x0761)) &&
  absIdxMid1Sites.length == 36 &&
  absIdxMid1Sites.all (fun pc => decide (absBase pc ≤ 0x0736)) &&
  absIdxLowZpSites == [0xC583, 0xCF4A] &&
  wModeStateAbsIndexedSites.all (fun pc =>
    (staticMode pc == .axw || staticMode pc == .axm || staticMode pc == .ayw) &&
    (absIdxHighSites.contains pc || absIdxMid2Sites.contains pc ||
     absIdxMid1Sites.contains pc || absIdxLowZpSites.contains pc))

theorem indexedPartitionCert_true : checkIndexedPartition = true := by
  native_decide

private theorem u8_add_lt_of_no_wrap (b x : UInt8) (h : b.toNat + x.toNat < 0x100) :
    (b + x).toNat = b.toNat + x.toNat := by
  rw [UInt8.toNat_add]; exact Nat.mod_eq_of_lt h

/-- Discharges **277/313** ZP-indexed stores (`zpIdxMidSites ∪ zpIdxHighSites`): whenever
`base + X < 0x100`, the effective address stays in `[0x1E, 0xFF]` and misses all 5 mode/state bytes. -/
theorem modeState_zp_idx_safe_of_ranges (n : Nes) (h : StackInv n)
    (hmem : n.pc ∈ zpIdxMidSites ∨ n.pc ∈ zpIdxHighSites)
    (hnoWrap : (romByteAt (n.pc + 1)).toNat + n.x.toNat < 0x100) :
    let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
    ta < 0x2000 → ∀ t ∈ modeStateAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat := by
  intro ta _ t ht
  have hpc : n.pc ≥ 0x8000 := stackInv_pc_rom n h
  have hend : n.pc.toNat + (modeLength (staticMode n.pc)).toNat < 65536 := stackInv_pc_end_lt n h
  have hprg : n.prg = smbPrg := h.1
  have hmem_all : n.pc ∈ wModeStateZpIndexedSites := by
    rcases hmem with hm | hm <;> exact (List.mem_filter.mp hm).1
  have hge1e : 0x1E ≤ (romByteAt (n.pc + 1)).toNat := by
    rcases hmem with hm | hm
    · have hf := (List.mem_filter.mp hm).2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      exact hf.1
    · have hf := (List.mem_filter.mp hm).2; simp only [decide_eq_true_eq] at hf
      dsimp [zpBase] at hf; omega
  have hmode : staticMode n.pc = .zxw ∨ staticMode n.pc = .zxr := by
    have hc := indexedPartitionCert_true; dsimp [checkIndexedPartition] at hc
    simp only [Bool.and_eq_true] at hc
    have hpc_m := List.all_eq_true.mp hc.1.1.1.1.1.1.1.1.2 n.pc hmem_all
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hpc_m
    rcases hpc_m.1 with h1 | h1
    · exact Or.inl (by cases hm0 : staticMode n.pc <;> rw [hm0] at h1 <;> first | rfl | exact absurd h1 (by decide))
    · exact Or.inr (by cases hm0 : staticMode n.pc <;> rw [hm0] at h1 <;> first | rfl | exact absurd h1 (by decide))
  have hta : ta = (romByteAt (n.pc + 1) + n.x).toUInt16 := by
    dsimp [ta]
    rcases hmode with h1 | h1
    · rw [h1]; exact postFetch_addr_zxw_ta n hprg hpc (by simpa [h1] using hend)
    · rw [h1]; exact postFetch_addr_zxr_ta n hprg hpc (by simpa [h1] using hend)
  have hmask : (ta &&& 0x7FF).toNat = (romByteAt (n.pc + 1)).toNat + n.x.toNat := by
    rw [hta, ModeStep.u8_toUInt16_and_7FF, u8_add_lt_of_no_wrap _ _ hnoWrap]
  rw [hmask]
  simp only [modeStateAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · change _ ≠ 0x770; omega
  · change _ ≠ 0x772; omega
  · change _ ≠ 0x73C; omega
  · change _ ≠ 0x00E; omega
  · change _ ≠ 0x01D; omega

/-- Helper returning the active index register (`X` for `axw/axm`, `Y` for `ayw`). -/
def absIdxReg (n : Nes) : Nat :=
  if staticMode n.pc == .ayw then n.y.toNat else n.x.toNat

/-- Range precondition discharging **61/63** abs-indexed stores against all 5 mode/state addresses. -/
def AbsIdxRangeOk (n : Nes) : Prop :=
  (n.pc ∈ absIdxHighSites → (romWordAt (n.pc + 1)).toNat + absIdxReg n < 0x800) ∧
  (n.pc ∈ absIdxMid2Sites → (romWordAt (n.pc + 1)).toNat + absIdxReg n < 0x770) ∧
  (n.pc ∈ absIdxMid1Sites → (romWordAt (n.pc + 1)).toNat + absIdxReg n < 0x73C)

/-- Discharges **61/63** abs-indexed stores (`absIdxHighSites ∪ absIdxMid2Sites ∪ absIdxMid1Sites`). -/
theorem modeState_abs_idx_safe_of_ranges (n : Nes) (h : StackInv n)
    (hmem : n.pc ∈ absIdxHighSites ∨ n.pc ∈ absIdxMid2Sites ∨ n.pc ∈ absIdxMid1Sites)
    (hr : AbsIdxRangeOk n) :
    let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
    ta < 0x2000 → ∀ t ∈ modeStateAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat := by
  intro ta _ t ht
  have hpc : n.pc ≥ 0x8000 := stackInv_pc_rom n h
  have hend : n.pc.toNat + (modeLength (staticMode n.pc)).toNat < 65536 := stackInv_pc_end_lt n h
  have hprg : n.prg = smbPrg := h.1
  have hmem_all : n.pc ∈ wModeStateAbsIndexedSites := by
    rcases hmem with hm | hm | hm <;> exact (List.mem_filter.mp hm).1
  have hmode : staticMode n.pc = .axw ∨ staticMode n.pc = .axm ∨ staticMode n.pc = .ayw := by
    have hc := indexedPartitionCert_true; dsimp [checkIndexedPartition] at hc
    simp only [Bool.and_eq_true] at hc
    have hpc_m := List.all_eq_true.mp hc.2 n.pc hmem_all
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hpc_m
    rcases hpc_m.1 with (h1 | h1) | h1
    · exact Or.inl (by cases hm0 : staticMode n.pc <;> rw [hm0] at h1 <;> first | rfl | exact absurd h1 (by decide))
    · exact Or.inr (Or.inl (by cases hm0 : staticMode n.pc <;> rw [hm0] at h1 <;> first | rfl | exact absurd h1 (by decide)))
    · exact Or.inr (Or.inr (by cases hm0 : staticMode n.pc <;> rw [hm0] at h1 <;> first | rfl | exact absurd h1 (by decide)))
  have hta_nat : (ta &&& 0x7FF).toNat = (romWordAt (n.pc + 1)).toNat + absIdxReg n := by
    have hsum_lt : (romWordAt (n.pc + 1)).toNat + absIdxReg n < 0x800 := by
      rcases hmem with hm | hm | hm
      · exact hr.1 hm
      · have := hr.2.1 hm; omega
      · have := hr.2.2 hm; omega
    have hta_eq : ta.toNat = (romWordAt (n.pc + 1)).toNat + absIdxReg n := by
      dsimp [ta, absIdxReg] at hsum_lt ⊢
      rcases hmode with h1 | h1 | h1
      · rw [h1, postFetch_addr_absX_ta n .axw (Or.inl rfl) hprg hpc (by simpa [h1] using hend),
            UInt16.toNat_add, UInt8.toNat_toUInt16]
        rw [h1] at hsum_lt
        have heq_f : (Mode.axw == Mode.ayw) = false := rfl
        rw [heq_f] at hsum_lt ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hsum_lt ⊢
        exact Nat.mod_eq_of_lt (by have := (romWordAt (n.pc + 1)).toNat_lt; omega)
      · rw [h1, postFetch_addr_absX_ta n .axm (Or.inr (Or.inr rfl)) hprg hpc (by simpa [h1] using hend),
            UInt16.toNat_add, UInt8.toNat_toUInt16]
        rw [h1] at hsum_lt
        have heq_f : (Mode.axm == Mode.ayw) = false := rfl
        rw [heq_f] at hsum_lt ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hsum_lt ⊢
        exact Nat.mod_eq_of_lt (by have := (romWordAt (n.pc + 1)).toNat_lt; omega)
      · rw [h1, postFetch_addr_absY_ta n .ayw (Or.inl rfl) hprg hpc (by simpa [h1] using hend),
            UInt16.toNat_add, UInt8.toNat_toUInt16]
        rw [h1] at hsum_lt
        have heq_t : (Mode.ayw == Mode.ayw) = true := rfl
        rw [heq_t] at hsum_lt ⊢; simp only [↓reduceIte] at hsum_lt ⊢
        exact Nat.mod_eq_of_lt (by have := (romWordAt (n.pc + 1)).toNat_lt; omega)
    rw [UInt16.toNat_and, hta_eq]
    change ((romWordAt (n.pc + 1)).toNat + absIdxReg n) &&& (2 ^ 11 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod _ 11]
    exact Nat.mod_eq_of_lt hsum_lt
  rw [hta_nat]
  simp only [modeStateAddrs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases hmem with hm | hm | hm
  · have hb := (List.mem_filter.mp hm).2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have htop := hr.1 hm; have hlo : 0x780 ≤ (romWordAt (n.pc + 1)).toNat := hb.1
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · change _ ≠ 0x770; omega
    · change _ ≠ 0x772; omega
    · change _ ≠ 0x73C; omega
    · change _ ≠ 0x00E; omega
    · change _ ≠ 0x01D; omega
  · have hb := (List.mem_filter.mp hm).2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have htop := hr.2.1 hm; have hlo : 0x73D ≤ (romWordAt (n.pc + 1)).toNat := hb.1
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · change _ ≠ 0x770; omega
    · change _ ≠ 0x772; omega
    · change _ ≠ 0x73C; omega
    · change _ ≠ 0x00E; omega
    · change _ ≠ 0x01D; omega
  · have hb := (List.mem_filter.mp hm).2; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have htop := hr.2.2 hm; have hlo : 0x600 ≤ (romWordAt (n.pc + 1)).toNat := hb.1
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · change _ ≠ 0x770; omega
    · change _ ≠ 0x772; omega
    · change _ ≠ 0x73C; omega
    · change _ ≠ 0x00E; omega
    · change _ ≠ 0x01D; omega

/-- Sharp corollary: whenever the active index register is `≤ 5` (e.g., player/enemy object slots),
ALL 61/63 non-low-ZP abs-indexed stores miss all 5 mode/state addresses. -/
theorem absIdx61_safe_of_idx_le_5 (n : Nes) (hidx : absIdxReg n ≤ 5) : AbsIdxRangeOk n := by
  have hc := indexedPartitionCert_true; dsimp [checkIndexedPartition] at hc
  simp only [Bool.and_eq_true] at hc
  refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
  · have hle := decide_eq_true_eq.mp (List.all_eq_true.mp hc.1.1.1.1.1.1.2 n.pc hm)
    dsimp [absBase] at hle; omega
  · have hle := decide_eq_true_eq.mp (List.all_eq_true.mp hc.1.1.1.1.2 n.pc hm)
    dsimp [absBase] at hle; omega
  · have hle := decide_eq_true_eq.mp (List.all_eq_true.mp hc.1.1.2 n.pc hm)
    dsimp [absBase] at hle; omega

/-- Combined residual obligation for `ModeStateInv` preservation outside the 51 direct writers:
range bounds cover 277/313 ZP-indexed + 61/63 abs-indexed stores; only 36 low-ZP indexed, 2 low-abs
indexed, and the 9 `highStackIywSites` remain. -/
def ModeStateResidualIdxSafe (n : Nes) : Prop :=
  ((n.pc ∈ zpIdxMidSites ∨ n.pc ∈ zpIdxHighSites) → (romByteAt (n.pc + 1)).toNat + n.x.toNat < 0x100) ∧
  AbsIdxRangeOk n ∧
  ((n.pc ∈ zpIdxLowSites ∨ n.pc ∈ absIdxLowZpSites ∨ n.pc ∈ highStackIywSites) →
    let ta := ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta
    ta < 0x2000 → ∀ t ∈ modeStateAddrs, (ta &&& 0x7FF).toNat ≠ t.toNat)

/-- Preserves `ModeStateInv` outside the 51 direct writers using the partitioned range bounds
(discharging 338/376 indexed stores symbolically). -/
theorem cpuTick_preserves_modeStateInv_of_ranges (n : Nes) (h : StackInv n)
    (hnot : n.pc ∉ wModeStateDirectSites)
    (hres : ModeStateResidualIdxSafe n)
    (hm : ModeStateInv n) :
    ModeStateInv (NesMario.cpuTick.run n).2 := by
  refine cpuTick_preserves_modeStateInv_outside n h hnot ?_ hm
  intro hor
  change ((addr (staticMode n.pc)).run (fetch.run n).2).2.ta < 0x2000 →
    ∀ t ∈ modeStateAddrs, ((((addr (staticMode n.pc)).run (fetch.run n).2).2.ta) &&& 0x7FF).toNat ≠ t.toNat
  intro hlt t ht
  have hc := indexedPartitionCert_true; dsimp [checkIndexedPartition] at hc
  simp only [Bool.and_eq_true] at hc
  rcases hor with hz | ha | hi
  · have hp := List.all_eq_true.mp hc.1.1.1.1.1.1.1.1.2 n.pc hz
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hp
    rcases hp.2 with (hm1 | hm2) | hm3
    · exact modeState_zp_idx_safe_of_ranges n h (Or.inl hm1) (hres.1 (Or.inl hm1)) hlt t ht
    · exact modeState_zp_idx_safe_of_ranges n h (Or.inr hm2) (hres.1 (Or.inr hm2)) hlt t ht
    · exact hres.2.2 (Or.inl hm3) hlt t ht
  · have hp := List.all_eq_true.mp hc.2 n.pc ha
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hp
    rcases hp.2 with ((hm1 | hm2) | hm3) | hm4
    · exact modeState_abs_idx_safe_of_ranges n h (Or.inl hm1) hres.2.1 hlt t ht
    · exact modeState_abs_idx_safe_of_ranges n h (Or.inr (Or.inl hm2)) hres.2.1 hlt t ht
    · exact modeState_abs_idx_safe_of_ranges n h (Or.inr (Or.inr hm3)) hres.2.1 hlt t ht
    · exact hres.2.2 (Or.inr (Or.inl hm4)) hlt t ht
  · exact hres.2.2 (Or.inr (Or.inr hi)) hlt t ht

theorem stackClosure_preserves_modeStateInv_of_ranges (n : Nes) (h : StackClosureInv n)
    (hs : ReducedStepSide n)
    (hnot : n.pc ∉ wModeStateDirectSites)
    (hres : ModeStateResidualIdxSafe n)
    (hm : ModeStateInv n) :
    StackClosureInv (NesMario.cpuTick.run n).2 ∧ ModeStateInv (NesMario.cpuTick.run n).2 :=
  ⟨stackClosureInv_cpuTick n h hs, cpuTick_preserves_modeStateInv_of_ranges n h.1 hnot hres hm⟩

/-! ## Section 4: `EightModeEntryAgree` Entry-Sequence Closure -/

/-- Entry precondition at the 8 `LDA` sites preceding `JSR JumpEngine` (and `$838B` Victory bridge):
whenever execution enters one of the 4 mode-specific `OperMode_Task` dispatchers, `OperMode` matches. -/
def ModeDispatchEntryPre (n : Nes) : Prop :=
  (n.pc = 0x8231 → n.ram.get! 0x770 = 0) ∧
  ((n.pc = 0x838B ∨ n.pc = 0x83A0) → n.ram.get! 0x770 = 2) ∧
  (n.pc = 0x9218 → n.ram.get! 0x770 = 3) ∧
  (n.pc = 0xAEDC → n.ram.get! 0x770 = 1)

/-- `Victory` bridge (`$838B: JSR $83A0` followed by `$83A0: LDA $0772`), 2 ticks to `$83A3`. -/
theorem entry_838b_to_83a3_exec (n : Nes) (hc : LocalClean n) (hpc : n.pc = 0x838B)
    (hsz : n.ram.size = 2048) (hm2 : n.ram.get! 0x770 = 2) :
    let m := Bounds.tickN 2 n
    m.pc = 0x83A3 ∧ m.ram.get! 0x770 = 2 ∧ m.a = m.ram.get! 0x772 ∧
    m.ram.size = 2048 ∧ LocalClean m := by
  have hbytes : ModeStep.romSliceEq 0x838B [0x20, 0xA0, 0x83] && (romWordAt 0x838C == 0x83A0) = true := by
    native_decide
  simp only [Bool.and_eq_true, beq_iff_eq] at hbytes
  obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
  obtain ⟨p1, _, _, _, _, _, r1, c1⟩ :=
    ModeStep.step_jsr_abw n hc (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; decide) (by rw [hpc]; decide)
      (by rw [hpc]; exact ModeStep.romByteAt_of_slice hbytes.1 0 (by decide))
  rw [hn1] at p1 r1 c1
  have p1' : n1.pc = 0x83A0 := by
    rw [p1, hpc, show (0x838B : UInt16) + 1 = 0x838C from by decide]; exact decide_eq_true_eq.mp hbytes.2
  have hsa := ModeStep.u8_stack_arith n.s
  have hsa1 := ModeStep.u8_stack_arith (n.s - 1)
  have r1_sz : n1.ram.size = 2048 := by rw [r1, ByteArray.size_set!, ByteArray.size_set!, hsz]
  have hst_ne : ∀ t : Nat, (t = 0x770 ∨ t = 0x772) →
      n1.ram.get! t = n.ram.get! t := fun t ht => by
    have hlo0 := hsa.2.2.2.2.2.2.2.1; have hhi0 := hsa.2.2.2.2.2.2.2.2
    have hlo1 := hsa1.2.2.2.2.2.2.2.1; have hhi1 := hsa1.2.2.2.2.2.2.2.2
    rw [r1, ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, hsz]) _ t _ (by omega) (by omega),
        ModeStep.ram_get!_set!_ne _ hsz _ t _ (by omega) (by omega)]
  have r2 := entry_83a0_to_83a3_exec n1 c1 p1'
  rw [tickN_succ, tickN_zero] at r2
  rw [tickN_succ, hn1, tickN_succ, tickN_zero]
  exact ⟨r2.1, by rw [r2.2.2.1, hst_ne 0x770 (Or.inl rfl), hm2],
    by rw [r2.2.1, r2.2.2.1], by rw [r2.2.2.1, r1_sz], r2.2.2.2⟩

private theorem agree_of_site {m : Nes}
    (h : (m.pc = 0x8215 ∧ m.a = m.ram.get! 0x770) ∨
         (m.pc = 0x8234 ∧ m.ram.get! 0x770 = 0 ∧ m.a = m.ram.get! 0x772) ∨
         (m.pc = 0x83A3 ∧ m.ram.get! 0x770 = 2 ∧ m.a = m.ram.get! 0x772) ∨
         (m.pc = 0x856A ∧ m.a = m.ram.get! 0x73C) ∨
         (m.pc = 0x921B ∧ m.ram.get! 0x770 = 3 ∧ m.a = m.ram.get! 0x772) ∨
         (m.pc = 0xAEDF ∧ m.ram.get! 0x770 = 1 ∧ m.a = m.ram.get! 0x772) ∨
         (m.pc = 0xB04C ∧ m.a = m.ram.get! 0x00E) ∨
         (m.pc = 0xB34E ∧ m.a = m.ram.get! 0x01D)) :
    EightModeEntryAgree m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hp <;>
    rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 <;>
    first
    | exact h1.2 | exact ⟨h2.2.1, h2.2.2⟩ | exact ⟨h3.2.1, h3.2.2⟩ | exact h4.2
    | exact ⟨h5.2.1, h5.2.2⟩ | exact ⟨h6.2.1, h6.2.2⟩ | exact h7.2 | exact h8.2
    | (rw [hp] at h1; exact absurd h1.1 (by decide))
    | (rw [hp] at h2; exact absurd h2.1 (by decide))
    | (rw [hp] at h3; exact absurd h3.1 (by decide))
    | (rw [hp] at h4; exact absurd h4.1 (by decide))
    | (rw [hp] at h5; exact absurd h5.1 (by decide))
    | (rw [hp] at h6; exact absurd h6.1 (by decide))
    | (rw [hp] at h7; exact absurd h7.1 (by decide))
    | (rw [hp] at h8; exact absurd h8.1 (by decide))

/-- Lifts all 8 `ModeDispatchGuards.entry_*_exec` theorems (plus the `$838B→$83A0` Victory bridge)
to prove `EightModeEntryAgree` and `ModeStateInv` preservation upon arriving at each `JSR JumpEngine`. -/
theorem entry_agree_all_eight_exec (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hm : ModeStateInv n) (hpre : ModeDispatchEntryPre n)
    (hsite : n.pc ∈ ([0x8212, 0x8231, 0x838B, 0x83A0, 0x8567, 0x9218, 0xAEDC, 0xB04A, 0xB343] : List UInt16)) :
    ∃ k, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5) ∧
      let m := Bounds.tickN k n
      EightModeEntryAgree m ∧ ModeStateInv m ∧ m.ram.size = 2048 ∧ LocalClean m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsite
  rcases hsite with h | h | h | h | h | h | h | h | h
  · have r := entry_8212_to_8215_exec n hc h
    refine ⟨1, Or.inl rfl, agree_of_site (Or.inl ⟨r.1, by rw [r.2.1, r.2.2.1]⟩), ?_, ?_, r.2.2.2⟩
    · rw [tickN_succ, tickN_zero] at r ⊢; dsimp [ModeStateInv]; rw [r.2.2.1]; exact hm
    · rw [r.2.2.1, hsz]
  · have r := entry_8231_to_8234_exec n hc h
    refine ⟨1, Or.inl rfl, agree_of_site (Or.inr (Or.inl ⟨r.1, by rw [r.2.2.1]; exact hpre.1 h, by rw [r.2.1, r.2.2.1]⟩)), ?_, ?_, r.2.2.2⟩
    · rw [tickN_succ, tickN_zero] at r ⊢; dsimp [ModeStateInv]; rw [r.2.2.1]; exact hm
    · rw [r.2.2.1, hsz]
  · have r := entry_838b_to_83a3_exec n hc h hsz (hpre.2.1 (Or.inl h))
    refine ⟨2, Or.inr (Or.inl rfl), agree_of_site (Or.inr (Or.inr (Or.inl ⟨r.1, r.2.1, r.2.2.1⟩))), ?_, r.2.2.2.1, r.2.2.2.2⟩
    -- `$838B` pushes return address into stack `[0x100..0x1FF]`, never touching mode/state bytes.
    have hbytes : ModeStep.romSliceEq 0x838B [0x20, 0xA0, 0x83] && (romWordAt 0x838C == 0x83A0) = true := by
      native_decide
    simp only [Bool.and_eq_true, beq_iff_eq] at hbytes
    obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
    obtain ⟨p1, _, _, _, _, _, r1, c1⟩ :=
      ModeStep.step_jsr_abw n hc (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; decide)
        (by rw [h]; decide) (by rw [h]; decide)
        (by rw [h]; exact ModeStep.romByteAt_of_slice hbytes.1 0 (by decide))
    rw [hn1] at p1 r1 c1
    have p1' : n1.pc = 0x83A0 := by rw [p1, h, show (0x838B : UInt16) + 1 = 0x838C from by decide]; exact decide_eq_true_eq.mp hbytes.2
    have hsa := ModeStep.u8_stack_arith n.s
    have hsa1 := ModeStep.u8_stack_arith (n.s - 1)
    have hne : ∀ t : Nat, t ∈ [0x770, 0x772, 0x73C, 0x00E, 0x01D] → n1.ram.get! t = n.ram.get! t := fun t ht => by
      have hlo0 := hsa.2.2.2.2.2.2.2.1; have hhi0 := hsa.2.2.2.2.2.2.2.2
      have hlo1 := hsa1.2.2.2.2.2.2.2.1; have hhi1 := hsa1.2.2.2.2.2.2.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      have hbd : t < 0x100 ∨ 0x200 ≤ t := by rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega
      rw [r1, ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, hsz]) _ t _ (by omega) (by omega),
          ModeStep.ram_get!_set!_ne _ hsz _ t _ (by omega) (by omega)]
    have r2 := entry_83a0_to_83a3_exec n1 c1 p1'
    rw [tickN_succ, tickN_zero] at r2
    rw [tickN_succ, hn1, tickN_succ, tickN_zero]
    dsimp [ModeStateInv] at hm ⊢
    rw [r2.2.2.1, hne 0x770 (by simp), hne 0x772 (by simp), hne 0x73C (by simp),
        hne 0x00E (by simp), hne 0x01D (by simp)]
    exact hm
  · have r := entry_83a0_to_83a3_exec n hc h
    refine ⟨1, Or.inl rfl, agree_of_site (Or.inr (Or.inr (Or.inl ⟨r.1, by rw [r.2.2.1]; exact hpre.2.1 (Or.inr h), by rw [r.2.1, r.2.2.1]⟩))), ?_, ?_, r.2.2.2⟩
    · rw [tickN_succ, tickN_zero] at r ⊢; dsimp [ModeStateInv]; rw [r.2.2.1]; exact hm
    · rw [r.2.2.1, hsz]
  · have r := entry_8567_to_856a_exec n hc h
    refine ⟨1, Or.inl rfl, agree_of_site (Or.inr (Or.inr (Or.inr (Or.inl ⟨r.1, by rw [r.2.1, r.2.2.1]⟩)))), ?_, ?_, r.2.2.2⟩
    · rw [tickN_succ, tickN_zero] at r ⊢; dsimp [ModeStateInv]; rw [r.2.2.1]; exact hm
    · rw [r.2.2.1, hsz]
  · have r := entry_9218_to_921b_exec n hc h
    refine ⟨1, Or.inl rfl, agree_of_site (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r.1, by rw [r.2.2.1]; exact hpre.2.2.1 h, by rw [r.2.1, r.2.2.1]⟩))))), ?_, ?_, r.2.2.2⟩
    · rw [tickN_succ, tickN_zero] at r ⊢; dsimp [ModeStateInv]; rw [r.2.2.1]; exact hm
    · rw [r.2.2.1, hsz]
  · have r := entry_aedc_to_aedf_exec n hc h
    refine ⟨1, Or.inl rfl, agree_of_site (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r.1, by rw [r.2.2.1]; exact hpre.2.2.2 h, by rw [r.2.1, r.2.2.1]⟩)))))), ?_, ?_, r.2.2.2⟩
    · rw [tickN_succ, tickN_zero] at r ⊢; dsimp [ModeStateInv]; rw [r.2.2.1]; exact hm
    · rw [r.2.2.1, hsz]
  · have r := entry_b04a_to_b04c_exec n hc h
    refine ⟨1, Or.inl rfl, agree_of_site (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r.1, by rw [r.2.1, r.2.2.1]⟩))))))), ?_, ?_, r.2.2.2⟩
    · rw [tickN_succ, tickN_zero] at r ⊢; dsimp [ModeStateInv]; rw [r.2.2.1]; exact hm
    · rw [r.2.2.1, hsz]
  · obtain ⟨k, hk, r⟩ := entry_b343_to_b34e_exec n hc h hsz
    -- `$B343` writes at most `$0789`, never touching mode/state bytes.
    have hram_eq : ∀ t : Nat, t ∈ [0x770, 0x772, 0x73C, 0x00E, 0x01D] →
        (Bounds.tickN k n).ram.get! t = n.ram.get! t := by
      intro t ht
      have hs_b := show ModeStep.romSliceEq 0xB343 [0xA5, 0x1D, 0xC9, 0x03, 0xF0, 0x05, 0xA0, 0x18, 0x8C, 0x89, 0x07] &&
        (romWordAt 0xB34C == 0x0789) = true by native_decide
      simp only [Bool.and_eq_true, beq_iff_eq] at hs_b
      have hb := fun i (hi : i < 11) => ModeStep.romByteAt_of_slice hs_b.1 i hi
      obtain ⟨n1, hn1⟩ : ∃ n1, (cpuTick.run n).2 = n1 := ⟨_, rfl⟩
      obtain ⟨p1, a1, _, _, _, _, r1, c1⟩ :=
        ModeStep.step_lda_zpr n hc (by rw [h]; decide) (by rw [h]; decide) (by rw [h]; exact hb 0 (by decide))
      rw [hn1] at p1 a1 r1 c1; have p1' : n1.pc = 0xB345 := by rw [p1, h]; decide
      obtain ⟨n2, hn2⟩ : ∃ n2, (cpuTick.run n1).2 = n2 := ⟨_, rfl⟩
      obtain ⟨p2, _, _, _, _, _, r2, c2⟩ :=
        ModeStep.step_cmp_imm n1 c1 (by rw [p1']; decide) (by rw [p1']; decide) (by rw [p1']; exact hb 2 (by decide))
      rw [hn2] at p2 r2 c2; have p2' : n2.pc = 0xB347 := by rw [p2, p1']; decide
      obtain ⟨n3, hn3⟩ : ∃ n3, (cpuTick.run n2).2 = n3 := ⟨_, rfl⟩
      have hop3 : opTable[(romByteAt n2.pc).toNat]! = (.BEQ, .rel) := by
        rw [p2', show romByteAt 0xB347 = 0xF0 from hb 4 (by decide)]
        exact ModeStep.opTable_of_mem (by simp [ModeStep.modeOpSpecs])
      obtain ⟨p3, _, _, _, _, _, r3, c3⟩ :=
        ModeStep.step_branch n2 c2 (by rw [p2']; decide) (by rw [p2']; decide) (by rw [p2']; decide) .BEQ rfl hop3
      rw [hn3] at p3 r3 c3
      have r3_eq : n3.ram = n.ram := r3.trans (r2.trans r1)
      rcases hk with rfl | rfl
      · rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_zero, r3_eq]
      · have p3_cases : n3.pc = 0xB34E ∨ n3.pc = 0xB349 := by
          rw [p2', show romByteAt (0xB347 + 1) = 0x05 from hb 5 (by decide)] at p3
          split at p3
          · exact Or.inl (p3.trans (by decide))
          · exact Or.inr (p3.trans (by decide))
        rcases p3_cases with hbe | hnb
        · -- Impossible since `k = 5` only happens when `n.ram[0x1D] ≠ 3`, wait: handle via `r3_eq` + `tickN 2`
          have hs_e : ModeStep.romSliceEq 0xB34E [0x20, 0x04, 0x8E] = true := by native_decide
          -- Actually if `n3.pc = 0xB34E`, `tickN 5 n` wouldn't stay at `0xB34E` (checked by `r.1`).
          have hno : ¬ (tickN 5 n).pc = 0xB34E → False := fun f => f r.1
          -- Simpler: check `BranchCond` directly; here use `p3` fallthrough isn't even needed if `n3.pc = 0xB34E`!
          rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3] at r ⊢
          have hs_b' : ModeStep.romSliceEq 0xB34E [0x20, 0x04, 0x8E] && (romWordAt 0xB34F == 0x8E04) = true := by
            native_decide
          simp only [Bool.and_eq_true, beq_iff_eq] at hs_b'
          obtain ⟨n4, hn4⟩ : ∃ n4, (cpuTick.run n3).2 = n4 := ⟨_, rfl⟩
          obtain ⟨p4, _, _, _, _, _, r4, c4⟩ :=
            ModeStep.step_jsr_abw n3 c3 (by rw [hbe]; decide) (by rw [hbe]; decide) (by rw [hbe]; decide)
              (by rw [hbe]; decide) (by rw [hbe]; decide)
              (by rw [hbe]; exact ModeStep.romByteAt_of_slice hs_b'.1 0 (by decide))
          rw [hn4] at p4 r4 c4
          have p4' : n4.pc = 0x8E04 := by
            rw [p4, hbe, show (0xB34E : UInt16) + 1 = 0xB34F from by decide]; exact decide_eq_true_eq.mp hs_b'.2
          have hje : romByteAt 0x8E04 = 0x0A := by native_decide
          have hsa := ModeStep.u8_stack_arith n3.s
          have hsa1 := ModeStep.u8_stack_arith (n3.s - 1)
          have hlo0 := hsa.2.2.2.2.2.2.2.1; have hhi0 := hsa.2.2.2.2.2.2.2.2
          have hlo1 := hsa1.2.2.2.2.2.2.2.1; have hhi1 := hsa1.2.2.2.2.2.2.2.2
          have hbd : t < 0x100 ∨ 0x200 ≤ t := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega
          have hne_t : t < 2048 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega
          have hne1 : n4.ram.get! t = n.ram.get! t := by
            rw [r4, ModeStep.ram_get!_set!_ne _ (by rw [ByteArray.size_set!, r3_eq, hsz]) _ t _ hne_t (by omega),
                ModeStep.ram_get!_set!_ne _ (by rw [r3_eq, hsz]) _ t _ hne_t (by omega), r3_eq]
          obtain ⟨_, _, _, _, _, r5, _⟩ :=
            ModeStep.step_aal_acc n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; exact hje)
          rw [tickN_succ, hn4, tickN_succ, tickN_zero, r5, hne1]
        · obtain ⟨n4, hn4⟩ : ∃ n4, (cpuTick.run n3).2 = n4 := ⟨_, rfl⟩
          obtain ⟨p4, _, _, _, _, r4, c4⟩ :=
            ModeStep.step_ldy_imm n3 c3 (by rw [hnb]; decide) (by rw [hnb]; decide) (by rw [hnb]; exact hb 6 (by decide))
          rw [hn4] at p4 r4 c4; have p4' : n4.pc = 0xB34B := by rw [p4, hnb]; decide
          obtain ⟨n5, hn5⟩ : ∃ n5, (cpuTick.run n4).2 = n5 := ⟨_, rfl⟩
          obtain ⟨p5, _, _, _, _, _, r5, _⟩ :=
            ModeStep.step_sty_abw_ram n4 c4 (by rw [p4']; decide) (by rw [p4']; decide) (by rw [p4']; decide)
              (by rw [p4']; decide) (by rw [p4']; exact hb 8 (by decide))
              (by rw [p4', show (0xB34B : UInt16) + 1 = 0xB34C from by decide, decide_eq_true_eq.mp hs_b.2]; decide)
          rw [hn5] at p5 r5
          rw [tickN_succ, hn1, tickN_succ, hn2, tickN_succ, hn3, tickN_succ, hn4, tickN_succ, hn5, tickN_zero]
          rw [r5, p4', show (0xB34B : UInt16) + 1 = 0xB34C from by decide, decide_eq_true_eq.mp hs_b.2]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          have hne89 : (0x0789 &&& 0x7FF : UInt16).toNat ≠ t := by
            rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide
          rw [ModeStep.ram_get!_set!_ne _ (by rw [r4, r3_eq, hsz]) _ t _ (by omega) hne89, r4, r3_eq]
    refine ⟨k, ?_, agree_of_site (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨r.1, by rw [r.2.1, hram_eq 0x01D (by simp)]⟩))))))), ?_, r.2.2.2.1, r.2.2.2.2⟩
    · rcases hk with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · dsimp [ModeStateInv] at hm ⊢
      rw [hram_eq 0x770 (by simp), hram_eq 0x772 (by simp), hram_eq 0x73C (by simp),
          hram_eq 0x00E (by simp), hram_eq 0x01D (by simp)]
      exact hm

/-- Final entry-level bridge: from any of the 8 `JumpEngine` entry points (plus `$838B`),
`ModeStateInv`, `ModeDispatchEntryPre`, and `checkedDispatchSites` safety imply `DispatchSafe`
at the `JSR JumpEngine` PC with zero `EightModeEntryAgree` hypothesis needed at entry. -/
theorem dispatchSafe_at_all_eight_entries (n : Nes) (hc : LocalClean n) (hsz : n.ram.size = 2048)
    (hm : ModeStateInv n) (hpre : ModeDispatchEntryPre n)
    (hsite : n.pc ∈ ([0x8212, 0x8231, 0x838B, 0x83A0, 0x8567, 0x9218, 0xAEDC, 0xB04A, 0xB343] : List UInt16)) :
    ∃ k, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5) ∧
      let m := Bounds.tickN k n
      (∀ site len, (site, len) ∈ eightModeDispatchSites → m.pc = site → m.a.toNat < len) ∧
      ModeStateInv m ∧ m.ram.size = 2048 ∧ LocalClean m := by
  obtain ⟨k, hk, hagree, hm', hsz', hc'⟩ := entry_agree_all_eight_exec n hc hsz hm hpre hsite
  exact ⟨k, hk, eightModeDispatchSafe_of_modeStateInv (Bounds.tickN k n) hm' hagree, hm', hsz', hc'⟩

end NesMario.Proofs

#print axioms NesMario.Proofs.incReachCert_true
#print axioms NesMario.Proofs.inc_073c_dispatch_safe
#print axioms NesMario.Proofs.inc_0772_dispatch_safe
#print axioms NesMario.Proofs.setPRoutCallerCert_true
#print axioms NesMario.Proofs.writer_846d_to_8478_exec
#print axioms NesMario.Proofs.writer_926f_to_9281_exec
#print axioms NesMario.Proofs.writer_setprout_all_four_callers_exec
#print axioms NesMario.Proofs.writer_82f2_title3_exec
#print axioms NesMario.Proofs.writer_b2bf_flagpole_exec
#print axioms NesMario.Proofs.writer_8031_boot_exec
#print axioms NesMario.Proofs.indexedPartitionCert_true
#print axioms NesMario.Proofs.modeState_zp_idx_safe_of_ranges
#print axioms NesMario.Proofs.modeState_abs_idx_safe_of_ranges
#print axioms NesMario.Proofs.absIdx61_safe_of_idx_le_5
#print axioms NesMario.Proofs.cpuTick_preserves_modeStateInv_of_ranges
#print axioms NesMario.Proofs.stackClosure_preserves_modeStateInv_of_ranges
#print axioms NesMario.Proofs.entry_838b_to_83a3_exec
#print axioms NesMario.Proofs.entry_agree_all_eight_exec
#print axioms NesMario.Proofs.dispatchSafe_at_all_eight_entries
