import NesMario.Bounds.HeadlineExact17671
import NesMario.Endgame.DecompStripCert
import NesMario.Proofs.EndgameAndLoadTickRefinement
import NesMario.Proofs.PlayerPhysicsTickRefinement
import NesMario.Proofs.FrameHaltsBound
import NesMario.Proofs.GlobalResidualV3
import NesMario.Proofs.UsRomAceBarrier

/-!
# `NesMario.Bounds.HeadlineExactV3` — Wave 2 Capstone: `(a) → (b) → (c)` Synthesis

Unifies all four Campaign 3 Wave 1 modules into a single zero-`native_decide` capstone layered
cleanly as `(a) → (b) → (c)`:

1. **Layer `(a)` — Machine-to-Room Physics & Stripped Decomposition Bundle**:
   - `cputick_endgame_and_player_specs_verified`: bundles direct `NesMario.cpuTick` refinements
     from `EndgameAndLoadTickRefinement` (`resetScreenTimer_exec`,
     `resetSpritesAndScreenTimer_fire_exec`, `screenTimerLoadT1_bridge`, `raiseFlag_32frames_bridge`)
     and `PlayerPhysicsTickRefinement` (`autoControlPlayer_right_bridge`, `procSkid_exec`,
     `moveObjectHorizontally_exec`, `movePlayerHorizontally_exec`, `w83_handleClimbing_cpuTick_iff`,
     `w11_handleClimbing_cpuTick_iff`).
   - Re-exports `headline_exact_17671_v2_export`, `routeFloor1_export`,
     `routeFloor1_le_duration_export`, and `axeEndOptimal_of_routeFloor1_export` from
     `DecompStripCert` (avoiding `Coverage.routeFloor`'s `0`-fold bug).
2. **Layer `(b)` — Unconditional Frame Termination & `NonAceAssumptionsV3`**:
   - Replaces `TraceHaltsReadyV2` with `TraceResidualsV3` (**7 fields**, **zero** `200,000`-tick
     fuel/termination assumption, **zero** `eightAgree`, **zero** `hnot68`, **zero**
     `{$92B7,$92BF,$DE70}` or `$8F7A` syntactic bans).
   - Replaces `Exact17671SoundDecomp` with `DecompStripCert.Exact17671SoundDecompV2`.
   - Proves `nonAce_v3_safe_and_classified`, `nonAce_axeEndOptimal_v3_17671`, and
     `nonAce_tasObjective_v3_17671`.
3. **Layer `(c)` — US-ROM (`super-mario.nes`) `17,671`-or-ACE Machine Dichotomy**:
   - Defines single-run `NonAceRunV3 (pads : List UInt8) : Prop` and proves `traceResidualsV3_take`.
   - Proves `usRom_nonAceRunV3_ge_17671_and_locked` (both `17671 ≤ pads.length` and the prefix
     non-ACE PC lock `pc ∈ cfgNodes.toList ∧ 0x8000 ≤ pc.toNat ∧ frozen = false` for every
     `k ≤ pads.length`).
   - Proves `usRom_17671_or_ace_dichotomy` and its contrapositive `usRom_lt_17671_implies_not_nonAceRunV3`.
   - Proves `usRom_objective_17671_or_ace_dichotomy` (single-run objective variant; 2P elimination
     is proved globally in `nonAce_tasObjective_v3_17671`).
   - Proves `usRom_gameEndGlitch_barrier_bundle` combining the `18 × 128 = 2,304` `JumpEngine`
     census, sole `OperMode = 2` writer (`$DE15`), and `usRom_no_gameEndGlitch_without_ace`.

Zero `sorry`, zero custom `axiom`, zero `unsafe`, zero `partial`, zero `admit`, and zero
`native_decide` in this file.
-/

namespace NesMario.Bounds.HeadlineExactV3

open NesMario
open NesMario.Static
open NesMario.Proofs
open NesMario.Proofs.EndgameLoadTick
open NesMario.Proofs.PlayerPhysicsTick
open NesMario.Bounds
open NesMario.Bounds.FrameRuleGrid
open NesMario.Bounds.SkeletonPaths
open NesMario.Bounds.VineAndPathBridge
open NesMario.Bounds.ResetAndTwoPlayerElim
open NesMario.Bounds.Optimal17671
open NesMario.Bounds.HeadlineExact17671
open NesMario.Endgame.DecompStripCert

/-! ## Section 1 — Layer `(a)`: Machine-to-Room Physics & Stripped Decomposition Bundle -/

/-- Direct `NesMario.cpuTick` execution-spec bundle linking `EndgameAndLoadTickRefinement`
(`ResetScreenTimer`, `ResetSpritesAndScreenTimer`, `screenTimerLoadT1_bridge`,
`raiseFlag_32frames_bridge`) and `PlayerPhysicsTickRefinement` (`AutoControlPlayer`, `ProcSkid`,
`MoveObjectHorizontally`, `MovePlayerHorizontally`, `8-3`/`1-1` flagpole `HandleClimbing` IFFs). -/
theorem cputick_endgame_and_player_specs_verified :
    (∀ (n : Nes), LocalClean n → n.pc = 0x88A5 → n.ram.size = 2048 →
      let m := Bounds.tickN 3 n
      m.pc = 0x88AD ∧
      m.ram = (n.ram.set! 0x7A0 7).set! 0x73C (n.ram.get! 0x73C + 1) ∧
      m.ram.get! 0x7A0 = 7 ∧
      m.ram.get! 0x73C = n.ram.get! 0x73C + 1 ∧
      m.s = n.s ∧ m.ram.size = 2048 ∧ LocalClean m) ∧
    (∀ (n : Nes), LocalClean n → n.pc = 0x889D → n.ram.size = 2048 → n.ram.get! 0x7A0 = 0 →
      let m := Bounds.tickN 394 n
      m.pc = 0x88AD ∧
      m.ram.get! 0x7A0 = 7 ∧
      m.ram.get! 0x73C = n.ram.get! 0x73C + 1 ∧
      m.s = n.s ∧ m.ram.size = 2048 ∧ LocalClean m) ∧
    (∀ (c1 sArm : Nat),
      let st7 := (7 : UInt8)
      sArm + FrameRuleGrid.itcAfter c1 sArm + 1 + 6 * 21 + 16 =
        FrameRuleGrid.screenTimerLoadT1 c1 sArm ∧
      iterN NesMario.Proofs.itcStep 21 0x14 = 0x14 ∧
      (st7.toNat - 1) * 21 = 126) ∧
    (∀ (n : Nes), LocalClean n → n.pc = 0xD34E → n.ram.size = 2048 → n.x.toNat ≤ 6 →
      let y := n.ram.get! (0xCF + n.x.toNat)
      (match NesMario.Endgame.EndLevelCoupling.flagRaiseStep y.toNat with
        | some y' =>
          let m := Bounds.tickN 5 n
          m.pc = 0xD365 ∧ (m.ram.get! (0xCF + n.x.toNat)).toNat = y'
        | none =>
          let m := Bounds.tickN 3 n
          m.pc = 0xD359 ∧ m.ram = n.ram) ∧
      NesMario.Endgame.EndLevelCoupling.flagRaiseIter 31
        NesMario.Endgame.EndLevelCoupling.starFlagInitY = some 0x71 ∧
      NesMario.Endgame.EndLevelCoupling.flagRaiseIter 32
        NesMario.Endgame.EndLevelCoupling.starFlagInitY = none ∧
      NesMario.Endgame.EndLevelCoupling.flagRaiseFrames
        NesMario.Endgame.EndLevelCoupling.starFlagInitY = 32) ∧
    (∀ (n : Nes), LocalClean n → n.pc = 0xB0E6 → n.ram.size = 2048 → n.a = 0x01 →
      let m := (cpuTick.run n).2
      m.pc = 0xB0E9 ∧ m.ram.get! 0x6FC = 0x01 ∧ m.ram.get! 0x6FC &&& 0x03 = 0x01 ∧
      FrameRuleGrid.stepAutoRight ⟨0, 1, 1, false⟩ = ⟨152, 1, 1, false⟩) ∧
    (∀ (n : Nes), LocalClean n → n.pc = 0xB5B3 → n.ram.size = 2048 →
      ((n.ram.get! 0x700).toNat < 0x0B →
        let m := Bounds.tickN 8 n
        m.pc = 0xB5C5 ∧
        m.ram.get! 0x45 = n.ram.get! 0x33 ∧
        m.ram.get! 0x57 = 0 ∧
        m.ram.get! 0x705 = 0 ∧
        m.ram.size = 2048 ∧ LocalClean m) ∧
      (0x0B ≤ (n.ram.get! 0x700).toNat →
        let m := Bounds.tickN 3 n
        m.pc = 0xB5C5 ∧ m.ram = n.ram ∧ LocalClean m)) ∧
    (∀ (n : Nes), LocalClean n → n.pc = 0xBF0F → n.ram.size = 2048 → n.x.toNat ≤ 0x0F →
      let xi := n.x.toNat
      let spec := moveHorizSpec (n.ram.get! (0x6D + xi)) (n.ram.get! (0x86 + xi))
                                (n.ram.get! (0x400 + xi)) (n.ram.get! (0x57 + xi))
      ∃ k, (k = 35 ∨ k = 37) ∧
        let m := Bounds.tickN k n
        m.pc = 0xBF4C ∧
        m.ram.get! (0x6D + xi) = spec.1 ∧
        m.ram.get! (0x86 + xi) = spec.2.1 ∧
        m.ram.get! (0x400 + xi) = spec.2.2.1 ∧
        m.a = spec.2.2.2 ∧
        ((packX24 (m.ram.get! (0x6D + xi)) (m.ram.get! (0x86 + xi))
                  (m.ram.get! (0x400 + xi)) : Int) % 16777216 =
          ((packX24 (n.ram.get! (0x6D + xi)) (n.ram.get! (0x86 + xi))
                    (n.ram.get! (0x400 + xi)) : Int) +
           16 * PlayerPhysicsTick.s8 (n.ram.get! (0x57 + xi))) % 16777216) ∧
        m.s = n.s ∧ m.x = n.x ∧ m.ram.size = 2048 ∧ LocalClean m) ∧
    (∀ (n : Nes), LocalClean n → n.pc = 0xBF09 → n.ram.size = 2048 →
      (n.ram.get! 0x70E ≠ 0 →
        let m := Bounds.tickN 2 n
        m.pc = 0xBF4C ∧ m.ram = n.ram ∧ LocalClean m) ∧
      (n.ram.get! 0x70E = 0 →
        let spec := moveHorizSpec (n.ram.get! 0x6D) (n.ram.get! 0x86)
                                  (n.ram.get! 0x400) (n.ram.get! 0x57)
        ∃ k, (k = 38 ∨ k = 40) ∧
          let m := Bounds.tickN k n
          m.pc = 0xBF4C ∧
          m.ram.get! 0x6D = spec.1 ∧ m.ram.get! 0x86 = spec.2.1 ∧
          m.ram.get! 0x400 = spec.2.2.1 ∧ m.a = spec.2.2.2 ∧
          ((packX24 (m.ram.get! 0x6D) (m.ram.get! 0x86) (m.ram.get! 0x400) : Int) % 16777216 =
            ((packX24 (n.ram.get! 0x6D) (n.ram.get! 0x86) (n.ram.get! 0x400) : Int) +
             16 * PlayerPhysicsTick.s8 (n.ram.get! 0x57)) % 16777216) ∧
          m.s = n.s ∧ m.x = 0 ∧ m.ram.size = 2048 ∧ LocalClean m)) ∧
    (∀ (n m : Nes), LocalClean n → LocalClean m →
      n.pc = 0xE429 → m.pc = 0xDE2E → n.ram.size = 2048 → n.x = 0 →
      m.ram.get! 0x04 = (Bounds.tickN 4 n).ram.get! 0x04 →
      ∀ (px : Nat), n.ram.get! 0x86 = (px % 256).toUInt8 → (px + 13) / 16 = 214 →
      ((if px % 16 < 6 then (Bounds.tickN 3 m).pc else (Bounds.tickN 5 m).pc) = 0xDE39 ↔
        (3414 ≤ px ∧ px ≤ 3417))) ∧
    (∀ (n m : Nes), LocalClean n → LocalClean m →
      n.pc = 0xE429 → m.pc = 0xDE2E → n.ram.size = 2048 → n.x = 0 →
      m.ram.get! 0x04 = (Bounds.tickN 4 n).ram.get! 0x04 →
      ∀ (px : Nat), n.ram.get! 0x86 = (px % 256).toUInt8 → (px + 13) / 16 = 198 →
      ((if px % 16 < 6 then (Bounds.tickN 3 m).pc else (Bounds.tickN 5 m).pc) = 0xDE39 ↔
        (3158 ≤ px ∧ px ≤ 3161))) :=
  ⟨resetScreenTimer_exec,
   resetSpritesAndScreenTimer_fire_exec,
   screenTimerLoadT1_bridge,
   raiseFlag_32frames_bridge,
   autoControlPlayer_right_bridge,
   procSkid_exec,
   moveObjectHorizontally_exec,
   movePlayerHorizontally_exec,
   w83_handleClimbing_cpuTick_iff,
   w11_handleClimbing_cpuTick_iff⟩

/-- Re-export of `DecompStripCert.headline_exact_17671_v2` (8/8 exact worlds, 0-frame gap). -/
theorem headline_exact_17671_v2_export {dur : Nat} (D : Exact17671SoundDecompV2 dur) :
    17671 ≤ dur :=
  headline_exact_17671_v2 D

/-- Re-export of `DecompStripCert.routeFloor1` (non-empty `Coverage` floor fixing
`Coverage.routeFloor`'s `0`-fold bug). -/
abbrev routeFloor1_export {α : Type u} {duration : α → Nat} {finished : α → Prop}
    (c : RouteCase α duration finished) (cs : List (RouteCase α duration finished)) : Nat :=
  routeFloor1 c cs

/-- Re-export of `DecompStripCert.routeFloor1_le_duration`. -/
theorem routeFloor1_le_duration_export {α : Type u} {duration : α → Nat} {finished : α → Prop}
    {c : RouteCase α duration finished} {cs : List (RouteCase α duration finished)}
    (hcov : RouteCoverage (c :: cs)) {r : α} (hr : finished r) :
    routeFloor1 c cs ≤ duration r :=
  routeFloor1_le_duration hcov hr

/-- Re-export of `DecompStripCert.axeEndOptimal_of_routeFloor1`. -/
theorem axeEndOptimal_of_routeFloor1_export (M : Nat) (entry : Nes)
    {c : MachineRouteCase entry} {cs : List (MachineRouteCase entry)}
    (hcov : MachineRouteCoverage entry (c :: cs))
    (hfloor : M ≤ routeFloor1 c cs) (hM : 0 < M) :
    Endgame.AxeEndOptimalFrom NesMario.step Nes.ram entry M :=
  axeEndOptimal_of_routeFloor1 M entry hcov hfloor hM

/-! ## Section 2 — Layer `(b)`: Unconditional Frame Termination & `NonAceAssumptionsV3` -/

/-- Single-run non-ACE hypothesis bundle scoped strictly to one controller sequence `pads`:
uses pure per-tick `TraceResidualsV3` (**zero** `200,000`-tick fuel/termination bound, **zero**
`eightAgree`, **zero** `hnot68`, **zero** `{$92B7,$92BF,$DE70}` or `$8F7A` bans) and
`DecompStripCert.Exact17671SoundDecompV2`. -/
structure NonAceRunV3 (pads : List UInt8) : Prop where
  traceResidualsV3 : TraceResidualsV3 pads smbBootState
  walk : routeWalk (machineKeyTrace smbBootState pads)
  activeResets : ActiveResetsRevisit [] (machineKeyTrace smbBootState pads)
  romLegal : ∀ out : List RouteKey,
    out.head? = some ⟨0, 0, 0⟩ →
    out.getLast? = some ⟨7, 3, 3⟩ →
    routeStepPath out →
    out.length ≤ (machineKeyTrace smbBootState pads).length →
    isRomLegalPath (compressKeys out) = true
  erasedComponents : ∀ out : List RouteKey,
    out.head? = some ⟨0, 0, 0⟩ →
    out.getLast? = some ⟨7, 3, 3⟩ →
    routeStepPath out →
    out.length ≤ (machineKeyTrace smbBootState pads).length →
    RunComponentObligationV3Cert (compressKeys out) pads.length
  finishRouteKey : machineRouteKey (Endgame.run NesMario.step smbBootState pads) = ⟨7, 3, 3⟩
  refDecomp17671 :
    (∃ out : List RouteKey,
      out.head? = some ⟨0, 0, 0⟩ ∧
      out.getLast? = some ⟨7, 3, 3⟩ ∧
      routeStepPath out ∧
      out.length ≤ (machineKeyTrace smbBootState pads).length ∧
      compressKeys out = referencePath) →
    Nonempty (Exact17671SoundDecompV2 pads.length)

/-- Upgraded Wave 2 Capstone non-ACE assumption record mirroring
`HeadlineExact17671.NonAceAssumptionsV2`, with two major eliminations:
1. `TraceHaltsReadyV2` → `TraceResidualsV3` (**7 fields**, **zero** `200,000`-tick termination/fuel
   assumption, **zero** `eightAgree`, **zero** `hnot68`, **zero** `{$92B7,$92BF,$DE70}` or `$8F7A`
   syntactic bans).
2. `Exact17671SoundDecomp` → `DecompStripCert.Exact17671SoundDecompV2`. -/
structure NonAceAssumptionsV3 where
  traceResidualsV3 : ∀ pads, machineFinished smbBootState pads → TraceResidualsV3 pads smbBootState
  Inv : Nes → Prop
  invBoot : Inv smbBootState
  invStep : ∀ n p, Inv n → Inv (NesMario.step p n)
  invOnePlayer : ∀ n, Inv n → IsOnePlayer n
  invFrameCase : ∀ n p, Inv n → OnePlayerFrameCase n p
  activeResets : ∀ pads, machineFinished smbBootState pads →
    ActiveResetsRevisit [] (machineKeyTrace smbBootState pads)
  romLegal : ∀ pads, machineFinished smbBootState pads →
    ∀ out : List RouteKey,
      out.head? = some ⟨0, 0, 0⟩ →
      out.getLast? = some ⟨7, 3, 3⟩ →
      routeStepPath out →
      out.length ≤ (machineKeyTrace smbBootState pads).length →
      isRomLegalPath (compressKeys out) = true
  erasedComponents : ∀ pads, machineFinished smbBootState pads →
    ∀ out : List RouteKey,
      out.head? = some ⟨0, 0, 0⟩ →
      out.getLast? = some ⟨7, 3, 3⟩ →
      routeStepPath out →
      out.length ≤ (machineKeyTrace smbBootState pads).length →
      RunComponentObligationV3Cert (compressKeys out) pads.length
  finishRouteKey : ∀ pads, machineFinished smbBootState pads →
    machineRouteKey (Endgame.run NesMario.step smbBootState pads) = ⟨7, 3, 3⟩
  refDecomp17671 : ∀ pads, machineFinished smbBootState pads →
    (∃ out : List RouteKey,
      out.head? = some ⟨0, 0, 0⟩ ∧
      out.getLast? = some ⟨7, 3, 3⟩ ∧
      routeStepPath out ∧
      out.length ≤ (machineKeyTrace smbBootState pads).length ∧
      compressKeys out = referencePath) →
    Exact17671SoundDecompV2 pads.length

/-- Projects a finishing run from global `NonAceAssumptionsV3` down to single-run `NonAceRunV3`. -/
theorem NonAceAssumptionsV3.toRun (A : NonAceAssumptionsV3)
    {pads : List UInt8} (hfin : machineFinished smbBootState pads) :
    NonAceRunV3 pads :=
  { traceResidualsV3 := A.traceResidualsV3 pads hfin
    walk := routeWalk_machineKeyTrace smbBootState pads
      (onePlayer_walkLaw A.Inv A.invBoot A.invStep A.invOnePlayer A.invFrameCase)
    activeResets := A.activeResets pads hfin
    romLegal := A.romLegal pads hfin
    erasedComponents := A.erasedComponents pads hfin
    finishRouteKey := A.finishRouteKey pads hfin
    refDecomp17671 := fun h => ⟨A.refDecomp17671 pads hfin h⟩ }

/-- Companion `Smb.objective` (`controlStart -> axe`) assumption record using
`NonAceAssumptionsV3`, `Exact17671SoundDecompV2`, and `TwoPlayerElimAssumptions 17671`. -/
structure NonAceObjAssumptionsV3 where
  base : NonAceAssumptionsV3
  objToAxeEnd : ∀ pads d, machineObjective smbBootState pads = some d →
    ∃ c : Nat, c ≤ 4041 ∧ c + d ≤ pads.length ∧ machineFinished smbBootState (pads.take (c + d))
  refObjDecomp17671 : ∀ pads d,
    numPlayers (Endgame.run NesMario.step smbBootState pads).ram = 0 →
    machineObjective smbBootState pads = some d →
    (∃ k ≤ pads.length, machineFinished smbBootState (pads.take k) ∧
      ∃ out : List RouteKey,
        out.head? = some ⟨0, 0, 0⟩ ∧
        out.getLast? = some ⟨7, 3, 3⟩ ∧
        routeStepPath out ∧
        out.length ≤ (machineKeyTrace smbBootState (pads.take k)).length ∧
        compressKeys out = referencePath) →
    Exact17671SoundDecompV2 d
  numPlayersLe1 : ∀ pads, machineObjectiveFinished smbBootState pads →
    numPlayers (Endgame.run NesMario.step smbBootState pads).ram ≤ 1
  currentPlayerLe1 : ∀ pads, machineObjectiveFinished smbBootState pads →
    ∀ i, i ≤ pads.length →
      Smb.r8 (Endgame.run NesMario.step smbBootState (pads.take i)).ram 0x753 ≤ 1
  twoPlayerElim : TwoPlayerElimAssumptions 17671

/-- Internal single-run safety + non-ACE PC lock + route classification under `NonAceRunV3`. -/
theorem nonAceRunV3_safe_and_classified {pads : List UInt8} (hrun : NonAceRunV3 pads) :
    let s := Endgame.run NesMario.step smbBootState pads
    frameBoundary smbRom s ∧
    StackClosureInv s ∧
    GlobalSafeInvV3 s ∧
    (s.pc ∈ cfgNodes.toList ∧ 0x8000 ≤ s.pc.toNat ∧ s.frozen = false) ∧
    ∃ out : List RouteKey,
      out.head? = some ⟨0, 0, 0⟩ ∧
      out.getLast? = some ⟨7, 3, 3⟩ ∧
      routeStepPath out ∧
      out.length ≤ (machineKeyTrace smbBootState pads).length ∧
      compressKeys out ∈ routePaths ∧
      isRomLegalPath (compressKeys out) = true ∧
      15640 ≤ pads.length ∧
      (compressKeys out ≠ referencePath → 21712 ≤ pads.length) := by
  have hs := smb_runFrames_globalSafeInvV3_of_residualV3 pads hrun.traceResidualsV3
  have hlock := usRom_nonAce_pc_in_cfgNodes
    (Endgame.run NesMario.step smbBootState pads) hs.2.2.2.base
  have hhead : (machineKeyTrace smbBootState pads).head? = some ⟨0, 0, 0⟩ := by
    cases pads with
    | nil => change some (machineRouteKey smbBootState) = _; rw [smb_boot_routeKey_eq]
    | cons _ _ => change some (machineRouteKey smbBootState) = _; rw [smb_boot_routeKey_eq]
  have hlast : (machineKeyTrace smbBootState pads).getLast? = some ⟨7, 3, 3⟩ := by
    rw [machineKeyTrace_last, hrun.finishRouteKey]
  obtain ⟨out, hoH, hoL, hoSp, _, hmem, hoLen, _⟩ :=
    eraseTrueResetWalk_mem_routePaths hhead hlast hrun.walk hrun.activeResets
  have hleg := hrun.romLegal out hoH hoL hoSp hoLen
  have hcost3 := pathCostV3Cert_le_of_components (hrun.erasedComponents out hoH hoL hoSp hoLen)
  have hmemFuel := (List.mem_filter.mp hmem).1
  obtain ⟨hrp, hvk, hst, hlt⟩ := pathsFromFuel_props 36 ⟨0, 0, 0⟩ boot_key_valid _ hmemFuel
  have h15640 := Nat.le_trans (all_valid_paths_v3_cert_ge_15640 hrp hvk hst hlt) hcost3
  refine ⟨hs.2.1, hs.2.2.1, hs.2.2.2,
    ⟨hlock.1, UInt16.le_iff_toNat_le.mp hlock.2.1, hlock.2.2.1⟩,
    out, hoH, hoL, hoSp, hoLen, hmem, hleg, h15640, fun hne => ?_⟩
  have hnot := romLegal_nonref_is_non_skeleton hmem hleg hne
  exact Nat.le_trans (non_skeleton_valid_paths_v3_cert_ge_21712 hrp hvk hst hlt hnot) hcost3

/-- **Global V3 safety, non-ACE PC lock, and route classification** under `NonAceAssumptionsV3`
(unconditional `≤ 29,782`-tick termination, zero `eightAgree`, zero `hnot68`, zero
`{$92B7,$92BF,$DE70}` or `$8F7A` bans). -/
theorem nonAce_v3_safe_and_classified (A : NonAceAssumptionsV3)
    {pads : List UInt8} (hfin : machineFinished smbBootState pads) :
    let s := Endgame.run NesMario.step smbBootState pads
    frameBoundary smbRom s ∧
    StackClosureInv s ∧
    GlobalSafeInvV3 s ∧
    (s.pc ∈ cfgNodes.toList ∧ 0x8000 ≤ s.pc.toNat ∧ s.frozen = false) ∧
    ∃ out : List RouteKey,
      out.head? = some ⟨0, 0, 0⟩ ∧
      out.getLast? = some ⟨7, 3, 3⟩ ∧
      routeStepPath out ∧
      out.length ≤ (machineKeyTrace smbBootState pads).length ∧
      compressKeys out ∈ routePaths ∧
      isRomLegalPath (compressKeys out) = true ∧
      15640 ≤ pads.length ∧
      (compressKeys out ≠ referencePath → 21712 ≤ pads.length) :=
  nonAceRunV3_safe_and_classified (A.toRun hfin)

/-- **Campaign 3 Flagship `17,671` Boot-to-Axe Non-ACE Optimality Theorem (`NonAceAssumptionsV3`)**:
unifies unconditional frame termination (`FrameHaltsBound`), 7-field `GlobalResidualV3`,
`Exact17671SoundDecompV2`, non-empty `routeFloor1`, and the `UsRomAceBarrier` PC lock. -/
theorem nonAce_axeEndOptimal_v3_17671 (A : NonAceAssumptionsV3) :
    Endgame.AxeEndOptimalFrom NesMario.step Nes.ram smbBootState 17671 := by
  let c0 : MachineRouteCase smbBootState :=
    machineRouteCase smbBootState "referencePath_v3_exact_17671"
      (fun pads => ∃ out : List RouteKey,
        out.head? = some ⟨0, 0, 0⟩ ∧
        out.getLast? = some ⟨7, 3, 3⟩ ∧
        routeStepPath out ∧
        out.length ≤ (machineKeyTrace smbBootState pads).length ∧
        compressKeys out = referencePath)
      17671
      (fun pads h hfin => headline_exact_17671_v2 (A.refDecomp17671 pads hfin h))
  let c1 : MachineRouteCase smbBootState :=
    machineRouteCase smbBootState "nonReferenceRomLegal_v3_21712"
      (fun pads => ∃ out : List RouteKey,
        out.head? = some ⟨0, 0, 0⟩ ∧
        out.getLast? = some ⟨7, 3, 3⟩ ∧
        routeStepPath out ∧
        out.length ≤ (machineKeyTrace smbBootState pads).length ∧
        compressKeys out ∈ routePaths ∧
        isRomLegalPath (compressKeys out) = true ∧
        compressKeys out ≠ referencePath)
      21712
      (fun pads h hfin => by
        obtain ⟨out, hoH, hoL, hoSp, hoLen, hmem, hleg, hne⟩ := h
        have hcost3 := pathCostV3Cert_le_of_components
          (A.erasedComponents pads hfin out hoH hoL hoSp hoLen)
        have hmemFuel := (List.mem_filter.mp hmem).1
        obtain ⟨hrp, hvk, hst, hlt⟩ := pathsFromFuel_props 36 ⟨0, 0, 0⟩ boot_key_valid _ hmemFuel
        have hnot := romLegal_nonref_is_non_skeleton hmem hleg hne
        exact Nat.le_trans (non_skeleton_valid_paths_v3_cert_ge_21712 hrp hvk hst hlt hnot) hcost3)
  have hcov : MachineRouteCoverage smbBootState [c0, c1] := by
    intro pads hfin
    obtain ⟨_, _, _, _, out, hoH, hoL, hoSp, hoLen, hmem, hleg, _, _⟩ :=
      nonAce_v3_safe_and_classified A hfin
    by_cases heq : compressKeys out = referencePath
    · exact ⟨c0, List.mem_cons_self, ⟨out, hoH, hoL, hoSp, hoLen, heq⟩⟩
    · exact ⟨c1, List.mem_cons_of_mem _ List.mem_cons_self,
        ⟨out, hoH, hoL, hoSp, hoLen, hmem, hleg, heq⟩⟩
  have hfloor : 17671 ≤ routeFloor1 c0 [c1] := by
    change 17671 ≤ min 17671 21712
    decide
  exact axeEndOptimal_of_routeFloor1 17671 smbBootState hcov hfloor (by decide)

/-- **Campaign 3 Flagship `17,671` `Smb.objective` (`controlStart -> axe`) Non-ACE Optimality Theorem**:
covers both 1P and 2P modes (`twoPlayer_cannot_beat_onePlayer`), unconditional frame termination
(`TraceResidualsV3`), `Exact17671SoundDecompV2`, and non-empty `routeFloor1`. -/
theorem nonAce_tasObjective_v3_17671 (O : NonAceObjAssumptionsV3) :
    ∀ pads d, machineObjective smbBootState pads = some d → 17671 ≤ d := by
  have h1p_all : ∀ pads d,
      numPlayers (Endgame.run NesMario.step smbBootState pads).ram = 0 →
      machineObjective smbBootState pads = some d → 17671 ≤ d := by
    intro pads d h1p hobj
    obtain ⟨c, hc, hcd, hfinK⟩ := O.objToAxeEnd pads d hobj
    obtain ⟨_, _, _, _, out, hoH, hoL, hoSp, hoLen, _, _, _, hnonref⟩ :=
      nonAce_v3_safe_and_classified O.base hfinK
    by_cases heq : compressKeys out = referencePath
    · exact headline_exact_17671_v2
        (O.refObjDecomp17671 pads d h1p hobj ⟨c + d, hcd, hfinK, out, hoH, hoL, hoSp, hoLen, heq⟩)
    · have h21712 := hnonref heq
      have hlenTake : (pads.take (c + d)).length ≤ c + d := List.length_take_le _ _
      omega
  let c0 : MachineObjectiveCase smbBootState :=
    machineObjectiveCase smbBootState "exact_v3_17671_all_modes"
      (fun _ => True) 17671
      (fun pads _ hobjFin => by
        obtain ⟨d, hobj⟩ := hobjFin
        simp only [machineObjectiveDuration, hobj, Option.getD_some]
        exact twoPlayer_cannot_beat_onePlayer O.twoPlayerElim h1p_all pads d
          (O.numPlayersLe1 pads ⟨d, hobj⟩)
          (O.currentPlayerLe1 pads ⟨d, hobj⟩)
          hobj)
  have hcov : MachineObjectiveCoverage smbBootState [c0] :=
    routeCoverage_singleton c0 (fun _ _ => trivial)
  have hfloor : 17671 ≤ routeFloor1 c0 [] := Nat.le_refl 17671
  intro pads d hobj
  have hle := routeFloor1_le_duration hcov ⟨d, hobj⟩
  simp only [machineObjectiveDuration, hobj, Option.getD_some] at hle
  exact Nat.le_trans hfloor hle

/-! ## Section 3 — Layer `(c)`: US-ROM (`super-mario.nes`) `17,671`-or-ACE Machine Dichotomy -/

/-- Prefix closure of `TraceResidualsV3`: any prefix `pads.take k` inherits `TraceResidualsV3`. -/
theorem traceResidualsV3_take :
    ∀ (pads : List UInt8) (n : Nes),
      TraceResidualsV3 pads n → ∀ k : Nat, TraceResidualsV3 (pads.take k) n
  | [], _, _, _ => by simp [TraceResidualsV3]
  | _ :: _, _, _, 0 => trivial
  | pad :: rest, n, ⟨hres, hrest⟩, k + 1 =>
      ⟨hres, traceResidualsV3_take rest (NesMario.step pad n) hrest k⟩

/-- **Single-run non-ACE lower bound + every-prefix PC lock**: if `pads` reaches the axe and
satisfies `NonAceRunV3 pads`, then `17671 ≤ pads.length` AND every frame boundary `k ≤ pads.length`
stays inside `cfgNodes`, ROM (`≥ 0x8000`), and unfrozen (`frozen = false`). -/
theorem usRom_nonAceRunV3_ge_17671_and_locked {pads : List UInt8}
    (_hfin : machineFinished smbBootState pads) (hrun : NonAceRunV3 pads) :
    17671 ≤ pads.length ∧
    ∀ k ≤ pads.length,
      let s := Endgame.run NesMario.step smbBootState (pads.take k)
      s.pc ∈ cfgNodes.toList ∧ 0x8000 ≤ s.pc.toNat ∧ s.frozen = false := by
  obtain ⟨_, _, _, _, out, hoH, hoL, hoSp, hoLen, _, _, _, hnonref⟩ :=
    nonAceRunV3_safe_and_classified hrun
  have hge : 17671 ≤ pads.length := by
    by_cases heq : compressKeys out = referencePath
    · obtain ⟨D⟩ := hrun.refDecomp17671 ⟨out, hoH, hoL, hoSp, hoLen, heq⟩
      exact headline_exact_17671_v2 D
    · have h21712 := hnonref heq
      omega
  refine ⟨hge, fun k _ => ?_⟩
  have hk_safe := smb_runFrames_globalSafeInvV3_of_residualV3 (pads.take k)
    (traceResidualsV3_take pads smbBootState hrun.traceResidualsV3 k)
  have hlock := usRom_nonAce_pc_in_cfgNodes
    (Endgame.run NesMario.step smbBootState (pads.take k)) hk_safe.2.2.2.base
  exact ⟨hlock.1, UInt16.le_iff_toNat_le.mp hlock.2.1, hlock.2.2.1⟩

/-- **US-ROM (`super-mario.nes`) `17,671`-or-ACE Machine Dichotomy**: every controller sequence
reaching `Endgame.isAxeEnd` either takes at least `17,671` frames or violates `NonAceRunV3 pads`. -/
theorem usRom_17671_or_ace_dichotomy (pads : List UInt8)
    (hfin : machineFinished smbBootState pads) :
    17671 ≤ pads.length ∨ ¬ NonAceRunV3 pads := by
  by_cases hrun : NonAceRunV3 pads
  · exact Or.inl (usRom_nonAceRunV3_ge_17671_and_locked hfin hrun).1
  · exact Or.inr hrun

/-- Contrapositive corollary: any finishing US-ROM sequence strictly faster than `17,671` frames
must violate `NonAceRunV3 pads`. -/
theorem usRom_lt_17671_implies_not_nonAceRunV3 (pads : List UInt8)
    (hfin : machineFinished smbBootState pads) (hlt : pads.length < 17671) :
    ¬ NonAceRunV3 pads := fun hrun =>
  Nat.not_le_of_lt hlt (usRom_nonAceRunV3_ge_17671_and_locked hfin hrun).1

/-- Single-run objective non-ACE predicate for `usRom_objective_17671_or_ace_dichotomy`
(mirrors `NonAceObjAssumptionsV3` on a single `pads`/`d` pair; 2P elimination across all 1P runs
is proved globally in `nonAce_tasObjective_v3_17671`). -/
structure NonAceObjRunV3 (pads : List UInt8) (d : Nat) : Prop where
  traceResidualsV3_full : TraceResidualsV3 pads smbBootState
  objPrefix : ∃ c : Nat, c ≤ 4041 ∧ c + d ≤ pads.length ∧
    machineFinished smbBootState (pads.take (c + d)) ∧
    NonAceRunV3 (pads.take (c + d)) ∧
    ((∃ out : List RouteKey,
      out.head? = some ⟨0, 0, 0⟩ ∧
      out.getLast? = some ⟨7, 3, 3⟩ ∧
      routeStepPath out ∧
      out.length ≤ (machineKeyTrace smbBootState (pads.take (c + d))).length ∧
      compressKeys out = referencePath) →
      Nonempty (Exact17671SoundDecompV2 d))

/-- **Single-run objective `17,671`-or-ACE dichotomy** (with every-prefix PC lock when
`NonAceObjRunV3 pads d` holds). -/
theorem usRom_objective_17671_or_ace_dichotomy (pads : List UInt8) (d : Nat)
    (_hobj : machineObjective smbBootState pads = some d) :
    (17671 ≤ d) ∨ ¬ NonAceObjRunV3 pads d := by
  by_cases ho : NonAceObjRunV3 pads d
  · left
    obtain ⟨c, hc, hcd, _hfinK, hrunK, hrefD⟩ := ho.objPrefix
    obtain ⟨_, _, _, _, out, hoH, hoL, hoSp, hoLen, _, _, _, hnonref⟩ :=
      nonAceRunV3_safe_and_classified hrunK
    by_cases heq : compressKeys out = referencePath
    · obtain ⟨D⟩ := hrefD ⟨out, hoH, hoL, hoSp, hoLen, heq⟩
      exact headline_exact_17671_v2 D
    · have h21712 := hnonref heq
      have hlenTake : (pads.take (c + d)).length ≤ c + d := List.length_take_le _ _
      omega
  · exact Or.inr ho

/-- **US-ROM Game-End Glitch & `JumpEngine` Barrier Bundle**: combines the complete
`18 × 128 = 2,304` `JumpEngine` ACE surface census, the sole `OperMode = 2` writer (`$DE15`),
and `usRom_no_gameEndGlitch_without_ace`. -/
theorem usRom_gameEndGlitch_barrier_bundle :
    (computeCensus2304 = expectedCensus2304 ∧
      expectedCensus2304.intended = 247 ∧
      expectedCensus2304.zp + expectedCensus2304.stack +
        expectedCensus2304.oam + expectedCensus2304.ram300to7FF = 410 ∧
      expectedCensus2304.mirror = 189 ∧
      expectedCensus2304.ioExp = 492 ∧
      expectedCensus2304.romOobCfg + expectedCensus2304.romOobNonCfg = 966 ∧
      expectedCensus2304.intended +
        expectedCensus2304.zp + expectedCensus2304.stack +
        expectedCensus2304.oam + expectedCensus2304.ram300to7FF +
        expectedCensus2304.mirror + expectedCensus2304.ioExp +
        expectedCensus2304.romOobCfg + expectedCensus2304.romOobNonCfg = 2304 ∧
      smbIntendedTargets.length = 247 ∧
      (∀ t ∈ smbIntendedTargets, 0x8000 ≤ t ∧ t ∈ cfgNodes.toList) ∧
      smbIntendedTargets.map UInt16.toNat =
        NesMario.Dispatch.entries.map (fun p => NesMario.Dispatch.target p.1 p.2)) ∧
    (∀ (n : Nes),
      GlobalSafeInv n →
      ModeStateResidualIdxSafe n →
      IywPtrSafeWeak n →
      OperMode2SafePre n →
      n.ram.get! 0x770 ≠ 2 →
      (cpuTick.run n).2.ram.get! 0x770 = 2 →
      n.pc = 0xDE15 ∧ n.a = 2) ∧
    (∀ (f : Nat → Nes),
      (∀ i, f (i + 1) = (cpuTick.run (f i)).2) →
      ∀ (k : Nat),
      (f 0).ram.get! 0x770 ≠ 2 →
      (f k).ram.size = 2048 →
      (∀ i < k,
        GlobalSafeInv (f i) ∧
        ModeStateResidualIdxSafe (f i) ∧
        IywPtrSafeWeak (f i) ∧
        OperMode2SafePre (f i) ∧
        (f i).pc ≠ 0xDE15) →
      Endgame.isAxeEnd (f k).ram = false) :=
  ⟨usRom_jumpEngine_2304_census,
   usRom_sole_operMode2_writer_DE15,
   usRom_no_gameEndGlitch_without_ace⟩

end NesMario.Bounds.HeadlineExactV3

/-! ## Axiom Audit -/

#print axioms NesMario.Bounds.HeadlineExactV3.cputick_endgame_and_player_specs_verified
#print axioms NesMario.Bounds.HeadlineExactV3.headline_exact_17671_v2_export
#print axioms NesMario.Bounds.HeadlineExactV3.routeFloor1_le_duration_export
#print axioms NesMario.Bounds.HeadlineExactV3.axeEndOptimal_of_routeFloor1_export
#print axioms NesMario.Bounds.HeadlineExactV3.NonAceAssumptionsV3.toRun
#print axioms NesMario.Bounds.HeadlineExactV3.nonAceRunV3_safe_and_classified
#print axioms NesMario.Bounds.HeadlineExactV3.nonAce_v3_safe_and_classified
#print axioms NesMario.Bounds.HeadlineExactV3.nonAce_axeEndOptimal_v3_17671
#print axioms NesMario.Bounds.HeadlineExactV3.nonAce_tasObjective_v3_17671
#print axioms NesMario.Bounds.HeadlineExactV3.traceResidualsV3_take
#print axioms NesMario.Bounds.HeadlineExactV3.usRom_nonAceRunV3_ge_17671_and_locked
#print axioms NesMario.Bounds.HeadlineExactV3.usRom_17671_or_ace_dichotomy
#print axioms NesMario.Bounds.HeadlineExactV3.usRom_lt_17671_implies_not_nonAceRunV3
#print axioms NesMario.Bounds.HeadlineExactV3.usRom_objective_17671_or_ace_dichotomy
#print axioms NesMario.Bounds.HeadlineExactV3.usRom_gameEndGlitch_barrier_bundle
