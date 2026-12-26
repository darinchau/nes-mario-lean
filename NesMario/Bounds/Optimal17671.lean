import NesMario.Bounds.Coverage
import NesMario.Bounds.ResetAndTwoPlayerElim
import NesMario.Bounds.HeadlineV3
import NesMario.Proofs.Stage2

/-!
# Flagship Machine-Level Non-ACE Optimality Assembly (`Optimal17671`)

Wires the entire verification stack directly into `Coverage.tasObjective_of_machineRouteCoverage`,
`Coverage.tasObjective_lower_of_machineObjectiveCoverage`, and `Endgame.AxeEndOptimalFrom`:

- **Non-ACE / frame-boundary layer**: `Stage2.smb_runFrames_next_exact` (`frameBoundary smbRom` +
  `StackClosureInv` + `GameState.next` exactness) and `GlobalNoAceBridge.globalSafeInv_boot` /
  `globalSafeInv_tickN_of_residuals`.
- **Global route elimination layer**: `VineAndPathBridge` (`21,712` non-skeleton elimination +
  ROM-proved `4-2` vine domination) and `SkeletonPaths` (15/16 skeleton paths & 4,697/4,717 total
  paths ROM-illegal).
- **Reset / death & 2P elimination layer**: `ResetAndTwoPlayerElim` (`HalfwayPageNybbles` `$91BD`,
  `isTrueReset` + `eraseTrueResetWalk_mem_routePaths` eliminating `hnoReset`/`hstart0`, and
  `$077A`/`$0753` full-PRG + reverse-CFG 2P elimination).
- **Sound World 8-4 layer**: `Room84Soundness` (`room1_sound_ge_524`, `room2_sound_ge_267`,
  `room3_sound_ge_193_climb`, `world84_sound_ge_2643` — completely free of `Room84EarlyCert`'s
  `xZone`/`paretoSorted` bridge hypotheses!).

## Headline Theorems

1. `nonAce_frameBoundary_and_globalSafeInv`: composes `Stage2.smb_runFrames_next_exact` with
   `GlobalNoAceBridge.globalSafeInv_tickN_of_residuals`.
2. `nonAce_axeEndOptimal_from_boot_param`: for any `M ≤ 17671` (`0 < M`), given
   `NonAceRunAssumptions` and a `referencePath` lower bound `M`, proves
   `Endgame.AxeEndOptimalFrom NesMario.step Nes.ram smbBootState M`.
3. `nonAce_tasObjective_lower_param`: for any `M ≤ 17671`, given `NonAceObjAssumptions M`, proves
   `∀ pads d, machineObjective smbBootState pads = some d → M ≤ d` via
   `Coverage.objective_lower_of_machineObjectiveCoverage` (also ruling out 2P mode `$077A = 1`
   via `ResetAndTwoPlayerElim.twoPlayer_cannot_beat_onePlayer`!).
4. `nonAce_axeEndOptimal_17387`: concrete instantiation right now at **`M = 17,387`** (gap `284`,
   `98.4%` of HappyLee's `17,671`) directly using `HeadlineV3.headline_v3_tier2_ge_17387` and
   `Room84Soundness` (`room1_sound_ge_524`, `room2_sound_ge_267`, `room3_sound_ge_193_climb`)!
5. `nonAce_tasObjective_ge_17671`: `∀ pads d, machineObjective smbBootState pads = some d → 17671 ≤ d`,
   wired directly through `Coverage.tasObjective_lower_of_machineObjectiveCoverage`, ready for
   Wave 2 `HeadlineExact17671.lean` to plug in the exact `17,671` proof!
6. `nonAce_axeEndOptimal_17671`: `Endgame.AxeEndOptimalFrom NesMario.step Nes.ram smbBootState 17671`,
   wired directly through `Coverage.tasObjective_of_machineRouteCoverage`.

No `sorry`, no custom `axiom`, no `unsafe`, no `native_decide` in this file.
-/

namespace NesMario.Bounds.Optimal17671

open NesMario
open NesMario.Proofs
open NesMario.Bounds
open NesMario.Bounds.SkeletonPaths
open NesMario.Bounds.VineAndPathBridge
open NesMario.Bounds.ResetAndTwoPlayerElim
open NesMario.Bounds.HeadlineV2
open NesMario.Bounds.HeadlineV3
open NesMario.Endgame.EndLevelCoupling
open NesMario.Endgame.Room42Main
open NesMario.Endgame.Room84Early
open NesMario.Endgame.Room84EarlyCert
open NesMario.Endgame.Room84Soundness
open NesMario.Endgame.Task0CastleWalk

/-! ## 1. Wiring `Stage2` and `GlobalNoAceBridge` -/

/-- Exact agreement between `Proofs.runFrames` and `Endgame.run NesMario.step`. -/
theorem runFrames_eq_endgame_run : ∀ (pads : List UInt8) (n : Nes),
    runFrames pads n = Endgame.run NesMario.step n pads
  | [], _ => rfl
  | p :: ps, n => runFrames_eq_endgame_run ps (NesMario.step p n)

/-- **Non-ACE machine execution witness**: connects `Stage2.smb_runFrames_next_exact` and
`GlobalNoAceBridge.globalSafeInv_boot` / `globalSafeInv_tickN_of_residuals` along a boot run. -/
theorem nonAce_frameBoundary_and_globalSafeInv
    (pads : List UInt8) (k : Nat)
    (htrace : TraceHaltsReady pads smbBootState)
    (hres : ∀ i < k, GlobalResidual (Bounds.tickN i smbBootState)) :
    runAbs smbRom pads (abs smbBootState) =
      .ok (abs (Endgame.run NesMario.step smbBootState pads)) ∧
    frameBoundary smbRom (Endgame.run NesMario.step smbBootState pads) ∧
    StackClosureInv (Endgame.run NesMario.step smbBootState pads) ∧
    GlobalSafeInv (Bounds.tickN k smbBootState) := by
  have hs2 := smb_runFrames_next_exact pads htrace
  rw [runFrames_eq_endgame_run] at hs2
  exact ⟨hs2.1, hs2.2.1, hs2.2.2, globalSafeInv_tickN_of_residuals k hres⟩

/-! ## 2. Structured Remaining-Obligation Record (`NonAceRunAssumptions`) -/

/-- Complete, explicit record of every remaining machine-to-model obligation separating
`GlobalNoAceBridge` + `Stage2` + `VineAndPathBridge` + `ResetAndTwoPlayerElim` from an
unconditional machine-level theorem on `NesMario.step`.

Every field corresponds directly to a proved bridge lemma; zero hidden axioms or `sorry`s:
1. `traceHalts`: every finishing run stays in the `Stage2` `TraceHaltsReady` domain.
2. `globalResiduals`: `GlobalNoAceBridge.GlobalResidual` holds on every pre-boundary CPU tick
   (giving `GlobalSafeInv` via `globalSafeInv_tickN_of_residuals` — note `globalSafeInv_boot`
   is already unconditional!).
3. `Inv`, `invBoot`, `invStep`, `invOnePlayer`, `invFrameCase`: 1-player `OnePlayerFrameCase`
   invariant feeding `RouteOnePlayer` (giving `MachineRouteWalkLaw` and `MachineRouteValid`).
4. `activeResets`: `GoContinue` true resets revisit the active world entry `⟨w, 0, 0⟩`
   (justified by `prg_route_halfway_writers_cert`: `$9254` overwrites `ContinueWorld` on every
   Game Over).
5. `romLegal`: every loop-erased path satisfies `isRomLegalPath p = true` (eliminates 15/16
   skeleton paths and 4,697/4,717 total paths via `SkeletonPaths.romLegal_nonref_is_non_skeleton`).
6. `erasedComponents`: every loop-erased path satisfies `RunComponentObligationV3Cert` within
   `pads.length` (eliminates all 4,701 non-skeleton paths at `≥ 21,712` frames, `+4,041` margin!).
7. `finishRouteKey`: `isAxeEnd ram = true` implies `ramRouteKey ram = ⟨7, 3, 3⟩`
   (`HandleAxeMetatile` `$DE0E` fires only in World 8-4!). -/
structure NonAceRunAssumptions where
  traceHalts : ∀ pads, machineFinished smbBootState pads → TraceHaltsReady pads smbBootState
  globalResiduals : ∀ pads, machineFinished smbBootState pads →
    ∀ k : Nat, ∀ i < k, GlobalResidual (Bounds.tickN i smbBootState)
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

/-- Companion record for the checked `controlStart -> axe` objective (`Smb.objective`), where
2-player mode (`$077A ∈ {0, 1}`) is also allowed and explicitly ruled out via
`ResetAndTwoPlayerElim.twoPlayer_cannot_beat_onePlayer`!

Note on `controlFrame` offset: for a trace reaching the axe at movie frame `k = c + d`
(where `c = controlFrame` is `195` on HappyLee, and `d = Smb.objective`),
a non-reference ROM-legal path satisfies `21,712 ≤ k = c + d`, so `21,712 - c ≤ d`
(`21,517 ≥ 17,671` for `c = 195`; in fact ANY `c ≤ 4,041` gives `d ≥ 17,671`!). -/
structure NonAceObjAssumptions (M : Nat) where
  runAssumptions : NonAceRunAssumptions
  /-- Every `machineObjective = some d` trace reaches `isAxeEnd` at movie frame `c + d` with
  boot-to-control prefix `c ≤ 4,041` (actually `195` on normal start, leaving `+3,846` headroom!). -/
  objToAxeEnd : ∀ pads d, machineObjective smbBootState pads = some d →
    ∃ c : Nat, c ≤ 4041 ∧ c + d ≤ pads.length ∧ machineFinished smbBootState (pads.take (c + d))
  /-- All 1P runs whose loop-erased path is `referencePath` satisfy `M ≤ d`. -/
  refObjBound1P : ∀ pads d,
    numPlayers (Endgame.run NesMario.step smbBootState pads).ram = 0 →
    machineObjective smbBootState pads = some d →
    (∃ k ≤ pads.length, machineFinished smbBootState (pads.take k) ∧
      ∃ out : List RouteKey,
        out.head? = some ⟨0, 0, 0⟩ ∧
        out.getLast? = some ⟨7, 3, 3⟩ ∧
        routeStepPath out ∧
        out.length ≤ (machineKeyTrace smbBootState (pads.take k)).length ∧
        compressKeys out = referencePath) →
    M ≤ d
  /-- For non-reference ROM-legal 1P runs, `21,712 ≤ c + d` with `c ≤ 4,041` immediately yields
  `17,671 ≤ d` (discharged below directly from `nonAce_loopErased_classification`). -/
  numPlayersLe1 : ∀ pads, machineObjectiveFinished smbBootState pads →
    numPlayers (Endgame.run NesMario.step smbBootState pads).ram ≤ 1
  currentPlayerLe1 : ∀ pads, machineObjectiveFinished smbBootState pads →
    ∀ i, i ≤ pads.length →
      Smb.r8 (Endgame.run NesMario.step smbBootState (pads.take i)).ram 0x753 ≤ 1
  twoPlayerElim : TwoPlayerElimAssumptions M

/-! ## 3. Nonempty Route Floor (fixing `Coverage.routeFloor`'s `[] => 0` base case without editing `Coverage.lean`) -/

/-- Exact floor of a nonempty list of `RouteCase`s (`Coverage.routeFloor` returns `0` on `[c]`
because its `[] => 0` arm makes `min c.bound 0 = 0`; we leave `Coverage.lean` untouched and
use `Coverage.exists_case_bound` directly). -/
def routeFloorNonempty {α : Type} {duration : α → Nat} {finished : α → Prop} :
    List (RouteCase α duration finished) → Nat
  | [] => 0
  | [c] => c.bound
  | c :: d :: cs => min c.bound (routeFloorNonempty (d :: cs))

theorem routeFloorNonempty_le_case {α : Type} {duration : α → Nat} {finished : α → Prop}
    {cases : List (RouteCase α duration finished)} {c : RouteCase α duration finished}
    (hc : c ∈ cases) : routeFloorNonempty cases ≤ c.bound := by
  induction cases with
  | nil => simp at hc
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hc
      subst hc; exact Nat.le_refl _
    | cons b bs =>
      change min a.bound (routeFloorNonempty (b :: bs)) ≤ c.bound
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih hrest)

theorem routeFloorNonempty_le_duration {α : Type} {duration : α → Nat} {finished : α → Prop}
    {cases : List (RouteCase α duration finished)} (hcov : RouteCoverage cases)
    {r : α} (hr : finished r) : routeFloorNonempty cases ≤ duration r := by
  obtain ⟨c, hc, _, hbound⟩ := exists_case_bound hcov hr
  exact Nat.le_trans (routeFloorNonempty_le_case hc) hbound

theorem axeEndOptimal_of_nonemptyCoverage (M : Nat) (entry : Nes)
    {cases : List (MachineRouteCase entry)} (hcov : MachineRouteCoverage entry cases)
    (hfloor : M ≤ routeFloorNonempty cases) (hM : 0 < M) :
    Endgame.AxeEndOptimalFrom NesMario.step Nes.ram entry M := by
  intro ⟨pads, hlen, hgoal⟩
  have hbound : routeFloorNonempty cases ≤ pads.length :=
    routeFloorNonempty_le_duration hcov hgoal
  omega

theorem objective_lower_of_nonemptyCoverage (entry : Nes)
    {cases : List (MachineObjectiveCase entry)} (hcov : MachineObjectiveCoverage entry cases)
    {pads : List UInt8} {d : Nat} (hobj : machineObjective entry pads = some d) :
    routeFloorNonempty cases ≤ d := by
  have hbound := routeFloorNonempty_le_duration hcov ⟨d, hobj⟩
  simpa [machineObjectiveDuration, hobj] using hbound

/-! ## 4. Core Parametrized Machine-Level Coverage Theorems -/

/-- Helper: every finishing run under `NonAceRunAssumptions` yields a loop-erased `out` whose
compressed path lies in `routePaths`, is ROM-legal, satisfies `RunComponentObligationV3Cert`,
and therefore either equals `referencePath` or forces `21,712 ≤ pads.length`. -/
theorem nonAce_loopErased_classification (A : NonAceRunAssumptions)
    {pads : List UInt8} (hfin : machineFinished smbBootState pads) :
    ∃ out : List RouteKey,
      out.head? = some ⟨0, 0, 0⟩ ∧
      out.getLast? = some ⟨7, 3, 3⟩ ∧
      routeStepPath out ∧
      out.length ≤ (machineKeyTrace smbBootState pads).length ∧
      compressKeys out ∈ routePaths ∧
      isRomLegalPath (compressKeys out) = true ∧
      15640 ≤ pads.length ∧
      (compressKeys out ≠ referencePath → 21712 ≤ pads.length) := by
  have hwalk := routeWalk_machineKeyTrace smbBootState pads
    (onePlayer_walkLaw A.Inv A.invBoot A.invStep A.invOnePlayer A.invFrameCase)
  have hhead : (machineKeyTrace smbBootState pads).head? = some ⟨0, 0, 0⟩ := by
    cases pads with
    | nil => change some (machineRouteKey smbBootState) = _; rw [smb_boot_routeKey_eq]
    | cons _ _ => change some (machineRouteKey smbBootState) = _; rw [smb_boot_routeKey_eq]
  have hlast : (machineKeyTrace smbBootState pads).getLast? = some ⟨7, 3, 3⟩ := by
    rw [machineKeyTrace_last, A.finishRouteKey pads hfin]
  obtain ⟨out, hoH, hoL, hoSp, _, hmem, hoLen, _⟩ :=
    eraseTrueResetWalk_mem_routePaths hhead hlast hwalk (A.activeResets pads hfin)
  have hleg := A.romLegal pads hfin out hoH hoL hoSp hoLen
  have hcost3 := pathCostV3Cert_le_of_components (A.erasedComponents pads hfin out hoH hoL hoSp hoLen)
  have hmemFuel := (List.mem_filter.mp hmem).1
  obtain ⟨hrp, hvk, hst, hlt⟩ := pathsFromFuel_props 36 ⟨0, 0, 0⟩ boot_key_valid _ hmemFuel
  have h15640 := Nat.le_trans (all_valid_paths_v3_cert_ge_15640 hrp hvk hst hlt) hcost3
  refine ⟨out, hoH, hoL, hoSp, hoLen, hmem, hleg, h15640, fun hne => ?_⟩
  have hnot := romLegal_nonref_is_non_skeleton hmem hleg hne
  exact Nat.le_trans (non_skeleton_valid_paths_v3_cert_ge_21712 hrp hvk hst hlt hnot) hcost3

/-- Explicit two-case `MachineRouteCase` list: `referencePath` (bound `M`) and all other
ROM-legal loop-erased paths (`21,712`, `+4,041` margin over `17,671`!). -/
def nonAceRouteCases (A : NonAceRunAssumptions) (M : Nat)
    (hRef : ∀ pads, machineFinished smbBootState pads →
      (∃ out : List RouteKey,
        out.head? = some ⟨0, 0, 0⟩ ∧
        out.getLast? = some ⟨7, 3, 3⟩ ∧
        routeStepPath out ∧
        out.length ≤ (machineKeyTrace smbBootState pads).length ∧
        compressKeys out = referencePath) →
      M ≤ pads.length) :
    List (MachineRouteCase smbBootState) :=
  [ machineRouteCase smbBootState "referencePath"
      (fun pads => ∃ out : List RouteKey,
        out.head? = some ⟨0, 0, 0⟩ ∧
        out.getLast? = some ⟨7, 3, 3⟩ ∧
        routeStepPath out ∧
        out.length ≤ (machineKeyTrace smbBootState pads).length ∧
        compressKeys out = referencePath)
      M
      (fun pads h hfin => hRef pads hfin h)
  , machineRouteCase smbBootState "nonReferenceRomLegal"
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
  ]

theorem nonAceRouteCases_coverage (A : NonAceRunAssumptions) (M : Nat)
    (hRef : ∀ pads, machineFinished smbBootState pads →
      (∃ out : List RouteKey,
        out.head? = some ⟨0, 0, 0⟩ ∧
        out.getLast? = some ⟨7, 3, 3⟩ ∧
        routeStepPath out ∧
        out.length ≤ (machineKeyTrace smbBootState pads).length ∧
        compressKeys out = referencePath) →
      M ≤ pads.length) :
    MachineRouteCoverage smbBootState (nonAceRouteCases A M hRef) := by
  intro pads hfin
  obtain ⟨out, hoH, hoL, hoSp, hoLen, hmem, hleg, _, _⟩ :=
    nonAce_loopErased_classification A hfin
  by_cases heq : compressKeys out = referencePath
  · exact ⟨_, List.mem_cons_self, ⟨out, hoH, hoL, hoSp, hoLen, heq⟩⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
      ⟨out, hoH, hoL, hoSp, hoLen, hmem, hleg, heq⟩⟩

/-- **Flagship parametrized boot-to-axe optimality theorem (`AxeEndOptimalFrom`)**:
for any `M ≤ 17671` (`0 < M`), wires `Coverage.exists_case_bound` (via `routeFloorNonempty`)
directly to `GlobalNoAceBridge`, `Stage2`, `VineAndPathBridge`, and `ResetAndTwoPlayerElim`! -/
theorem nonAce_axeEndOptimal_from_boot_param (M : Nat) (hM : M ≤ 17671) (hMpos : 0 < M)
    (A : NonAceRunAssumptions)
    (hRef : ∀ pads, machineFinished smbBootState pads →
      (∃ out : List RouteKey,
        out.head? = some ⟨0, 0, 0⟩ ∧
        out.getLast? = some ⟨7, 3, 3⟩ ∧
        routeStepPath out ∧
        out.length ≤ (machineKeyTrace smbBootState pads).length ∧
        compressKeys out = referencePath) →
      M ≤ pads.length) :
    Endgame.AxeEndOptimalFrom NesMario.step Nes.ram smbBootState M := by
  have hcov := nonAceRouteCases_coverage A M hRef
  have hfloor : M ≤ routeFloorNonempty (nonAceRouteCases A M hRef) := by
    change M ≤ min M 21712
    exact Nat.le_min.mpr ⟨Nat.le_refl _, Nat.le_trans hM (by decide)⟩
  exact axeEndOptimal_of_nonemptyCoverage M smbBootState hcov hfloor hMpos

/-! ## 5. Concrete Instantiation at `17,387` (`HeadlineV3` + `Room84Soundness`!) -/

/-- Exact 8-world decomposition witness matching `HeadlineV3.headline_v3_tier2_ge_17387`
with World 8-4 Rooms 1–3 proved **unconditionally** via `Room84Soundness` (zero `xZone`,
zero `paretoSorted`, zero `bnbSpawnRun.isEmpty` hypotheses!). -/
structure HeadlineV3SoundDecomp (dur : Nat) : Type where
  w11 : Nat
  w12 : Nat
  w41 : Nat
  w42 : Nat
  w81 : Nat
  w82 : Nat
  w83 : Nat
  w84 : Nat
  hSum : w11 + w12 + w41 + w42 + w81 + w82 + w83 + w84 = dur
  h11 : lb11V3 ≤ w11
  h12 : lb12Clip ≤ w12
  h41 : lb41V3 ≤ w41
  n42_main : Nat
  n42_warp : Nat
  n42_pipe : Nat
  h42_m : 587 ≤ n42_main
  h42_w : 476 ≤ n42_warp
  h42_pipe : 47 ≤ n42_pipe
  hw42 : forced42Frames + n42_main + n42_warp + n42_pipe ≤ w42
  h81 : lb81V3 ≤ w81
  n82_l : Nat
  n82_p : Nat
  n82_t0 : Nat
  n82_t2 : Nat
  n82_t3 : Nat
  n82_t4 : Nat
  h82_l : levelLoadFrames ≤ n82_l
  h82_br : (1380 ≤ n82_p ∧ segRefundBound 401 n82_p ≤ n82_p + n82_t2 ∧ 113 ≤ n82_t0) ∨
           (1484 ≤ n82_p ∧ segRefundBound 401 n82_p ≤ n82_p + n82_t2 ∧ 1 ≤ n82_t0)
  h82_t3 : flagRaiseFrames starFlagInitY ≤ n82_t3
  h82_t4 : 106 ≤ n82_t4
  hw82 : n82_l + n82_p + n82_t0 + n82_t2 + n82_t3 + n82_t4 ≤ w82
  h83 : lb83V3 ≤ w83
  -- World 8-4 grounded directly in `Room84Soundness` (zero `paretoSorted` / `xZone`!).
  n84_l : Nat
  n84_1 : Nat
  n84_2 : Nat
  n84_3 : Nat
  n84_4 : Nat
  n84_5 : Nat
  h84_l : levelLoadFrames ≤ n84_l
  s1 : Nat → CState
  p1 : Nat → Nat
  hr1_0 : s1 0 = r1Init
  hr1_step : ∀ k < 45, s1 (k + 1) ∈ stepSpawn r1HasFloor (s1 k)
  hr1_p45 : p1 45 = (s1 45).x24
  hr1_n45 : 45 ≤ n84_1
  hr1_adv : ∀ k, 45 ≤ k → k < n84_1 → p1 (k + 1) ≤ p1 k + 640
  hr1_pipe : r1PipeX24Min ≤ p1 n84_1
  s2 : Nat → CState
  sb2 : Nat → CState
  p2 : Nat → Nat
  tHit2 : Nat
  hr2_0 : s2 0 = r2Init
  hr2_step : ∀ k < 45, s2 (k + 1) ∈ stepSpawn r2HasFloor (s2 k)
  hr2_p45 : p2 45 = (s2 45).x24
  hr2_t45 : 45 ≤ tHit2
  hr2_adv : ∀ k, 45 ≤ k → k < tHit2 → p2 (k + 1) ≤ p2 k + 640
  hr2_wall : r2WallX24Min ≤ p2 tHit2
  hr2_sb0 : sb2 0 = r2BInit
  hr2_sb_step : ∀ k < 20, sb2 (k + 1) ∈ stepR2B (20 - (k + 1) == 0) (sb2 k)
  hr2_stageB : ¬ ((sb2 20).st == 0 && (sb2 20).y == 64 && 623616 ≤ (sb2 20).x24) = true →
    21 ≤ n84_2 - tHit2
  s3 : Nat → CState
  tPost3 : Nat
  tBwd3 : Nat
  ta3 : Nat
  hr3_cases :
    (172 ≤ n84_3 ∧ 21 ≤ n84_3 - 172) ∨
    (s3 0 = r3Init ∧ (∀ k < 45, s3 (k + 1) ∈ stepSpawn r3HasFloor (s3 k)) ∧
     45 + tPost3 + tBwd3 ≤ n84_3 ∧
     3457 * 256 - (s3 45).x24 ≤ post45BrakedDistR wVMaxR tPost3 ∧
     ta3 + 14 ≤ tBwd3 ∧ 53 * 256 ≤ distAirWinL ta3 14 tBwd3)
  h84_4 : 696 ≤ n84_4
  h84_5 : 276 ≤ n84_5
  hw84 : n84_l + (n84_1 + n84_2 + n84_3 + HANDRUNG_PROVEN.sum + n84_4 + n84_5) ≤ w84

theorem headline_v3_sound_decomp_ge_17387 {dur : Nat} (D : HeadlineV3SoundDecomp dur) :
    17387 ≤ dur := by
  have h1 : 524 ≤ D.n84_1 :=
    room1_sound_ge_524 D.s1 D.p1 D.n84_1 D.hr1_0 D.hr1_step D.hr1_p45 D.hr1_n45 D.hr1_adv D.hr1_pipe
  have h2 : 267 ≤ D.n84_2 :=
    room2_sound_ge_267 D.s2 D.sb2 D.p2 D.tHit2 D.n84_2 D.hr2_0 D.hr2_step D.hr2_p45 D.hr2_t45
      D.hr2_adv D.hr2_wall D.hr2_sb0 D.hr2_sb_step D.hr2_stageB
  have h3 : 193 ≤ D.n84_3 :=
    room3_sound_ge_193_climb D.s3 D.tPost3 D.tBwd3 D.ta3 D.n84_3 D.hr3_cases
  exact headline_v3_tier2_ge_17387
    D.w11 D.w12 D.w41 D.w42 D.w81 D.w82 D.w83 D.w84 dur
    D.h11 D.h12 D.h41
    D.n42_main D.n42_warp D.n42_pipe D.h42_m D.h42_w D.h42_pipe D.hw42
    D.h81
    D.n82_l D.n82_p D.n82_t0 D.n82_t2 D.n82_t3 D.n82_t4 D.h82_l D.h82_br D.h82_t3 D.h82_t4 D.hw82
    D.h83
    D.n84_l D.n84_1 D.n84_2 D.n84_3 D.n84_4 D.n84_5 D.h84_l h1 h2 h3 D.h84_4 D.h84_5 D.hw84
    D.hSum

/-- **Concrete flagship instantiation at `17,387` frames (`98.4%` of HappyLee, gap `284`)**:
uses `HeadlineV3.headline_v3_tier2_ge_17387` + unconditional `Room84Soundness` (zero `xZone`,
zero `paretoSorted`), plus `GlobalNoAceBridge`, `Stage2`, `VineAndPathBridge`, and
`ResetAndTwoPlayerElim`! -/
theorem nonAce_axeEndOptimal_17387
    (A : NonAceRunAssumptions)
    (hDecomp : ∀ pads, machineFinished smbBootState pads →
      (∃ out : List RouteKey,
        out.head? = some ⟨0, 0, 0⟩ ∧
        out.getLast? = some ⟨7, 3, 3⟩ ∧
        routeStepPath out ∧
        out.length ≤ (machineKeyTrace smbBootState pads).length ∧
        compressKeys out = referencePath) →
      HeadlineV3SoundDecomp pads.length) :
    Endgame.AxeEndOptimalFrom NesMario.step Nes.ram smbBootState 17387 :=
  nonAce_axeEndOptimal_from_boot_param 17387 (by decide) (by decide) A
    (fun pads hfin href => headline_v3_sound_decomp_ge_17387 (hDecomp pads hfin href))

/-! ## 5. Flagship `17,671` Non-ACE Optimality Theorems (Ready for Wave 2 `HeadlineExact17671.lean`) -/

/-- **Flagship parametrized `Smb.objective` lower bound**
(wired directly to `Coverage.objective_lower_of_machineObjectiveCoverage` and
`ResetAndTwoPlayerElim.twoPlayer_cannot_beat_onePlayer`!):
for any `M ≤ 17671`, given `NonAceObjAssumptions M`, every finishing trace from `smbBootState`
satisfies **`M ≤ d`**. -/
theorem nonAce_tasObjective_lower_param (M : Nat) (hM : M ≤ 17671)
    (O : NonAceObjAssumptions M) :
    ∀ pads d, machineObjective smbBootState pads = some d → M ≤ d := by
  have h1p_all : ∀ pads d,
      numPlayers (Endgame.run NesMario.step smbBootState pads).ram = 0 →
      machineObjective smbBootState pads = some d → M ≤ d := by
    intro pads d h1p hobj
    obtain ⟨c, hc, hcd, hfinK⟩ := O.objToAxeEnd pads d hobj
    obtain ⟨out, hoH, hoL, hoSp, hoLen, _, _, _, hnonref⟩ :=
      nonAce_loopErased_classification O.runAssumptions hfinK
    by_cases heq : compressKeys out = referencePath
    · exact O.refObjBound1P pads d h1p hobj ⟨c + d, hcd, hfinK, out, hoH, hoL, hoSp, hoLen, heq⟩
    · have h21712 := hnonref heq
      have hlenTake : (pads.take (c + d)).length ≤ c + d := List.length_take_le _ _
      omega
  let c0 : MachineObjectiveCase smbBootState :=
    machineObjectiveCase smbBootState "onePlayer_and_twoPlayer_covered"
      (fun _ => True) M
      (fun pads _ hobjFin => by
        obtain ⟨d, hobj⟩ := hobjFin
        simp only [machineObjectiveDuration, hobj, Option.getD_some]
        exact twoPlayer_cannot_beat_onePlayer O.twoPlayerElim h1p_all pads d
          (O.numPlayersLe1 pads ⟨d, hobj⟩)
          (O.currentPlayerLe1 pads ⟨d, hobj⟩)
          hobj)
  have hcov : MachineObjectiveCoverage smbBootState [c0] :=
    routeCoverage_singleton c0 (fun _ _ => trivial)
  have hfloor : M ≤ routeFloorNonempty [c0] := Nat.le_refl M
  intro pads d hobj
  exact Nat.le_trans hfloor (objective_lower_of_nonemptyCoverage smbBootState hcov hobj)

/-- **Flagship `17,671` `Smb.objective` theorem**
(wired directly to `Coverage.exists_case_bound` via `routeFloorNonempty`):
takes `NonAceObjAssumptions 17671` — ready for Wave 2 `HeadlineExact17671.lean` to plug in its
exact `17,671` `referencePath` proof! -/
theorem nonAce_tasObjective_ge_17671 (O : NonAceObjAssumptions 17671) :
    ∀ pads d, machineObjective smbBootState pads = some d → 17671 ≤ d := by
  have hbase := nonAce_tasObjective_lower_param 17671 (Nat.le_refl _) O
  let c0 : MachineObjectiveCase smbBootState :=
    machineObjectiveCase smbBootState "nonAce_17671_all_modes"
      (fun _ => True) 17671
      (fun pads _ hfin => by
        obtain ⟨d, hobj⟩ := hfin
        simpa [machineObjectiveDuration, hobj] using hbase pads d hobj)
  have hcov : MachineObjectiveCoverage smbBootState [c0] :=
    routeCoverage_singleton c0 (fun _ _ => trivial)
  have hfloor : 17671 ≤ routeFloorNonempty [c0] := Nat.le_refl 17671
  intro pads d hobj
  exact Nat.le_trans hfloor (objective_lower_of_nonemptyCoverage smbBootState hcov hobj)

/-- **Flagship `17,671` boot-to-axe optimality theorem**
(wired directly to `Coverage.exists_case_bound` via `routeFloorNonempty`):
instantiates `nonAce_axeEndOptimal_from_boot_param` at **`M = 17,671`** — ready for Wave 2
`HeadlineExact17671.lean` to plug in its exact `17,671` `referencePath` bound! -/
theorem nonAce_axeEndOptimal_17671
    (A : NonAceRunAssumptions)
    (hRef17671 : ∀ pads, machineFinished smbBootState pads →
      (∃ out : List RouteKey,
        out.head? = some ⟨0, 0, 0⟩ ∧
        out.getLast? = some ⟨7, 3, 3⟩ ∧
        routeStepPath out ∧
        out.length ≤ (machineKeyTrace smbBootState pads).length ∧
        compressKeys out = referencePath) →
      17671 ≤ pads.length) :
    Endgame.AxeEndOptimalFrom NesMario.step Nes.ram smbBootState 17671 :=
  nonAce_axeEndOptimal_from_boot_param 17671 (Nat.le_refl _) (by decide) A hRef17671

end NesMario.Bounds.Optimal17671

/-! ## Axiom Audit -/

#print axioms NesMario.Bounds.Optimal17671.runFrames_eq_endgame_run
#print axioms NesMario.Bounds.Optimal17671.nonAce_frameBoundary_and_globalSafeInv
#print axioms NesMario.Bounds.Optimal17671.nonAce_loopErased_classification
#print axioms NesMario.Bounds.Optimal17671.nonAceRouteCases_coverage
#print axioms NesMario.Bounds.Optimal17671.nonAce_axeEndOptimal_from_boot_param
#print axioms NesMario.Bounds.Optimal17671.headline_v3_sound_decomp_ge_17387
#print axioms NesMario.Bounds.Optimal17671.nonAce_axeEndOptimal_17387
#print axioms NesMario.Bounds.Optimal17671.nonAce_tasObjective_lower_param
#print axioms NesMario.Bounds.Optimal17671.nonAce_tasObjective_ge_17671
#print axioms NesMario.Bounds.Optimal17671.nonAce_axeEndOptimal_17671
