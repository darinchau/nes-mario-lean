import NesMario.Bounds.AllPaths
import NesMario.Bounds.RouteOnePlayer
import NesMario.Endgame.EndLevelCoupling
import NesMario.Endgame.Room84Early
import NesMario.Endgame.Room42Main
import NesMario.Endgame.FrameRuleRooms

/-!
# Exact 16-Path `{1, 4, 8}` Collapse, Upgraded V2 Global Margin (`21,691`), and `RouteOnePlayer` Bridge

Builds on `AllAreaDecode.lean`, `AllPaths.lean`, `RouteOnePlayer.lean`, `EndLevelCoupling.lean`,
`Room84Early.lean`, `Room42Main.lean`, and `FrameRuleRooms.lean` (zero edits to existing modules):

1. **Exact census & ROM-unreachability of the 16 `{1, 4, 8}` skeleton paths**:
   - Directly certifies the `PlayerEntrance` (`$B078..$B09A`), `HalfwayPage` (`$904F..$9053`),
     `NextArea` (`$B2FD..$B317`), `HandleClimbing` (`$DE73..$DE76`), `FlagpoleRoutine`
     (`$B8A8..$B8AB`), and `Area $29` (`$A832`) bytes from `NesMario.smbPrg`.
   - Proves across ALL 34 area blobs and ALL 34 enemy streams that `0x29` (`(0,1), (1,1), (3,1),
     (6,1)`) is the UNIQUE area with `PlayerEntranceCtrl ∈ {6, 7}`, zero `row-$0E` redirects
     target `0x29`, and `0x29` has zero `FlagpoleObject`s and empty `row-$0E`.
   - Under `romLegalEdge` (`.pipe` requires `PlayerEntranceCtrl ∈ {6, 7}`; `.flagpole` requires
     a direct or same-world `row-$0E` `FlagpoleObject`), **15 of the 16** `{1, 4, 8}` skeleton
     paths are eliminated (`refSkeletonPaths.filter isRomLegalPath = [referencePath]`), and
     **4,697 of all 4,717** candidate paths are eliminated (`20` ROM-legal paths remain, all 19
     non-reference ones visiting worlds outside `{1, 4, 8}`).

2. **Upgraded global edge-cost model `edgeCostV2` (`> 21,691` on all 4,701 non-skeleton paths)**:
   - Adds `EndLevelCoupling` Task 3 (`+32`/flagpole), A2 timer refund (`segRefundBound` /
     `segRefund3Bound` driven by each area's header byte 0 `GameTimerSetting` in `smbPrg`),
     exact `F - 7` flagpole trigger (`+9` px), and `Room84Early` Tier 1 (`2,622`, or conservative
     `2,619`).
   - Non-skeleton minimum jumps from `18,714` → **`21,691`** (**`+4,020` margin** over `17,671`!),
     while `referencePath` is `15,619` (every edge strictly ≤ HappyLee's measured `movie_graph.json`
     deltas; `16,183` when replacing `4-2/a1 + 4-2/a2 = 1,062` with `Room42Main.world42_tier1_ge_1626`,
     zero double-counting).
   - Sensitivity checks prove ALL 4,701 non-skeleton paths still exceed `17,671` under conservative
     `R5 = 276` (`21,688`), no `Room84Early` (`21,145`), `raw84` (`20,512`), `allBricks {4,5,6,8}`
     (`21,435`), and even `zeroPipe` (`18,198`, charging `0` on phantom `.pipe` edges!).

3. **Sub-variants within `{1, 4, 8}` (`referencePath`)**:
   - `1-1` (`$25`): direct (`40 → 3161`, `D = 3121`) requires `1,607` (`ramp`) / `1,613` (`vPot`)
     frames for `play + A2` (`1,751` with `T3 + T4`, `1,902` with `151` load), exceeding HappyLee's
     actual coin-room leg (`1,463` for `play + pipes + A2`; `1,748` total post-boot `f = 195..1942`)
     even when giving direct `0` frames for Task 0 `FlagpoleSlide`!
   - `4-2` (`$41 → $2F`): pipe base cost `913` vs vine raw base cost `785`; parametrized by the
     `notes/75-vine-scope.md` `AltEntranceControl = 2` warp-room penalty (`316`f vs `25`f = `+291`f,
     and `+267`f end-to-end), vine is dominated (`913 < 785 + 291 = 1,076`; `1,681 < 1,948`).

4. **Bridge to `RouteOnePlayer.onePlayer_last_segment_mem_routePaths`**:
   - Connects the machine-level 1P frame-route invariant directly to `AllPaths` elimination and
     `SkeletonPaths` ROM-legal collapse to `referencePath` (keeping `hstart`, `hrom`, `hcostV2`,
     and `OnePlayerFrameCase` as explicit hypotheses — zero unproved axioms).
-/

namespace NesMario.Bounds.SkeletonPaths

open NesMario
open NesMario.Bounds
open NesMario.Endgame.EndLevelCoupling
open NesMario.Endgame.Room84Early
open NesMario.Endgame.Room42Main
open NesMario.Endgame.FrameRuleRooms

/-! ## 1. Direct ROM Dispatch Certificates & 16-Path `{1, 4, 8}` Collapse -/

/-- Area header byte 0 read directly from `NesMario.smbPrg`. -/
def prgAreaHdr0 (ptr : Nat) : Nat := prgByte (prgAreaAddr ptr)

/-- `PlayerEntranceCtrl` (`$0710`), bits 5..3 of header byte 0 (`$9C6D..$9C72`). -/
def prgEntrCtrl (ptr : Nat) : Nat := (prgAreaHdr0 ptr / 8) % 8

/-- `GameTimerSetting` (`$0715`), bits 7..6 of header byte 0 (`$9C76..$9C7C`). -/
def prgTimerSetting (ptr : Nat) : Nat := (prgAreaHdr0 ptr / 64) % 4

/-- Starting `GameTimerDisplay` numeric value (`GameTimerData[setting] * 100 + 1`). -/
def prgTimerInit (ptr : Nat) : Nat :=
  prgGameTimerData.getD (prgTimerSetting ptr) 0 * 100 + 1

/-- Exact ROM bytes justifying `romLegalEdge` and `4-2`'s vine record (`$AD08`). -/
theorem romDispatchCert_true :
    -- `$B078..$B09A`: PlayerEntrance gates `IntroEntr` (`jmp NextArea $B315`) on `entr ∈ {6, 7}`.
    (prgBytes 0xB078 35 ==
      [0xAD, 0x10, 0x07, 0xC9, 0x06, 0xF0, 0x04, 0xC9, 0x07, 0xD0, 0x50,
       0xAD, 0xC4, 0x03, 0xD0, 0x05, 0xA9, 0x01, 0x4C, 0xE6, 0xB0,
       0x20, 0x1F, 0xB2, 0xCE, 0xDE, 0x06, 0xD0, 0x50,
       0xEE, 0x69, 0x07, 0x4C, 0x15, 0xB3]) &&
    -- `$904F..$9053`: HalfwayPage only overwrites `PlayerEntranceCtrl := 0x02` (`∉ {6, 7}`).
    (prgBytes 0x904F 5 == [0xA9, 0x02, 0x8D, 0x10, 0x07]) &&
    -- `$B2FD..$B317`: flagpole `NextArea` increments `LevelNumber` ($075C) then `AreaNumber` ($0760).
    (prgBytes 0xB2FD 27 ==
      [0xEE, 0x5C, 0x07, 0xAD, 0x5C, 0x07, 0xC9, 0x03, 0xD0, 0x0E,
       0xAC, 0x5F, 0x07, 0xAD, 0x48, 0x07, 0xD9, 0xC2, 0xB2, 0x90,
       0x03, 0xEE, 0x5D, 0x07, 0xEE, 0x60, 0x07]) &&
    -- `$DE73..$DE76`: HandleClimbing enters `GES = 4` (`FlagpoleSlide`).
    (prgBytes 0xDE73 4 == [0xA9, 0x04, 0x85, 0x0E]) &&
    -- `$B8A8..$B8AB`: FlagpoleRoutine enters `GES = 5` (`PlayerEndLevel`).
    (prgBytes 0xB8A8 4 == [0xA9, 0x05, 0x85, 0x0E]) &&
    -- `$A832..$A83A`: complete `0x29` intro room (`entr = 7`, IntroPipe only, no flagpole).
    (prgBytes 0xA832 9 == [0x38, 0x11, 0x0F, 0x26, 0xAD, 0x40, 0x3D, 0xC7, 0xFD]) &&
    -- `$AD08..$AD09`: 4-2 underground vine brick (`page 4, col 0, row 3, id 5` -> `x = 1024`).
    (prgBytes 0xAD08 2 == [0x03, 0x85]) = true := by
  native_decide

/-- Across ALL 34 area blobs, only index `12` (`$A832`, `ptr = 0x29`) has `PlayerEntranceCtrl ∈ {6, 7}`;
across ALL 36 world-area slots, only `(0,1), (1,1), (3,1), (6,1)` map to `0x29`; and across
ALL 34 enemy streams, ZERO `row-$0E` redirects target `ptr % 128 = 0x29`. -/
theorem entrCtrl_67_unique_29 :
    ((List.range 34).filter fun idx =>
      let h0 := prgByte (prgAreaAddrOfIdx idx)
      let ec := (h0 / 8) % 8
      ec = 6 || ec = 7) = [12] &&
    prgAreaAddrOfIdx 12 == 0xA832 &&
    ((List.range 8).flatMap fun w =>
      (List.range (worldSize w)).filterMap fun a =>
        let ptr := findAreaPointer w a
        let ec := prgEntrCtrl ptr
        if ec = 6 || ec = 7 then some (w, a, ptr) else none) =
      [(0, 1, 0x29), (1, 1, 0x29), (3, 1, 0x29), (6, 1, 0x29)] &&
    ((List.range 34).all fun idx =>
      (prgRow0eOverridesGo (prgEnemyAddrOfIdx idx) 0 200).all fun t =>
        t.2.1 % 128 != 0x29) &&
    ((prgDecodeArea 0x29).any isFlagpole == false) &&
    (prgRow0eOverrides 0x29 == []) = true := by
  native_decide

/-- The 5 reference flagpole headers decoded via `prgTimerInit` agree identically with
`EndLevelCoupling.flagpoleLimits`. -/
theorem timerInit_matches_endLevelCoupling :
    [0x25, 0x22, 0x30, 0x32, 0x21].map prgTimerInit = flagpoleLimits ∧
    flagpoleLimits = [401, 401, 301, 401, 301] := by
  constructor
  · native_decide
  · exact flagpoleLimits_eq

/-- Whether area `(w, ptr)` contains a `FlagpoleObject` directly or via a same-world `row-$0E`
exit (e.g. `1-2`/`2-2`/`4-2`/`7-2` exiting into `0x25` page 11). -/
def hasFlagpoleOrRow0e (w ptr : Nat) : Bool :=
  (prgDecodeArea ptr).any isFlagpole ||
    (prgRow0eOverrides ptr).any fun t => t.1 = w && (prgDecodeArea t.2.1).any isFlagpole

/-- ROM-legality predicate for candidate graph edges:
- `.pipe` (`AreaNumber` incremented without `LevelNumber`) requires `IntroEntr` (`$B078..$B098`),
  so `PlayerEntranceCtrl ∈ {6, 7}` (uniquely `0x29` across the entire ROM).
- `.flagpole` (`PlayerEndLevel` `$B2FD`) requires a direct or same-world `row-$0E` `FlagpoleObject`.
- `.world` and `.warp*` are kept unconditionally legal at this level. -/
def romLegalEdge (u : RouteKey) (e : RouteEdge) : Bool :=
  let ptr := keyPointer u
  match e.kind with
  | .pipe =>
    let ec := prgEntrCtrl ptr
    ec = 6 || ec = 7
  | .flagpole => hasFlagpoleOrRow0e u.world ptr
  | .world | .warpLeft | .warpMiddle | .warpRight => true

/-- Whether every consecutive transition `(u, v)` in `p` admits at least one ROM-legal edge in
`routeEdges u`. -/
def isRomLegalPath : List RouteKey → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest =>
    (routeEdges u).any (fun e => e.dest == v && romLegalEdge u e) && isRomLegalPath (v :: rest)

/-- Explicit listing of all 16 `{1, 4, 8}` skeleton paths (`refSkeletonPaths` order):
- `[0..3]`:   `1-1 --F--> 1-2/a1 --F--> (0,2,2)` (illegal: `0x29` has no flagpole)
- `[4]`:      `4-2/a1 --F--> (3,2,2)` (illegal: `0x29` has no flagpole)
- **`[5]`**:  **`referencePath`** (ALL 9 edges ROM-legal)
- `[6..7]`:   `4-1 --P--> (3,0,1)` (illegal: `0x22` has `entr = 2 ∉ {6, 7}`)
- `[8..15]`:  `1-1 --P--> (0,0,1)` (illegal: `0x25` has `entr = 2 ∉ {6, 7}`) -/
def skeleton16Explicit : List (List RouteKey) := [
  [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,2,2⟩, ⟨3,0,0⟩, ⟨3,1,1⟩, ⟨3,2,2⟩, ⟨7,0,0⟩, ⟨7,1,1⟩, ⟨7,2,2⟩, ⟨7,3,3⟩], -- [0]  bad: (0,1,1) F, (3,1,1) F
  [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,2,2⟩, ⟨3,0,0⟩, ⟨3,1,1⟩, ⟨3,1,2⟩, ⟨7,0,0⟩, ⟨7,1,1⟩, ⟨7,2,2⟩, ⟨7,3,3⟩], -- [1]  bad: (0,1,1) F
  [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,2,2⟩, ⟨3,0,0⟩, ⟨3,0,1⟩, ⟨3,1,2⟩, ⟨7,0,0⟩, ⟨7,1,1⟩, ⟨7,2,2⟩, ⟨7,3,3⟩], -- [2]  bad: (0,1,1) F, (3,0,0) P, (3,0,1) F
  [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,2,2⟩, ⟨3,0,0⟩, ⟨3,0,1⟩, ⟨3,0,2⟩, ⟨7,0,0⟩, ⟨7,1,1⟩, ⟨7,2,2⟩, ⟨7,3,3⟩], -- [3]  bad: (0,1,1) F, (3,0,0) P
  [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,1,2⟩, ⟨3,0,0⟩, ⟨3,1,1⟩, ⟨3,2,2⟩, ⟨7,0,0⟩, ⟨7,1,1⟩, ⟨7,2,2⟩, ⟨7,3,3⟩], -- [4]  bad: (3,1,1) F
  [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,1,2⟩, ⟨3,0,0⟩, ⟨3,1,1⟩, ⟨3,1,2⟩, ⟨7,0,0⟩, ⟨7,1,1⟩, ⟨7,2,2⟩, ⟨7,3,3⟩], -- [5]  referencePath (LEGAL)
  [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,1,2⟩, ⟨3,0,0⟩, ⟨3,0,1⟩, ⟨3,1,2⟩, ⟨7,0,0⟩, ⟨7,1,1⟩, ⟨7,2,2⟩, ⟨7,3,3⟩], -- [6]  bad: (3,0,0) P, (3,0,1) F
  [⟨0,0,0⟩, ⟨0,1,1⟩, ⟨0,1,2⟩, ⟨3,0,0⟩, ⟨3,0,1⟩, ⟨3,0,2⟩, ⟨7,0,0⟩, ⟨7,1,1⟩, ⟨7,2,2⟩, ⟨7,3,3⟩], -- [7]  bad: (3,0,0) P
  [⟨0,0,0⟩, ⟨0,0,1⟩, ⟨0,1,2⟩, ⟨3,0,0⟩, ⟨3,1,1⟩, ⟨3,2,2⟩, ⟨7,0,0⟩, ⟨7,1,1⟩, ⟨7,2,2⟩, ⟨7,3,3⟩], -- [8]  bad: (0,0,0) P, (0,0,1) F, (3,1,1) F
  [⟨0,0,0⟩, ⟨0,0,1⟩, ⟨0,1,2⟩, ⟨3,0,0⟩, ⟨3,1,1⟩, ⟨3,1,2⟩, ⟨7,0,0⟩, ⟨7,1,1⟩, ⟨7,2,2⟩, ⟨7,3,3⟩], -- [9]  bad: (0,0,0) P, (0,0,1) F
  [⟨0,0,0⟩, ⟨0,0,1⟩, ⟨0,1,2⟩, ⟨3,0,0⟩, ⟨3,0,1⟩, ⟨3,1,2⟩, ⟨7,0,0⟩, ⟨7,1,1⟩, ⟨7,2,2⟩, ⟨7,3,3⟩], -- [10] bad: (0,0,0) P, (0,0,1) F, (3,0,0) P, (3,0,1) F
  [⟨0,0,0⟩, ⟨0,0,1⟩, ⟨0,1,2⟩, ⟨3,0,0⟩, ⟨3,0,1⟩, ⟨3,0,2⟩, ⟨7,0,0⟩, ⟨7,1,1⟩, ⟨7,2,2⟩, ⟨7,3,3⟩], -- [11] bad: (0,0,0) P, (0,0,1) F, (3,0,0) P
  [⟨0,0,0⟩, ⟨0,0,1⟩, ⟨0,0,2⟩, ⟨3,0,0⟩, ⟨3,1,1⟩, ⟨3,2,2⟩, ⟨7,0,0⟩, ⟨7,1,1⟩, ⟨7,2,2⟩, ⟨7,3,3⟩], -- [12] bad: (0,0,0) P, (3,1,1) F
  [⟨0,0,0⟩, ⟨0,0,1⟩, ⟨0,0,2⟩, ⟨3,0,0⟩, ⟨3,1,1⟩, ⟨3,1,2⟩, ⟨7,0,0⟩, ⟨7,1,1⟩, ⟨7,2,2⟩, ⟨7,3,3⟩], -- [13] bad: (0,0,0) P
  [⟨0,0,0⟩, ⟨0,0,1⟩, ⟨0,0,2⟩, ⟨3,0,0⟩, ⟨3,0,1⟩, ⟨3,1,2⟩, ⟨7,0,0⟩, ⟨7,1,1⟩, ⟨7,2,2⟩, ⟨7,3,3⟩], -- [14] bad: (0,0,0) P, (3,0,0) P, (3,0,1) F
  [⟨0,0,0⟩, ⟨0,0,1⟩, ⟨0,0,2⟩, ⟨3,0,0⟩, ⟨3,0,1⟩, ⟨3,0,2⟩, ⟨7,0,0⟩, ⟨7,1,1⟩, ⟨7,2,2⟩, ⟨7,3,3⟩]  -- [15] bad: (0,0,0) P, (3,0,0) P
]

theorem refSkeletonPaths_eq_explicit : refSkeletonPaths = skeleton16Explicit := by decide

/-- **15 of 16 `{1, 4, 8}` skeleton paths are ROM-illegal**: only `referencePath` survives! -/
theorem romLegal_skeleton_eq_reference :
    refSkeletonPaths.filter isRomLegalPath = [referencePath] := by
  native_decide

theorem romIllegal_skeleton_count :
    (refSkeletonPaths.filter fun p => !isRomLegalPath p).length = 15 := by
  native_decide

theorem referencePath_isRomLegal : isRomLegalPath referencePath = true := by
  native_decide

/-- Across ALL 4,717 paths in `RouteGraph.routePaths`, exactly `20` are ROM-legal (`4,697`
eliminated), and all `19` non-`referencePath` ROM-legal paths visit worlds outside `{1, 4, 8}`. -/
theorem romLegal_all_4717_cert :
    (routePaths.filter isRomLegalPath).length = 20 ∧
    ∀ p ∈ (routePaths.filter isRomLegalPath).filter (fun q => q != referencePath),
      isRefSkeleton p = false := by
  have h :
      ((routePaths.filter isRomLegalPath).length == 20 &&
        ((routePaths.filter isRomLegalPath).filter (fun q => q != referencePath)).all
          (fun q => !isRefSkeleton q)) = true := by
    native_decide
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at h
  exact h

theorem romLegal_all_4717_count : (routePaths.filter isRomLegalPath).length = 20 :=
  romLegal_all_4717_cert.1

theorem romLegal_nonref_is_non_skeleton {p : List RouteKey}
    (hp : p ∈ routePaths) (hleg : isRomLegalPath p = true) (hne : p ≠ referencePath) :
    isRefSkeleton p = false := by
  exact romLegal_all_4717_cert.2 p
    (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hp, hleg⟩, bne_iff_ne.mpr hne⟩)

/-- A ROM-legal `{1, 4, 8}` skeleton path is strictly equal to `referencePath`. -/
theorem romLegal_skeleton_unique {p : List RouteKey}
    (hsk : p ∈ refSkeletonPaths) (hleg : isRomLegalPath p = true) :
    p = referencePath := by
  have hmem : p ∈ refSkeletonPaths.filter isRomLegalPath := List.mem_filter.mpr ⟨hsk, hleg⟩
  rw [romLegal_skeleton_eq_reference] at hmem
  simpa using hmem

/-! ## 2. Upgraded V2 Edge-Cost Model (A2 + Task 3 + `F - 7` + `Room84Early`) -/

/-- Sub-area-aware minimum play cost (`direct` with 1-segment `segRefundBound`, or any same-world
`row-$0E` shortcut with 3-segment `segRefund3Bound` when `useA2 = true`). -/
def subAreaMinCostV2 (vineIds : List Nat) (useA2 : Bool) (w ptr targetX : Nat) : Nat :=
  let objs := prgDecodeArea ptr
  let timerL := if useA2 then prgTimerInit ptr else 0
  let tDir := travelCost ptr (targetX - spawn0X)
  let direct := if useA2 then segRefundBound timerL tDir else tDir
  let ovs := (prgRow0eOverrides ptr).filter fun t => t.1 = w
  ovs.foldl (fun best t =>
    let rp := t.2.1
    let rpg := t.2.2
    if rp % 128 = ptr % 128 then best
    else
      let rObjs := prgDecodeArea rp
      let rBacks := (prgRow0eOverrides rp).filter fun rt =>
        rt.1 = w && rt.2.1 % 128 = ptr % 128
      match rBacks with
      | [] => best
      | _ =>
        let maxRetPage := rBacks.foldl (fun acc rt => Nat.max acc rt.2.2) 0
        let retSpawn := maxRetPage * 256 + minAltSpawnX
        let legAfter := travelCost ptr (targetX - retSpawn)
        let subSpawn := rpg * 256 + minAltSpawnX
        let rExit? := minObjTrig? rObjs fun o =>
          (isExitPipe o || isWaterPipe o) && decide (subSpawn ≤ o.x - 16)
        let subTravel := match rExit? with
          | some ex => travelCost rp (ex - subSpawn)
          | none => 0
        let isPipeRoom := rp % 128 = 0x42 || rp % 128 = 0x00 || rp % 128 = 0x02
        let entry? :=
          if isPipeRoom then minObjTrig? objs fun o => isUsagePipe o && decide (o.x - 16 < targetX)
          else minObjTrig? objs fun o => isVineBlock vineIds o && decide (o.x - 16 < targetX)
        match entry? with
        | none => best
        | some entX =>
          let io := if isPipeRoom then pipeShortHandoff else handoffFrames
          let t1 := travelCost ptr (entX - spawn0X)
          let cand :=
            if useA2 then segRefund3Bound timerL t1 subTravel legAfter + io + io
            else t1 + io + subTravel + io + legAfter
          Nat.min best cand) direct

/-- Upgraded ROM-derived edge cost incorporating `EndLevelCoupling` (Task 3 `+32`f + A2 refund)
and `FrameRuleRooms` exact flagpole trigger (`F - 7` = `tx + 9`). -/
def edgeCostV2With (vineIds : List Nat) (pipeStrict useF7 useA2T3 : Bool)
    (u : RouteKey) (e : RouteEdge) : Nat :=
  let ptr := keyPointer u
  let objs := prgDecodeArea ptr
  let load := entryLoadCost u
  let shift := if useF7 then 9 else 0
  let t3 := if useA2T3 then flagRaiseFrames starFlagInitY else 0
  let playExit :=
    match e.kind with
    | .flagpole =>
      match minObjTrig? objs isFlagpole with
      | some tx => subAreaMinCostV2 vineIds useA2T3 u.world ptr (tx + shift) + t3 + timerSixTicks
      | none =>
        match minObjTrig? objs isIntroPipe with
        | some tx => subAreaMinCostV2 vineIds false u.world ptr tx + pipeShortHandoff
        | none =>
          match minObjTrig? objs isWaterPipe with
          | some tx => subAreaMinCostV2 vineIds false u.world ptr tx + pipeShortHandoff
          | none =>
            match minObjTrig? objs isExitPipe with
            | some tx => subAreaMinCostV2 vineIds false u.world ptr tx + pipeShortHandoff
            | none => timerSixTicks
    | .world =>
      match minObjTrig? objs isAxeObj with
      | some tx => subAreaMinCostV2 vineIds false u.world ptr tx + timerSixTicks
      | none =>
        match minObjTrig? objs isFlagpole with
        | some tx => subAreaMinCostV2 vineIds useA2T3 u.world ptr (tx + shift) + t3 + timerSixTicks
        | none => timerSixTicks
    | .pipe =>
      match minObjTrig? objs isIntroPipe with
      | some tx => subAreaMinCostV2 vineIds false u.world ptr tx + pipeShortHandoff
      | none =>
        match minObjTrig? objs isWaterPipe with
        | some tx => subAreaMinCostV2 vineIds false u.world ptr tx + pipeShortHandoff
        | none =>
          if !pipeStrict then 0
          else
            match minObjTrig? objs isFlagpole with
            | some tx =>
              subAreaMinCostV2 vineIds useA2T3 u.world ptr (tx + shift) + t3 + timerSixTicks
            | none =>
              match minObjTrig? objs isExitPipe with
              | some tx => subAreaMinCostV2 vineIds false u.world ptr tx + pipeShortHandoff
              | none => pipeShortHandoff
    | .warpLeft | .warpMiddle | .warpRight =>
      warpExitCostWith vineIds u
  load + playExit

def edgeCostV2 : RouteKey → RouteEdge → Nat := edgeCostV2With [5] true true true
def edgeCostV2AllBricks : RouteKey → RouteEdge → Nat := edgeCostV2With [4, 5, 6, 8] true true true
def edgeCostV2ZeroPipe : RouteKey → RouteEdge → Nat := edgeCostV2With [5] false true true

/-- World 8-4 terminal cost upgraded with `Room84Early.world84_tier1_ge_2622` (`151 + 2622 = 2773`). -/
def finalCost84V2 : Nat := levelLoadFrames + 2622

/-- Conservative World 8-4 terminal cost (`Room84Early.world84_tier1_r5_276_ge_2619`: `2770`). -/
def finalCost84V2Conserv : Nat := levelLoadFrames + 2619

theorem finalCost84V2_eq : finalCost84V2 = 2773 := by
  unfold finalCost84V2; rw [levelLoadFrames_eq]

theorem finalCost84V2Conserv_eq : finalCost84V2Conserv = 2770 := by
  unfold finalCost84V2Conserv; rw [levelLoadFrames_eq]

theorem finalCost84V2_of_room84 (n1 n2 n3 n4 n5 : Nat)
    (h1 : 518 ≤ n1) (h2 : 261 ≤ n2) (h3 : 184 ≤ n3) (h4 : 696 ≤ n4) (h5 : 279 ≤ n5) :
    finalCost84V2 ≤ levelLoadFrames + (n1 + n2 + n3 + HANDRUNG_PROVEN.sum + n4 + n5) := by
  have hr := world84_tier1_ge_2622 n1 n2 n3 n4 n5 h1 h2 h3 h4 h5
  unfold finalCost84V2; omega

theorem finalCost84V2Conserv_of_room84 (n1 n2 n3 n4 n5 : Nat)
    (h1 : 518 ≤ n1) (h2 : 261 ≤ n2) (h3 : 184 ≤ n3) (h4 : 696 ≤ n4) (h5 : 276 ≤ n5) :
    finalCost84V2Conserv ≤ levelLoadFrames + (n1 + n2 + n3 + HANDRUNG_PROVEN.sum + n4 + n5) := by
  have hr := world84_tier1_r5_276_ge_2619 n1 n2 n3 n4 n5 h1 h2 h3 h4 h5
  unfold finalCost84V2Conserv; omega

def pathCostV2 : List RouteKey → Nat := pathCostWith edgeCostV2 finalCost84V2
def pathCostV2Conserv : List RouteKey → Nat := pathCostWith edgeCostV2 finalCost84V2Conserv
def pathCostV2NoR84 : List RouteKey → Nat := pathCostWith edgeCostV2 finalCost84Proven
def pathCostV2Raw84 : List RouteKey → Nat := pathCostWith edgeCostV2 finalCost84Raw
def pathCostV2AllBricks : List RouteKey → Nat := pathCostWith edgeCostV2AllBricks finalCost84V2
def pathCostV2ZeroPipe : List RouteKey → Nat := pathCostWith edgeCostV2ZeroPipe finalCost84V2

/-- Every V2 reference-path edge cost is strictly below HappyLee's measured `movie_graph.json`
frame deltas (`[1943, 499, 1323, 2276, 499, 1182, 3090, 2143, 2101, 2811]`). -/
theorem edgeCostV2_reference_le_happylee :
    let refEdges : List (RouteKey × RouteEdge × Nat) := [
      (⟨0, 0, 0⟩, ⟨⟨0, 1, 1⟩, .flagpole⟩, 1943),
      (⟨0, 1, 1⟩, ⟨⟨0, 1, 2⟩, .pipe⟩, 499),
      (⟨0, 1, 2⟩, ⟨⟨3, 0, 0⟩, .warpLeft⟩, 1323),
      (⟨3, 0, 0⟩, ⟨⟨3, 1, 1⟩, .flagpole⟩, 2276),
      (⟨3, 1, 1⟩, ⟨⟨3, 1, 2⟩, .pipe⟩, 499),
      (⟨3, 1, 2⟩, ⟨⟨7, 0, 0⟩, .warpLeft⟩, 1182),
      (⟨7, 0, 0⟩, ⟨⟨7, 1, 1⟩, .flagpole⟩, 3090),
      (⟨7, 1, 1⟩, ⟨⟨7, 2, 2⟩, .flagpole⟩, 2143),
      (⟨7, 2, 2⟩, ⟨⟨7, 3, 3⟩, .flagpole⟩, 2101)
    ]
    refEdges.map (fun t => edgeCostV2 t.1 t.2.1) =
      [1479, 277, 1175, 2062, 277, 785, 2889, 2007, 1895] ∧
    refEdges.all (fun t => decide (edgeCostV2 t.1 t.2.1 ≤ t.2.2)) = true ∧
    finalCost84V2 ≤ 2811 ∧
    (refEdges.map (fun t => edgeCostV2 t.1 t.2.1)).sum + finalCost84V2 = 15619 := by
  native_decide

/-- Non-double-counting check with `Room42Main.world42_tier1_ge_1626`: replacing the disjoint
`4-2/a1 (277) + 4-2/a2 (785) = 1,062` pair with `1,626` lifts `referencePath` from `15,619` to
`16,183` (still strictly ≤ HappyLee's `17,867`, slack `1,684`). -/
theorem ref_v2_with_room42_eq (nMain nWarp : Nat)
    (hMain : 545 ≤ nMain) (hWarp : 464 ≤ nWarp) :
    15619 - (277 + 785) + 1626 = 16183 ∧
    16183 ≤ 15619 - (277 + 785) + (forced42Frames + nMain + nWarp) ∧
    16183 ≤ 17867 := by
  have h42 := world42_tier1_ge_1626 nMain nWarp hMain hWarp
  omega

-- Cached V2 edge costs for fast single-pass enumeration over all 4,717 paths.
def edgeCostV2Cache : Array (List (Nat × Nat)) := buildEdgeCostCache edgeCostV2

def cachedEdgeCostV2 (u v : RouteKey) : Nat :=
  let ui := keyIdx u
  let vi := keyIdx v
  match (edgeCostV2Cache[ui]?).getD [] |>.find? (fun p => p.1 == vi) with
  | some p => p.2
  | none => 0

theorem cachedEdgeCostV2Valid_true :
    (routeKeys.all fun u =>
      (routeEdges u).all fun e =>
        decide (cachedEdgeCostV2 u e.dest = minEdgeCostWith edgeCostV2 u e.dest)) = true := by
  native_decide

def fastPathCostV2 : List RouteKey → Nat
  | [] => 0
  | [_] => finalCost84V2
  | u :: v :: rest => cachedEdgeCostV2 u v + fastPathCostV2 (v :: rest)

theorem fastPathCostV2_eq_pathCostV2 : ∀ p : List RouteKey,
    routePath p = true → (∀ k ∈ p, k.Valid) → fastPathCostV2 p = pathCostV2 p
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | u :: v :: rest, hp, hvk => by
    have hp' : (routeEdges u).any (fun e => e.dest == v) = true ∧
        routePath (v :: rest) = true := by
      simpa only [routePath, Bool.and_eq_true] using hp
    obtain ⟨e, he, hdest⟩ := List.any_eq_true.mp hp'.1
    have hdest' : e.dest = v := beq_iff_eq.mp hdest
    have huMem : u ∈ routeKeys := (mem_routeKeys_iff_valid u).mpr (hvk u List.mem_cons_self)
    have heq : cachedEdgeCostV2 u v = minEdgeCostWith edgeCostV2 u v := by
      rw [← hdest']
      exact of_decide_eq_true
        ((List.all_eq_true.mp ((List.all_eq_true.mp cachedEdgeCostV2Valid_true) u huMem)) e he)
    have htail := fastPathCostV2_eq_pathCostV2 (v :: rest) hp'.2
      (fun k hk => hvk k (List.mem_cons_of_mem _ hk))
    simp only [fastPathCostV2, pathCostV2, pathCostWith, heq]
    have htail' : fastPathCostV2 (v :: rest) =
        pathCostWith edgeCostV2 finalCost84V2 (v :: rest) := htail
    rw [htail']

-- Inductive DAG DP tables (valid for candidate paths of ANY length).
def dpAllV2 : List (RouteKey × Nat) := buildDpAll edgeCostV2 finalCost84V2
def dpOtherV2 : List (RouteKey × Bool × Nat) := buildDpOther edgeCostV2 finalCost84V2
def dpOtherV2Conserv : List (RouteKey × Bool × Nat) := buildDpOther edgeCostV2 finalCost84V2Conserv
def dpOtherV2NoR84 : List (RouteKey × Bool × Nat) := buildDpOther edgeCostV2 finalCost84Proven
def dpOtherV2Raw84 : List (RouteKey × Bool × Nat) := buildDpOther edgeCostV2 finalCost84Raw
def dpOtherV2AllBricks : List (RouteKey × Bool × Nat) :=
  buildDpOther edgeCostV2AllBricks finalCost84V2
def dpOtherV2ZeroPipe : List (RouteKey × Bool × Nat) :=
  buildDpOther edgeCostV2ZeroPipe finalCost84V2

theorem dpAllV2_valid : dpAllValid edgeCostV2 finalCost84V2 dpAllV2 = true := by native_decide
theorem dpOtherV2_valid : dpOtherValid edgeCostV2 finalCost84V2 dpOtherV2 = true := by native_decide
theorem dpOtherV2Conserv_valid :
    dpOtherValid edgeCostV2 finalCost84V2Conserv dpOtherV2Conserv = true := by native_decide
theorem dpOtherV2NoR84_valid :
    dpOtherValid edgeCostV2 finalCost84Proven dpOtherV2NoR84 = true := by native_decide
theorem dpOtherV2Raw84_valid :
    dpOtherValid edgeCostV2 finalCost84Raw dpOtherV2Raw84 = true := by native_decide
theorem dpOtherV2AllBricks_valid :
    dpOtherValid edgeCostV2AllBricks finalCost84V2 dpOtherV2AllBricks = true := by native_decide
theorem dpOtherV2ZeroPipe_valid :
    dpOtherValid edgeCostV2ZeroPipe finalCost84V2 dpOtherV2ZeroPipe = true := by native_decide

theorem dpV2Values_exact :
    dpLookup dpAllV2 ⟨0, 0, 0⟩ = 15619 ∧
    dpOtherLookup dpOtherV2 ⟨0, 0, 0⟩ false = 21691 ∧
    dpOtherLookup dpOtherV2Conserv ⟨0, 0, 0⟩ false = 21688 ∧
    dpOtherLookup dpOtherV2NoR84 ⟨0, 0, 0⟩ false = 21145 ∧
    dpOtherLookup dpOtherV2Raw84 ⟨0, 0, 0⟩ false = 20512 ∧
    dpOtherLookup dpOtherV2AllBricks ⟨0, 0, 0⟩ false = 21435 ∧
    dpOtherLookup dpOtherV2ZeroPipe ⟨0, 0, 0⟩ false = 18198 := by
  native_decide

theorem all_valid_paths_v2_ge_15619 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩) :
    15619 ≤ pathCostV2 p := by
  have h := dpAll_le_pathCost edgeCostV2 finalCost84V2 dpAllV2 dpAllV2_valid
    p ⟨0, 0, 0⟩ hp hvk hstart hlast
  rw [dpV2Values_exact.1] at h
  exact h

/-- **Headline Wave 2 global margin**: every valid path visiting any world outside `{1, 4, 8}`
costs at least **`21,691`** frames (**`+4,020`** above `17,671`, **`+1,691`** above `20,000`!). -/
theorem non_skeleton_valid_paths_v2_ge_21691 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩)
    (hnot : isRefSkeleton p = false) :
    21691 ≤ pathCostV2 p := by
  have h := dpOther_le_pathCost edgeCostV2 finalCost84V2 dpOtherV2 dpOtherV2_valid
    p ⟨0, 0, 0⟩ false hp hvk hstart hlast (Or.inr ⟨rfl, hnot⟩)
  rw [dpV2Values_exact.2.1] at h
  exact h

theorem non_skeleton_valid_paths_v2_conserv_ge_21688 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩)
    (hnot : isRefSkeleton p = false) :
    21688 ≤ pathCostV2Conserv p := by
  have h := dpOther_le_pathCost edgeCostV2 finalCost84V2Conserv dpOtherV2Conserv
    dpOtherV2Conserv_valid p ⟨0, 0, 0⟩ false hp hvk hstart hlast (Or.inr ⟨rfl, hnot⟩)
  rw [dpV2Values_exact.2.2.1] at h
  exact h

theorem non_skeleton_valid_paths_v2_noR84_ge_21145 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩)
    (hnot : isRefSkeleton p = false) :
    21145 ≤ pathCostV2NoR84 p := by
  have h := dpOther_le_pathCost edgeCostV2 finalCost84Proven dpOtherV2NoR84
    dpOtherV2NoR84_valid p ⟨0, 0, 0⟩ false hp hvk hstart hlast (Or.inr ⟨rfl, hnot⟩)
  rw [dpV2Values_exact.2.2.2.1] at h
  exact h

theorem non_skeleton_valid_paths_v2_raw84_ge_20512 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩)
    (hnot : isRefSkeleton p = false) :
    20512 ≤ pathCostV2Raw84 p := by
  have h := dpOther_le_pathCost edgeCostV2 finalCost84Raw dpOtherV2Raw84
    dpOtherV2Raw84_valid p ⟨0, 0, 0⟩ false hp hvk hstart hlast (Or.inr ⟨rfl, hnot⟩)
  rw [dpV2Values_exact.2.2.2.2.1] at h
  exact h

theorem non_skeleton_valid_paths_v2_allBricks_ge_21435 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩)
    (hnot : isRefSkeleton p = false) :
    21435 ≤ pathCostV2AllBricks p := by
  have h := dpOther_le_pathCost edgeCostV2AllBricks finalCost84V2 dpOtherV2AllBricks
    dpOtherV2AllBricks_valid p ⟨0, 0, 0⟩ false hp hvk hstart hlast (Or.inr ⟨rfl, hnot⟩)
  rw [dpV2Values_exact.2.2.2.2.2.1] at h
  exact h

/-- Even setting phantom `.pipe` edges to `0` play/exit frames, every non-skeleton path costs
at least **`18,198` > `17,671`** (`+527` margin!). -/
theorem non_skeleton_valid_paths_v2_zeroPipe_ge_18198 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩)
    (hnot : isRefSkeleton p = false) :
    18198 ≤ pathCostV2ZeroPipe p := by
  have h := dpOther_le_pathCost edgeCostV2ZeroPipe finalCost84V2 dpOtherV2ZeroPipe
    dpOtherV2ZeroPipe_valid p ⟨0, 0, 0⟩ false hp hvk hstart hlast (Or.inr ⟨rfl, hnot⟩)
  rw [dpV2Values_exact.2.2.2.2.2.2] at h
  exact h

private theorem start_valid_v2 : (⟨0, 0, 0⟩ : RouteKey).Valid := by
  refine ⟨by decide, by decide, ?_⟩
  show 0 < worldSize 0
  have hw : worldSize 0 = 5 := by
    unfold worldSize; rw [← prgTables_eq_level.1]; native_decide
  omega

theorem mem_routePaths_fastPathCostV2_eq {p : List RouteKey} (hp : p ∈ routePaths) :
    fastPathCostV2 p = pathCostV2 p := by
  have hmem := (List.mem_filter.mp hp).1
  obtain ⟨hrp, hvk, _, _⟩ := pathsFromFuel_props 36 ⟨0, 0, 0⟩ start_valid_v2 p hmem
  exact fastPathCostV2_eq_pathCostV2 p hrp hvk

/-- Single-pass enumeration certificate over ALL 4,717 paths in `routePaths` under `pathCostV2`. -/
def v2CensusCheck : Bool :=
  let ps := routePaths
  let under := ps.filter fun p => decide (fastPathCostV2 p ≤ 17671)
  let underLeg := ps.filter fun p => isRomLegalPath p && decide (fastPathCostV2 p ≤ 17671)
  let nonSk := ps.filter fun p => !isRefSkeleton p
  fastPathCostV2 referencePath == 15619 &&
  under == refSkeletonPaths &&
  underLeg == [referencePath] &&
  listMin (ps.map fastPathCostV2) == 15619 &&
  listMin (nonSk.map fastPathCostV2) == 21691

theorem v2CensusCheck_true : v2CensusCheck = true := by native_decide

theorem v2_paths_le_17671_eq_skeleton :
    routePaths.filter (fun p => decide (pathCostV2 p ≤ 17671)) = refSkeletonPaths := by
  have h := v2CensusCheck_true
  simp only [v2CensusCheck, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.1.1.1.2]
  apply List.filter_congr
  intro p hp
  rw [mem_routePaths_fastPathCostV2_eq hp]

/-- Out of ALL 4,717 candidate paths, `referencePath` is the UNIQUE path that is both ROM-legal
and costs `≤ 17,671` under `pathCostV2` (all other 19 ROM-legal paths cost `≥ 21,691`!). -/
theorem v2_romLegal_le_17671_eq_reference :
    routePaths.filter (fun p => isRomLegalPath p && decide (pathCostV2 p ≤ 17671)) =
      [referencePath] := by
  have h := v2CensusCheck_true
  simp only [v2CensusCheck, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.1.1.2]
  apply List.filter_congr
  intro p hp
  rw [mem_routePaths_fastPathCostV2_eq hp]

theorem romLegal_nonref_v2_ge_21691 {p : List RouteKey}
    (hp : p ∈ routePaths) (hleg : isRomLegalPath p = true) (hne : p ≠ referencePath) :
    21691 ≤ pathCostV2 p := by
  have hmem := (List.mem_filter.mp hp).1
  obtain ⟨hrp, hvk, hst, hlt⟩ := pathsFromFuel_props 36 ⟨0, 0, 0⟩ start_valid_v2 p hmem
  exact non_skeleton_valid_paths_v2_ge_21691 hrp hvk hst hlt
    (romLegal_nonref_is_non_skeleton hp hleg hne)

/-! ## 3. Sub-variants Within `{1, 4, 8}` (`referencePath`) -/

/-- World `1-1` (`$25`) direct run distance (`F - 7 = 3161`, `spawn0 = 40`). -/
def d11DirectF7 : Nat := 3168 - 7 - 40

theorem d11DirectF7_eq : d11DirectF7 = 3121 := by decide

theorem dPot_11_direct_lt :
    dPot 1263 < 256 * d11DirectF7 ∧ 256 * d11DirectF7 ≤ dPot 1264 := by
  rw [dPot_ge_30 1263 (by omega), dPot_ge_30 1264 (by omega), d11DirectF7_eq]
  decide

/-- Comparing `1-1` direct (`$25`, `40 → 3161`) vs `1-1` coin room (`$25 → $C2 → $25 p10`):
- Direct `ramp`: `1,258` play, `1,607` (`play + A2`), `1,745` (`+ T3 + T4`), `1,896` (`+ 151` load).
- Direct `vPot`: `1,264` play, `1,613` (`play + A2`), `1,751` (`+ T3 + T4`), `1,902` (`+ 151` load).
- Coin room V2 lower bound (`ret_spawn = 2584`): `1,190` (`play + pipes + A2`), `1,479` (`+ T3 + T4 + load`).
- Coin room `FrameRuleRooms` `vPot` (`ret_spawn = 2616`): `1,196` (`play + pipes + A2`), `1,485` (`+ T3 + T4 + load`).
- HappyLee actual coin-room leg (`cynes` `f = 195..1942`): `1,463` (`play + pipes + A2`), `1,748` (`+ T0 + T3 + T4 + T5`, excl. load/boot). -/
theorem oneOne_direct_vs_coin_room :
    flatMinRamp d11DirectF7 = 1258 ∧
    segRefundBound 401 1258 = 1607 ∧
    segRefundBound 401 1258 + 32 + 106 + 151 = 1896 ∧
    segRefundBound 401 1264 = 1613 ∧
    segRefundBound 401 1264 + 32 + 106 = 1751 ∧
    segRefundBound 401 1264 + 32 + 106 + 151 = 1902 ∧
    segRefund3Bound 401 352 77 241 + 148 = 1190 ∧
    segRefund3Bound 401 358 83 234 + 148 = 1196 ∧
    1463 < segRefundBound 401 1264 ∧
    1748 < segRefundBound 401 1264 + 32 + 106 := by
  decide

/-- Under `FrameRuleRooms.DryLegRun` + `gtRun` A2 + Task 3 (`32`) + Task 4 (`106`), skipping
the `1-1` coin room costs at least `1,751` post-load frames (beating even HappyLee's actual
`1,748`-frame post-load coin-room leg, which additionally includes `126`f Task 0 + `126`f Task 4
+ `1`f Task 5!). -/
theorem oneOne_direct_gt_coin_happylee {p v diff n gtc₀} {trace : List Bool}
    (hleg : DryLegRun p v diff d11DirectF7 n)
    (hlen : trace.length = n) (hgtc₀ : gtc₀ ≤ 24)
    (hnoTimeout : 401 - (gtRun trace gtc₀ 401).2 ≤ 401) :
    1751 ≤ n + awardFrames (gtRun trace gtc₀ 401).2 + flagRaiseFrames starFlagInitY + timerSixTicks ∧
    1748 < n + awardFrames (gtRun trace gtc₀ 401).2 + flagRaiseFrames starFlagInitY + timerSixTicks := by
  have hn : 1264 ≤ n :=
    frames_ge_of_vPot p v diff d11DirectF7 1264 n dPot_11_direct_lt.1
      hleg.hv0 hleg.hd0 hleg.hcap hleg.hsub hleg.hpost hleg.hstep hleg.hcov
  have ha2 : segRefundBound 401 1264 ≤ n + awardFrames (gtRun trace gtc₀ 401).2 := by
    have h := segRefund_of_gtRun 401 gtc₀ trace 1264 hgtc₀ (by omega) hnoTimeout
    rwa [hlen] at h
  have ht3 : flagRaiseFrames starFlagInitY = 32 := flagRaiseFrames_init
  have hval : segRefundBound 401 1264 = 1613 := by decide
  unfold timerSixTicks
  omega

/-- World `4-2` (`$41`) pipe (`x = 1344`, trigger `1328`) and vine (`x = 1024`, trigger `1008`)
base travel + reload + `$2F` warp-pipe (`784 - 24 = 760`) + `ChangeAreaTimer` (`48`) costs. -/
def fourTwoPipeBaseCost : Nat :=
  travelCost 0x41 (1328 - spawn0X) + handoffFrames +
    travelCost 0x2F (784 - minAltSpawnX) + changeAreaTimerVertical

def fourTwoVineBaseCost : Nat :=
  travelCost 0x41 (1008 - spawn0X) + handoffFrames +
    travelCost 0x2F (784 - minAltSpawnX) + changeAreaTimerVertical

theorem fourTwo_pipe_vine_costs_rom :
    fourTwoPipeBaseCost = 913 ∧
    fourTwoVineBaseCost = 785 ∧
    (prgDecodeArea 0x41).any (fun o => isUsagePipe o && decide (o.x - 16 = 1328)) = true ∧
    (prgDecodeArea 0x41).any (fun o => isVineBlock [5] o && decide (o.x - 16 = 1008)) = true := by
  native_decide

/-- Parametrized `4-2` vine domination theorem (`notes/75-vine-scope.md`):
given the `AltEntranceControl = 2` warp-room growth+climb penalty `alt2Penalty ≥ 291`
(`316`f measured in `cynes` vs pipe's `25`f), the vine sub-variant exceeds the pipe base bound
(`913 < 785 + 291 = 1,076`); and given the end-to-end vine delta `≥ 267`, it exceeds HappyLee's
full `4-2` time `1,681` (`1,948 > 1,681`). The `VineEntr` tick-level proof remains an explicit
hypothesis (not an axiom). -/
theorem fourTwo_vine_dominated {alt2Penalty e2eVineDelta : Nat}
    (hAlt2 : 291 ≤ alt2Penalty) (hE2E : 267 ≤ e2eVineDelta) :
    fourTwoPipeBaseCost < fourTwoVineBaseCost + alt2Penalty ∧
    1681 < 1681 + e2eVineDelta := by
  have hc := fourTwo_pipe_vine_costs_rom
  omega

/-! ## 4. Bridge to `RouteOnePlayer.onePlayer_last_segment_mem_routePaths` -/

/-- At hard-console boot, `(WorldNumber, LevelNumber, AreaNumber) = (0, 0, 0)`. -/
theorem smb_boot_routeKey_eq : machineRouteKey smbBootState = ⟨0, 0, 0⟩ := by
  unfold machineRouteKey ramRouteKey Smb.worldNumber Smb.levelNumber Smb.areaNumber Smb.r8
  native_decide

/-- Specialize `RouteOnePlayer.onePlayer_last_segment_mem_routePaths` when the final clean
segment begins at `⟨0, 0, 0⟩` (i.e. no post-world-0 continue/reset). -/
theorem onePlayer_last_seg_mem_routePaths_from_boot
    (Inv : Nes → Prop)
    (hboot : Inv smbBootState) (hstep : ∀ n p, Inv n → Inv (NesMario.step p n))
    (h1p : ∀ n, Inv n → IsOnePlayer n) (hcase : ∀ n p, Inv n → OnePlayerFrameCase n p)
    (pads : List UInt8)
    (hfinish : machineRouteKey (Endgame.run NesMario.step smbBootState pads) = ⟨7, 3, 3⟩)
    (hstart0 : ∀ seg start,
      (splitResets (machineKeyTrace smbBootState pads)).getLast? = some seg →
      compressKeys seg ∈ routePathsFrom start → start = ⟨0, 0, 0⟩) :
    ∃ seg, (splitResets (machineKeyTrace smbBootState pads)).getLast? = some seg ∧
      compressKeys seg ∈ routePaths := by
  obtain ⟨seg, start, hlast, hmem⟩ :=
    onePlayer_last_segment_mem_routePaths Inv hboot hstep h1p hcase pads hfinish
  have hs := hstart0 seg start hlast hmem
  subst hs
  exact ⟨seg, hlast, hmem⟩

private theorem splitResets_of_noReset : ∀ keys : List RouteKey,
    keys ≠ [] → noReset keys = true → splitResets keys = [keys]
  | [], hne, _ => (hne rfl).elim
  | [k], _, _ => rfl
  | a :: b :: rest, _, hno => by
    have hno' : isReset a b = false ∧ noReset (b :: rest) = true := by
      simpa only [noReset, Bool.and_eq_true, Bool.not_eq_true'] using hno
    have htail := splitResets_of_noReset (b :: rest) (by simp) hno'.2
    simp [splitResets, hno'.1, htail]

/-- Reset-free corollary: when a finishing 1P trace has no level/world resets, its entire
compressed trace `machineRouteTrace smbBootState pads` lies in `routePaths` (discharging
`hstart0` automatically via `smb_boot_routeKey_eq`). -/
theorem onePlayer_noReset_mem_routePaths
    (Inv : Nes → Prop)
    (hboot : Inv smbBootState) (hstep : ∀ n p, Inv n → Inv (NesMario.step p n))
    (h1p : ∀ n, Inv n → IsOnePlayer n) (hcase : ∀ n p, Inv n → OnePlayerFrameCase n p)
    (pads : List UInt8)
    (hfinish : machineRouteKey (Endgame.run NesMario.step smbBootState pads) = ⟨7, 3, 3⟩)
    (hnoReset : noReset (machineKeyTrace smbBootState pads) = true) :
    machineRouteTrace smbBootState pads ∈ routePaths := by
  have hne : machineKeyTrace smbBootState pads ≠ [] := by
    simp only [machineKeyTrace, ne_eq, List.map_eq_nil_iff]
    intro hnil
    have hlen := machineRams_length smbBootState pads
    rw [hnil] at hlen; simp at hlen
  have hsplit : splitResets (machineKeyTrace smbBootState pads) =
      [machineKeyTrace smbBootState pads] :=
    splitResets_of_noReset _ hne hnoReset
  have hhead : (machineKeyTrace smbBootState pads).head? = some ⟨0, 0, 0⟩ := by
    cases pads with
    | nil =>
      change some (machineRouteKey smbBootState) = some ⟨0, 0, 0⟩
      rw [smb_boot_routeKey_eq]
    | cons p ps =>
      change some (machineRouteKey smbBootState) = some ⟨0, 0, 0⟩
      rw [smb_boot_routeKey_eq]
  have hwalk := onePlayer_walkLaw Inv hboot hstep h1p hcase
  have hvalid := onePlayer_valid Inv hboot hstep h1p hcase
  have hsegPath := routePath_compress_of_walk_noReset _
    (routeWalk_machineKeyTrace smbBootState pads hwalk) hnoReset
  have hsegValid : ∀ k ∈ machineRouteTrace smbBootState pads, k.Valid :=
    fun k hk => mem_machineRouteTrace_valid smbBootState hvalid hk
  have hsimple := simplePath_of_routePath _ hsegPath hsegValid
  have hst : (machineRouteTrace smbBootState pads).head? = some ⟨0, 0, 0⟩ := by
    cases ht : machineKeyTrace smbBootState pads with
    | nil => exact (hne ht).elim
    | cons k ks =>
      rw [ht] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst k
      unfold machineRouteTrace; rw [ht]
      exact compressKeys_head? ⟨0, 0, 0⟩ ks
  have hgl : (machineRouteTrace smbBootState pads).getLast? = some ⟨7, 3, 3⟩ := by
    cases ht : machineKeyTrace smbBootState pads with
    | nil => exact (hne ht).elim
    | cons k ks =>
      unfold machineRouteTrace; rw [ht, compressKeys_last?, ← ht, machineKeyTrace_last, hfinish]
  have htrNe : machineRouteTrace smbBootState pads ≠ [] := by
    intro hnil; rw [hnil] at hst; simp at hst
  have hlen36 := routePath_length_le_36_of_nonempty htrNe hsegValid hsegPath hgl
  exact mem_routePathsFrom_of_path hsegPath hsimple hst hgl hlen36

/-- **Machine-level `RouteOnePlayer` → `AllPaths` + `SkeletonPaths` elimination (V2)**:
for any finishing 1P run whose final clean segment starts at `1-1`,
1. without `hrom`, `pads.length ≤ 17,671` forces `compressKeys seg ∈ refSkeletonPaths`
   (every non-skeleton path has `21,691 ≤ pads.length`!);
2. with `hrom` (`isRomLegalPath (compressKeys seg) = true`), **`compressKeys seg = referencePath`**. -/
theorem onePlayer_elim_v2_of_seg
    (Inv : Nes → Prop)
    (hboot : Inv smbBootState) (hstep : ∀ n p, Inv n → Inv (NesMario.step p n))
    (h1p : ∀ n, Inv n → IsOnePlayer n) (hcase : ∀ n p, Inv n → OnePlayerFrameCase n p)
    (pads : List UInt8)
    (hfinish : machineRouteKey (Endgame.run NesMario.step smbBootState pads) = ⟨7, 3, 3⟩)
    (hstart0 : ∀ seg start,
      (splitResets (machineKeyTrace smbBootState pads)).getLast? = some seg →
      compressKeys seg ∈ routePathsFrom start → start = ⟨0, 0, 0⟩)
    (hcostV2 : ∀ seg,
      (splitResets (machineKeyTrace smbBootState pads)).getLast? = some seg →
      pathCostV2 (compressKeys seg) ≤ seg.length - 1) :
    ∃ seg, (splitResets (machineKeyTrace smbBootState pads)).getLast? = some seg ∧
      compressKeys seg ∈ routePaths ∧
      15619 ≤ pads.length ∧
      (isRefSkeleton (compressKeys seg) = false → 21691 ≤ pads.length) ∧
      (pads.length ≤ 17671 → compressKeys seg ∈ refSkeletonPaths) ∧
      (isRomLegalPath (compressKeys seg) = true → pads.length ≤ 17671 →
        compressKeys seg = referencePath) := by
  obtain ⟨seg, hlast, hmem⟩ :=
    onePlayer_last_seg_mem_routePaths_from_boot Inv hboot hstep h1p hcase pads hfinish hstart0
  have hsegLen : pathCostV2 (compressKeys seg) ≤ pads.length :=
    machine_last_segment_lower hlast (hcostV2 seg hlast)
  have hmemFuel := (List.mem_filter.mp hmem).1
  obtain ⟨hrp, hvk, hst, hlt⟩ := pathsFromFuel_props 36 ⟨0, 0, 0⟩ start_valid_v2 _ hmemFuel
  have h15619 : 15619 ≤ pads.length :=
    Nat.le_trans (all_valid_paths_v2_ge_15619 hrp hvk hst hlt) hsegLen
  refine ⟨seg, hlast, hmem, h15619, ?_, ?_, ?_⟩
  · intro hnot
    exact Nat.le_trans (non_skeleton_valid_paths_v2_ge_21691 hrp hvk hst hlt hnot) hsegLen
  · intro hle
    have hpc : pathCostV2 (compressKeys seg) ≤ 17671 := Nat.le_trans hsegLen hle
    rw [← v2_paths_le_17671_eq_skeleton]
    exact List.mem_filter.mpr ⟨hmem, decide_eq_true hpc⟩
  · intro hleg hle
    have hpc : pathCostV2 (compressKeys seg) ≤ 17671 := Nat.le_trans hsegLen hle
    have hsk : compressKeys seg ∈ refSkeletonPaths := by
      rw [← v2_paths_le_17671_eq_skeleton]
      exact List.mem_filter.mpr ⟨hmem, decide_eq_true hpc⟩
    exact romLegal_skeleton_unique hsk hleg

/-- Reset-free headline bridge: any reset-free finishing 1P run satisfying the V2 cost and
ROM-legal edge obligations with `pads.length ≤ 17,671` MUST follow `referencePath` exactly. -/
theorem onePlayer_noReset_romLegal_eq_reference_v2
    (Inv : Nes → Prop)
    (hboot : Inv smbBootState) (hstep : ∀ n p, Inv n → Inv (NesMario.step p n))
    (h1p : ∀ n, Inv n → IsOnePlayer n) (hcase : ∀ n p, Inv n → OnePlayerFrameCase n p)
    (pads : List UInt8)
    (hfinish : machineRouteKey (Endgame.run NesMario.step smbBootState pads) = ⟨7, 3, 3⟩)
    (hnoReset : noReset (machineKeyTrace smbBootState pads) = true)
    (hcostV2 : pathCostV2 (machineRouteTrace smbBootState pads) ≤ pads.length)
    (hleg : isRomLegalPath (machineRouteTrace smbBootState pads) = true)
    (hle : pads.length ≤ 17671) :
    machineRouteTrace smbBootState pads = referencePath := by
  have hmem := onePlayer_noReset_mem_routePaths Inv hboot hstep h1p hcase pads hfinish hnoReset
  have hpc : pathCostV2 (machineRouteTrace smbBootState pads) ≤ 17671 :=
    Nat.le_trans hcostV2 hle
  have hfilt : machineRouteTrace smbBootState pads ∈
      routePaths.filter (fun p => isRomLegalPath p && decide (pathCostV2 p ≤ 17671)) :=
    List.mem_filter.mpr ⟨hmem, Bool.and_eq_true _ _ |>.mpr ⟨hleg, decide_eq_true hpc⟩⟩
  rw [v2_romLegal_le_17671_eq_reference] at hfilt
  simpa using hfilt

/-- Wave 1 `AllPaths` compatibility wrapper: uniform `18,714` elimination via `edgeCost`
(no `EndLevelCoupling`, `F - 7`, or `Room84Early` hypotheses needed). -/
theorem onePlayer_noReset_elim_v1_skeleton
    (Inv : Nes → Prop)
    (hboot : Inv smbBootState) (hstep : ∀ n p, Inv n → Inv (NesMario.step p n))
    (h1p : ∀ n, Inv n → IsOnePlayer n) (hcase : ∀ n p, Inv n → OnePlayerFrameCase n p)
    (pads : List UInt8)
    (hfinish : machineRouteKey (Endgame.run NesMario.step smbBootState pads) = ⟨7, 3, 3⟩)
    (hnoReset : noReset (machineKeyTrace smbBootState pads) = true)
    (hcostV1 : pathCost (machineRouteTrace smbBootState pads) ≤ pads.length)
    (hle : pads.length ≤ 17671) :
    machineRouteTrace smbBootState pads ∈ refSkeletonPaths := by
  have hmem := onePlayer_noReset_mem_routePaths Inv hboot hstep h1p hcase pads hfinish hnoReset
  have hpc : pathCost (machineRouteTrace smbBootState pads) ≤ 17671 := Nat.le_trans hcostV1 hle
  rw [← paths_le_17671_eq_skeleton]
  exact List.mem_filter.mpr ⟨hmem, decide_eq_true hpc⟩

end NesMario.Bounds.SkeletonPaths

/-! ## Axiom Audit -/

#print axioms NesMario.Bounds.SkeletonPaths.romDispatchCert_true
#print axioms NesMario.Bounds.SkeletonPaths.entrCtrl_67_unique_29
#print axioms NesMario.Bounds.SkeletonPaths.timerInit_matches_endLevelCoupling
#print axioms NesMario.Bounds.SkeletonPaths.romLegal_skeleton_eq_reference
#print axioms NesMario.Bounds.SkeletonPaths.romLegal_all_4717_count
#print axioms NesMario.Bounds.SkeletonPaths.romLegal_skeleton_unique
#print axioms NesMario.Bounds.SkeletonPaths.edgeCostV2_reference_le_happylee
#print axioms NesMario.Bounds.SkeletonPaths.ref_v2_with_room42_eq
#print axioms NesMario.Bounds.SkeletonPaths.non_skeleton_valid_paths_v2_ge_21691
#print axioms NesMario.Bounds.SkeletonPaths.non_skeleton_valid_paths_v2_conserv_ge_21688
#print axioms NesMario.Bounds.SkeletonPaths.non_skeleton_valid_paths_v2_noR84_ge_21145
#print axioms NesMario.Bounds.SkeletonPaths.non_skeleton_valid_paths_v2_raw84_ge_20512
#print axioms NesMario.Bounds.SkeletonPaths.non_skeleton_valid_paths_v2_allBricks_ge_21435
#print axioms NesMario.Bounds.SkeletonPaths.non_skeleton_valid_paths_v2_zeroPipe_ge_18198
#print axioms NesMario.Bounds.SkeletonPaths.v2_romLegal_le_17671_eq_reference
#print axioms NesMario.Bounds.SkeletonPaths.romLegal_nonref_v2_ge_21691
#print axioms NesMario.Bounds.SkeletonPaths.oneOne_direct_vs_coin_room
#print axioms NesMario.Bounds.SkeletonPaths.oneOne_direct_gt_coin_happylee
#print axioms NesMario.Bounds.SkeletonPaths.fourTwo_pipe_vine_costs_rom
#print axioms NesMario.Bounds.SkeletonPaths.fourTwo_vine_dominated
#print axioms NesMario.Bounds.SkeletonPaths.smb_boot_routeKey_eq
#print axioms NesMario.Bounds.SkeletonPaths.onePlayer_noReset_mem_routePaths
#print axioms NesMario.Bounds.SkeletonPaths.onePlayer_elim_v2_of_seg
#print axioms NesMario.Bounds.SkeletonPaths.onePlayer_noReset_romLegal_eq_reference_v2
#print axioms NesMario.Bounds.SkeletonPaths.onePlayer_noReset_elim_v1_skeleton
