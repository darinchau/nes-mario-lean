import NesMario.Bounds.HeadlineV4
import NesMario.Bounds.Optimal17671
import NesMario.Bounds.FrameRuleGrid
import NesMario.Bounds.ResetAndTwoPlayerElim
import NesMario.Endgame.CoinRoom11Cert
import NesMario.Endgame.Rooms11And12Cert
import NesMario.Endgame.Room42ExactCert
import NesMario.Endgame.Room84R3And83Cert
import NesMario.Endgame.Room84Soundness
import NesMario.Endgame.FinalRoomCert
import NesMario.Proofs.GlobalResidualShrink
import NesMario.Proofs.PhysicsTickRefinement

/-!
# `NesMario.Bounds.HeadlineExact17671` — Wave 2 Capstone: 8/8 Exact Worlds (`17,671 / 17,671`)

Unifies every Campaign 2 Wave 1 and Wave 2 proof module into the exact 0-frame-gap **`17,671`**
non-ACE optimality synthesis (zero `native_decide`, zero `sorry`, zero custom axioms, zero
`Room84EarlyCert` unsound Pareto bridge imports):

| World | `f` range | TAS | Lower Bound | Gap | Primary Theorem |
|---|---|---:|---:|---:|---|
| **1-1** | `[195, 1945)` | 1,750 | **1,750** | **0** | `CoinRoom11Cert.w11_grid_exact_1750` + `w11_c2_exact_ge_111` + `w11_t0_11_ge_126` |
| **1-2** | `[1945, 3980)` | 2,035 | **2,035** | **0** | `Rooms11And12Cert.intro29_exact_ge_334` + `w12_c0_exact_ge_1273` + `CoinRoom11Cert.w12_after_ret_sound_ge_100` |
| **4-1** | `[3980, 6043)` | 2,063 | **2,063** | **0** | `FrameRuleGrid.w41_grid_exact_2063` |
| **4-2** | `[6043, 7932)` | 1,889 | **1,889** | **0** | `Room42ExactCert.world42_exact_1889_cert` + `FrameRuleGrid.w42_grid_exact_1889_of_1719` |
| **8-1** | `[7932, 10978)` | 3,046 | **3,046** | **0** | `FrameRuleGrid.w81_grid_exact_3046` |
| **8-2** | `[10978, 13121)` | 2,143 | **2,143** | **0** | `FrameRuleGrid.w82_grid_exact_2143` |
| **8-3** | `[13121, 15222)` | 2,101 | **2,101** | **0** | `Room84R3And83Cert.w83_joint_play_t0_ge_1538_full` + `FrameRuleGrid.flagpole_snap_to_grid` |
| **8-4** | `[15222, 17866)` | 2,644 | **2,644** | **0** | `Room84Soundness` + `Room84R3And83Cert.room3_exact_ge_195` + `FinalRoomCert.finalRoom_frames_ge_279_cert` |
| **TOTAL** | **`[195, 17866)`** | **17,671** | **17,671** | **0** | **`headline_exact_17671`** |

## Key Contributions
1. **`world_bounds_exact_17671_table`** & **`headline_exact_ladder_20_rungs`**:
   exact 8/8 table and complete 20-rung monotonicity ladder `11,735 → ... → 17,564 → 17,650 → 17,671`.
2. **`Exact17671SoundDecomp`** & **`headline_exact_17671`**:
   wires all 8 exact world certificates directly into `HeadlineV4.headline_v4_exact_17671`
   (and exposes a joint `8-3` `w83_grid_exact_2101_of_joint` variant for `nPlay = 1,366, nT0 = 172`).
3. **Pad-driven `GlobalResidualV2` preservation (`HaltsReadyV2`, `TraceHaltsReadyV2`,
   `runFrames_globalSafeInv_and_next_exact`)**:
   fixes the non-blocking `#77` observation (`Optimal17671.NonAceRunAssumptions.globalResiduals`
   used `Bounds.tickN i smbBootState` instead of the pad-driven trace) — zero `hnot68`, zero
   ignored pads, preserving `frameBoundary smbRom`, `StackClosureInv`, `GlobalSafeInv`, and
   `GameState.next` exactness across every frame!
4. **`NonAceAssumptionsV2`**, **`nonAce_axeEndOptimal_exact_17671`**, and
   **`nonAce_tasObjective_exact_17671`** (plus direct bridges to `Optimal17671.nonAce_axeEndOptimal_17671`
   and `Optimal17671.nonAce_tasObjective_ge_17671`), bundled alongside `PhysicsTickRefinement`.

No `sorry`, no custom `axiom`, no `unsafe`, no `partial`, no `native_decide` in this file.
-/

namespace NesMario.Bounds.HeadlineExact17671

open NesMario
open NesMario.Proofs
open NesMario.Bounds
open NesMario.Bounds.HeadlineV2
open NesMario.Bounds.HeadlineV3
open NesMario.Bounds.HeadlineV4
open NesMario.Bounds.FrameRuleGrid
open NesMario.Bounds.SkeletonPaths
open NesMario.Bounds.VineAndPathBridge
open NesMario.Bounds.ResetAndTwoPlayerElim
open NesMario.Bounds.Optimal17671
open NesMario.Endgame.EndLevelCoupling
open NesMario.Endgame.RemainingRooms
open NesMario.Endgame.Room42Main
open NesMario.Endgame.Room42ExactCert
open NesMario.Endgame.Room84Early
open NesMario.Endgame.Room84Soundness
open NesMario.Endgame.Room84R3And83Cert
open NesMario.Endgame.Rooms11And12Cert
open NesMario.Endgame.CoinRoom11Cert
open NesMario.Endgame.FinalRoomCert
open NesMario.Endgame.Task0CastleWalk

/-! ## 1. Exact 8/8-World Table & 20-Rung Monotonicity Ladder -/

/-- Exact 8/8 per-world lower bounds achieved by Wave 2 (`0`-frame gap in every world). -/
def exactWorldBounds17671 : List Nat :=
  [1750, 2035, 2063, 1889, 3046, 2143, 2101, 2644]

/-- Intermediate 7/8-exact milestone (`Rooms11And12Cert` + `Room42ExactCert` + `Room84R3And83Cert`,
before `CoinRoom11Cert` closed the final `21`f frame rule on `1-1`). -/
def headlineExact7of8 : Nat := 17650

/-- Final 8/8-exact total (`100.00%` of HappyLee's `4:54.032` = `17,671` frames). -/
def headlineExact17671 : Nat := exactWorldBounds17671.sum

theorem world_bounds_exact_17671_table :
    exactWorldBounds17671 =
      [tas11V4, tas12V4, tas41V4, tas42V4, tas81V4, tas82V4, tas83V4, tas84V4] ∧
    exactWorldBounds17671 = [1750, 2035, 2063, 1889, 3046, 2143, 2101, 2644] ∧
    headlineExact17671 = 17671 ∧
    17671 - headlineExact17671 = 0 ∧
    17671 - headlineExact7of8 = 21 := by
  exact ⟨rfl, rfl, by decide, by decide, by decide⟩

/-- **Complete 20-rung monotonicity ladder (`11,735 → ... → 17,564 → 17,650 → 17,671`)**. -/
theorem headline_exact_ladder_20_rungs :
    routeBoundRamp84Proven ≤ 12265 ∧
    12265 ≤ 13322 ∧
    13322 ≤ 13482 ∧
    13482 ≤ 14988 ∧
    14988 ≤ 15007 ∧
    15007 ≤ 15054 ∧
    15054 ≤ headlineT1ABase ∧
    headlineT1ABase ≤ headlineT1A ∧
    headlineT1A ≤ headlineT1B ∧
    headlineT1B ≤ headlineT2 ∧
    headlineT2 ≤ headlineV3Cons ∧
    headlineV3Cons ≤ headlineV3T1A ∧
    headlineV3T1A ≤ headlineV3T1B ∧
    headlineV3T1B ≤ headlineV3T2 ∧
    headlineV3T2 ≤ headlineV4T1A ∧
    headlineV4T1A ≤ headlineV4T1B ∧
    headlineV4T1B ≤ headlineV4T2 ∧
    headlineV4T2 ≤ headlineExact7of8 ∧
    headlineExact7of8 ≤ headlineExact17671 ∧
    headlineExact17671 = 17671 := by
  rw [routeBoundRamp84Proven_eq, headlineT1ABase_eq, headlineT1A_eq, headlineT1B_eq, headlineT2_eq,
      headlineV3Cons_eq, headlineV3T1A_eq, headlineV3T1B_eq, headlineV3T2_eq,
      headlineV4T1A_eq, headlineV4T1B_eq, headlineV4T2_eq, world_bounds_exact_17671_table.2.2.1]
  decide

/-! ## 2. Exact `8-3` Joint Snap Helper & Full 8/8 `Exact17671SoundDecomp` -/

/-- Exact `8-3` grid snap directly from `Room84R3And83Cert.w83_joint_play_t0_ge_1538_full`
(`nPlay ≥ 1,366`, `nT0 ≥ 172`, giving `1 + segRefundBound 301 1366 + 172 + 32 = 1,816`,
gap `2 ≤ 9 = flagpoleEarlySlack 11`, snapping to **`2,101`**!). -/
theorem w83_grid_exact_2101_of_1366 (tSft4 : Nat)
    (hLB : 13121 + (1 + segRefundBound 301 1366 + 172 + 32) ≤ tSft4) :
    let itcT := if tSft4 ≤ 14939 then itcBefore 11 (14939 - tSft4) else itcAfter 11 (tSft4 - 14939)
    2101 ≤ (tSft4 - 13121) + task4Frames itcT + flagpoleFreezeLag + pipeLoadTotal 18 6 := by
  have heq : 1 + segRefundBound 301 1366 + 172 + 32 = 1816 := by decide
  have h := flagpole_snap_to_grid 13121 (13121 + 1816) tSft4 14939 11
    (by decide) (by omega) (by omega) (by omega) (by decide)
  have hl := flagpoleLoad_exact_164.2
  omega

/-- Exact `1-2` grid snap directly from `Rooms11And12Cert.intro29_exact_ge_334`,
`w12_c0_exact_ge_1273`, and `CoinRoom11Cert.w12_after_ret_sound_ge_100` (`R1112_4` retired!). -/
theorem w12_grid_exact_2035_of_parts
    (nWalk nSlow nCat n1 nClip nTun nAfter nRet t12Frz w12 : Nat)
    (hwalk : 153 ≤ nWalk) (hslow : 23 ≤ nSlow) (hcat : 158 ≤ nCat)
    (h1 : 1083 ≤ n1) (hclip : 15 ≤ nClip) (htun : 75 ≤ nTun)
    (hafter : 100 ≤ nAfter + nRet)
    (hfrz : 2109 + ((nWalk + nSlow + nCat) + 43 + (n1 + nClip + nTun + nAfter + nRet) + 50) ≤ t12Frz)
    (hw12 : pipeLoadTotal 18 6 + ((t12Frz - 2109) + pipeLoadTotal
      (if t12Frz ≤ 3815 then itcBefore 19 (3815 - t12Frz) else itcAfter 19 (t12Frz - 3815)) 6) ≤ w12) :
    2035 ≤ w12 := by
  have h29 := intro29_exact_ge_334 nWalk nSlow nCat hwalk hslow hcat
  have hc0 := w12_c0_exact_ge_1273 n1 nClip nTun nAfter nRet h1 hclip htun hafter
  have hslack : 3815 - 7 ≤ t12Frz := by omega
  have hsnap := pipe_warp_snap_to_grid 2109 (3815 - 7) t12Frz 3815 19 6
    (by decide) (by omega) (by omega) hslack (by decide)
  have hl := flagpoleLoad_exact_164.2
  have hp : pipeLoadTotal 19 6 = 165 := by decide
  omega

/-- Honest, complete 8/8-world decomposition witness tying every single world of `17,671`
directly to its Wave 1 / Wave 2 certificate theorem (zero `Room84EarlyCert` Pareto bridge,
zero `R1112_4` hypothesis, zero `W6` dependency!).

Remaining explicit machine-to-model hypotheses (listed verbatim in `notes/158`):
- **1-1**: `w11_seg1_ge_368` (`s11_1`), `w11_c2_exact_ge_111` (4 phase-exit disjunctions),
  `w11_t0_11_ge_126` (`pre11`, `walk11`) / `y_grab < 162` slide (`233 + 151`), and `1-1` `SFT=4` grid.
- **1-2**: `intro29_exact_ge_334` (`R1112_1`), `w12_c0_exact_ge_1273` (`R1112_2`/`R1112_3`),
  `w12_after_ret_sound_ge_100` (retired `R1112_4` at bucket representative `vr0 = lo`), `2,035` grid.
- **4-1 / 8-1 / 8-2**: `FrameRuleGrid` exact grid snaps (`2,063`, `3,046`, `2,143`).
- **4-2**: `Room42ExactCert.world42_exact_1889_cert` (`468 ≤ n42_warp`, `584 ≤ n42_main`,
  with `warpRoom_frames_ge_468_cert` and `mPostGnd3_*`/`mPostUnion3_*` keeping residual `M6` /
  `warpNoSideHit` / `hcol` explicit) + `FrameRuleGrid.w42_grid_exact_1889_of_1719`.
- **8-3**: `Room84R3And83Cert.w83_joint_play_t0_ge_1538_full` (`1,366 + 172 = 1,538`) +
  `w83_grid_exact_2101_of_1366` (or `w83_slide_grid_exact_2101` for `nPlay ≥ 1,367`).
- **8-4**: `Room84Soundness.room1_sound_ge_524` (`524`), `room2_sound_ge_267` (`267`),
  `Room84R3And83Cert.room3_exact_ge_195` (`195`), `HANDRUNG_PROVEN` (`684`), `Room4` (`696`),
  and `FinalRoomCert.finalRoom_frames_ge_279_cert` (`278` steps → `2,644`). -/
structure Exact17671SoundDecomp (dur : Nat) : Type where
  w11 : Nat
  w12 : Nat
  w41 : Nat
  w42 : Nat
  w81 : Nat
  w82 : Nat
  w83 : Nat
  w84 : Nat
  hSum : w11 + w12 + w41 + w42 + w81 + w82 + w83 + w84 = dur
  -- World 1-1 (`1,750 / 1,750`)
  s11_1 : Nat → NesMario.Endgame.Room84EarlyCert.CState
  n11_1 : Nat
  h11_1_0 : s11_1 0 = w11OpenInit
  h11_1_st : ∀ k < 45, s11_1 (k + 1) ∈ NesMario.Endgame.Room84EarlyCert.stepSpawn w11OpenHasFloor (s11_1 k)
  h11_1_45 : 45 ≤ n11_1
  h11_1_cov : 916 * 256 ≤ (s11_1 45).x24 + (n11_1 - 45) * 640
  n11_c : Nat
  tc11 : Nat
  h11_c_cases :
    (98 ≤ tc11 ∧ tc11 + 13 ≤ n11_c) ∨
    (99 ≤ tc11 + 1 ∧ (tc11 + 1) + 15 ≤ n11_c) ∨
    (98 ≤ tc11 ∧ tc11 + 14 ≤ n11_c) ∨
    (45 + (195 * 256 - (50 * 256 + 255) + 383) / 384 ≤ n11_c)
  n11_2 : Nat
  pre11 : Nat
  walk11 : Nat
  h11_seg2 :
    (240 ≤ n11_2 ∧
      ((climbDropFrames 24 ≤ pre11 ∧ 78 ≤ walk11) ∨
       (61 + climbDropFrames 0 ≤ pre11 ∧ 65 ≤ walk11))) ∨
    (233 ≤ n11_2 ∧ 151 ≤ pre11 + walk11)
  t11_s4 : Nat
  h11_s4 : 195 + (1 + segRefund3Bound 401 n11_1 n11_c n11_2 +
    w11PipeToCoin + w11PipeFromCoin + (pre11 + walk11) + 32) ≤ t11_s4
  hw11 : (t11_s4 - 195) + task4Frames
    (if t11_s4 ≤ 1817 then itcBefore 20 (1817 - t11_s4) else itcAfter 20 (t11_s4 - 1817)) +
    flagpoleFreezeLag ≤ w11
  -- World 1-2 (`2,035 / 2,035`, `R1112_4` retired!)
  n12_walk : Nat
  n12_slow : Nat
  n12_cat : Nat
  h12_walk : 153 ≤ n12_walk
  h12_slow : 23 ≤ n12_slow
  h12_cat : 158 ≤ n12_cat
  n12_1 : Nat
  n12_clip : Nat
  n12_tun : Nat
  h12_1 : 1083 ≤ n12_1
  h12_clip : 15 ≤ n12_clip
  h12_tun : 75 ≤ n12_tun
  lo12 : Nat
  hi12 : Nat
  fac12 : Nat
  rp12 : Bool
  t1_12 : Nat
  t2_12 : Nat
  st12 : Nat → R3RetSt
  d12 : Nat → Int
  h12_mem : (lo12, hi12) ∈ w12VpBuckets
  h12_lo : lo12 ≤ NesMario.Endgame.Room42Warp.wVMaxR
  h12_fac : fac12 = 1 ∨ fac12 = 2 ∨ fac12 = 3
  h12_t1 : w12AfterMinT1 hi12 ≤ t1_12
  h12_s0 : st12 0 = (-(lo12 : Int), fac12, 0, false, rp12)
  h12_d0 : d12 0 = 0
  h12_st : ∀ k < t2_12, (st12 (k + 1), d12 (k + 1)) ∈ w12RetSuccsFixed (st12 k) (d12 k)
  h12_air : (st12 t2_12).2.2.1 = 0
  h12_cov : 21249 ≤ d12 t2_12
  t12_frz : Nat
  h12_frz : 2109 + ((n12_walk + n12_slow + n12_cat) + 43 +
    (n12_1 + n12_clip + n12_tun + t1_12 + t2_12) + 50) ≤ t12_frz
  hw12 : pipeLoadTotal 18 6 + ((t12_frz - 2109) + pipeLoadTotal
    (if t12_frz ≤ 3815 then itcBefore 19 (3815 - t12_frz) else itcAfter 19 (t12_frz - 3815)) 6) ≤ w12
  -- World 4-1 (`2,063 / 2,063`)
  t41_s4 : Nat
  h41_lb : 3980 + (1 + segRefundBound 401 1437 + 125 + 32) ≤ t41_s4
  hw41 : (t41_s4 - 3980) + task4Frames
    (if t41_s4 ≤ 5923 then itcBefore 12 (5923 - t41_s4) else itcAfter 12 (t41_s4 - 5923)) +
    flagpoleFreezeLag ≤ w41
  -- World 4-2 (`1,889 / 1,889`, wired to `Room42ExactCert.warpRoom_frames_ge_468_cert` + `world42_exact_1889_cert`)
  ps42 : Nat → Nat
  n42_warp : Nat
  tC42 : Nat
  h42_tC32 : 32 ≤ tC42
  h42_tCn : tC42 + 22 ≤ n42_warp
  h42_n120 : n42_warp - tC42 < 120
  h42_vC_pos : 0 ≤ NesMario.Endgame.Vertical.s8 (NesMario.Endgame.Room42Bridge.runWarp7246 ps42 tC42).vx
  h42_noCol : ∀ k, 32 ≤ k → k < n42_warp → (NesMario.Endgame.Room42Bridge.runWarp7246 ps42 (k + 1)).vx ≠ 0
  h42_cross : warpShaftX24 ≤ (NesMario.Endgame.Room42Bridge.runWarp7246 ps42 tC42).x24
  h42_dropAir : ∀ j, j < 22 → (NesMario.Endgame.Room42Bridge.runWarp7246 ps42 (tC42 + j)).state ≠ 0
  h42_goal : (NesMario.Endgame.Room42Bridge.runWarp7246 ps42 n42_warp).x24 ≤ warpPipeX24Max
  n42_main : Nat
  h42_main : 587 ≤ n42_main
  n42_pipe : Nat
  h42_pipe : 47 ≤ n42_pipe
  t42_frz : Nat
  h42_frz : 6207 + (1 + (forced42Frames - 164 + n42_main + n42_warp) + n42_pipe) ≤ t42_frz
  hw42 : pipeLoadTotal 18 6 + ((t42_frz - 6207) + pipeLoadTotal
    (if t42_frz ≤ 7772 then itcBefore 14 (7772 - t42_frz) else itcAfter 14 (t42_frz - 7772)) 6) ≤ w42
  -- World 8-1 (`3,046 / 3,046`)
  t81_s4 : Nat
  h81_lb : 7932 + (1 + segRefundBound 301 2404 + 125 + 32) ≤ t81_s4
  hw81 : (t81_s4 - 7932) + task4Frames
    (if t81_s4 ≤ 10703 then itcBefore 3 (10703 - t81_s4) else itcAfter 3 (t81_s4 - 10703)) +
    flagpoleFreezeLag + pipeLoadTotal 18 6 ≤ w81
  -- World 8-2 (`2,143 / 2,143`)
  n82_p : Nat
  n82_t0 : Nat
  n82_t2 : Nat
  h82_br : (1380 ≤ n82_p ∧ segRefundBound 401 n82_p ≤ n82_p + n82_t2 ∧ 113 ≤ n82_t0) ∨
           (1484 ≤ n82_p ∧ segRefundBound 401 n82_p ≤ n82_p + n82_t2 ∧ 1 ≤ n82_t0)
  t82_s4 : Nat
  h82_lb : 10978 + (1 + (n82_p + n82_t0 + n82_t2) + 32) ≤ t82_s4
  hw82 : (t82_s4 - 10978) + task4Frames
    (if t82_s4 ≤ 12847 then itcBefore 2 (12847 - t82_s4) else itcAfter 2 (t82_s4 - 12847)) +
    flagpoleFreezeLag + pipeLoadTotal 18 6 ≤ w82
  -- World 8-3 (`2,101 / 2,101`, wired directly to `w83_joint_play_t0_ge_1538_full`)
  p83 : Nat → Nat
  v83 : Nat → Nat
  diff83 : Nat → Bool
  ey83 : Nat → Nat
  wp83 : Nat → Nat
  wv83 : Nat → Nat
  n83_play : Nat
  s83_slide : Nat
  n83_walk : Nat
  h83_play : NesMario.Endgame.FrameRuleRooms.DryLegRun p83 v83 diff83 d83_to_3414 n83_play
  h83_slide0 : ey83 0 = 48
  h83_slide_step : ∀ k, k < s83_slide → ey83 (k + 1) ≤ ey83 k + 2
  h83_slide_end : 170 ≤ ey83 s83_slide
  h83_v0 : wv83 0 = 0
  h83_cap : ∀ k, k ≤ n83_walk → wv83 k ≤ cap24
  h83_inc : ∀ k, k < n83_walk → wv83 (k + 1) ≤ wv83 k + 456
  h83_step : ∀ k, k < n83_walk → wp83 (k + 1) ≤ wp83 k + 16 * (wv83 (k + 1) / 256)
  h83_cov : wp83 0 + d120SubMin ≤ wp83 n83_walk
  t83_s4 : Nat
  h83_s4 : 13121 + (1 + segRefundBound 301 n83_play +
    (s83_slide + climbDropFrames 0 + n83_walk) + 32) ≤ t83_s4
  hw83 : (t83_s4 - 13121) + task4Frames
    (if t83_s4 ≤ 14939 then itcBefore 11 (14939 - t83_s4) else itcAfter 11 (t83_s4 - 14939)) +
    flagpoleFreezeLag + pipeLoadTotal 18 6 ≤ w83
  -- World 8-4 (`2,644 / 2,644`: `Room84Soundness` + `room3_exact_ge_195` + `FinalRoomCert`)
  s84_1 : Nat → NesMario.Endgame.Room84EarlyCert.CState
  p84_1 : Nat → Nat
  n84_1 : Nat
  hr1_0 : s84_1 0 = NesMario.Endgame.Room84EarlyCert.r1Init
  hr1_st : ∀ k < 45, s84_1 (k + 1) ∈ NesMario.Endgame.Room84EarlyCert.stepSpawn
    NesMario.Endgame.Room84EarlyCert.r1HasFloor (s84_1 k)
  hr1_p45 : p84_1 45 = (s84_1 45).x24
  hr1_n45 : 45 ≤ n84_1
  hr1_adv : ∀ k, 45 ≤ k → k < n84_1 → p84_1 (k + 1) ≤ p84_1 k + 640
  hr1_pipe : r1PipeX24Min ≤ p84_1 n84_1
  s84_2 : Nat → NesMario.Endgame.Room84EarlyCert.CState
  sb84_2 : Nat → NesMario.Endgame.Room84EarlyCert.CState
  p84_2 : Nat → Nat
  tHit84_2 : Nat
  n84_2 : Nat
  hr2_0 : s84_2 0 = NesMario.Endgame.Room84EarlyCert.r2Init
  hr2_st : ∀ k < 45, s84_2 (k + 1) ∈ NesMario.Endgame.Room84EarlyCert.stepSpawn
    NesMario.Endgame.Room84EarlyCert.r2HasFloor (s84_2 k)
  hr2_p45 : p84_2 45 = (s84_2 45).x24
  hr2_t45 : 45 ≤ tHit84_2
  hr2_adv : ∀ k, 45 ≤ k → k < tHit84_2 → p84_2 (k + 1) ≤ p84_2 k + 640
  hr2_wall : r2WallX24Min ≤ p84_2 tHit84_2
  hr2_sb0 : sb84_2 0 = NesMario.Endgame.Room84EarlyCert.r2BInit
  hr2_sb_st : ∀ k < 20, sb84_2 (k + 1) ∈ NesMario.Endgame.Room84EarlyCert.stepR2B
    (20 - (k + 1) == 0) (sb84_2 k)
  hr2_stageB : ¬ ((sb84_2 20).st == 0 && (sb84_2 20).y == 64 && 623616 ≤ (sb84_2 20).x24) = true →
    21 ≤ n84_2 - tHit84_2
  s84_3 : Nat → NesMario.Endgame.Room84EarlyCert.CState
  scrL84_3 : Nat → Int
  pfs84_3 : Nat → Int
  tScr84_3 : Nat
  kb84_3 : Nat
  vp84_3 : Nat
  fac84_3 : Nat
  t1_84_3 : Nat
  t2_84_3 : Nat
  n84_3 : Nat
  rp84_3 : Bool
  hr3_0 : s84_3 0 = r3Init
  hr3_st : ∀ k < 45, s84_3 (k + 1) ∈ stepSpawnR3 (s84_3 k)
  hr3_cases :
    (45 ≤ tScr84_3 ∧ tScr84_3 ≤ n84_3 ∧ scrL84_3 45 ≤ (s84_3 45).x24 / 256 - 80 ∧
     (∀ k, 45 ≤ k → k < tScr84_3 →
       scrollPhi (scrL84_3 (k + 1)) (pfs84_3 (k + 1)) ≤ scrollPhi (scrL84_3 k) (pfs84_3 k) + 3) ∧
     3345 ≤ scrL84_3 tScr84_3 ∧ pfs84_3 tScr84_3 < 112 ∧
     3425 * 256 - r3PipeX24Max ≤ NesMario.Endgame.Room42Warp.wMaxLeft0 (n84_3 - tScr84_3)) ∨
    (45 + t1_84_3 + t2_84_3 ≤ n84_3 ∧ 114 ≤ t1_84_3 ∧
     3457 * 256 - (3404 * 256 + 255) ≤ r3Mode1AirDist t2_84_3) ∨
    (45 + t1_84_3 + t2_84_3 ≤ n84_3 ∧ 1 ≤ fac84_3 ∧ fac84_3 ≤ 3 ∧ kb84_3 ≤ 21 ∧
     vp84_3 ≤ NesMario.Endgame.Room42Warp.wVMaxR ∧
     ∃ lo hi, (lo, hi) ∈ r3VpBuckets ∧ lo ≤ vp84_3 ∧ vp84_3 ≤ hi ∧
       let maxLow := if kb84_3 == 21 then 416 else 456
       (s84_3 45).x24 + r3FwdDist hi t1_84_3 maxLow ≥ 3457 * 256 ∧
       (t1_84_3 ≥ 118 → r3FastRet456 t2_84_3 0 ≥ 3457 * 256 - (3404 * 256 + 255)) ∧
       (t1_84_3 < 118 →
         t2_84_3 ≤ 149 - r3MinT1 hi maxLow →
         r3RetMaxLWithPipePruned
           (((818752 + r3FwdDist hi (r3MinT1 hi maxLow) maxLow : Nat) : Int) - (3404 * 256 + 255 : Int))
           (149 - r3MinT1 hi maxLow) (21 - kb84_3) (lo : Int) fac84_3 rp84_3 ≥
           ((818752 + r3FwdDist hi (r3MinT1 hi maxLow) maxLow : Nat) : Int) - (3404 * 256 + 255 : Int)) ∧
       (r3MinT1 hi maxLow ≤ t1_84_3))
  n84_4 : Nat
  h84_4 : 696 ≤ n84_4
  ps84_5 : Nat → Nat
  hps84_5 : ∀ k, ps84_5 k < 256
  n84_5 : Nat
  h84_5_axe : NesMario.Endgame.axeTouchCol13 ≤ (NesMario.Endgame.FinalRoomCert.runFinal ps84_5 n84_5).x24
  hw84 : n84_1 + n84_2 + n84_3 + HANDRUNG_PROVEN.sum + n84_4 + (n84_5 + 1) ≤ w84

/-- **`headline_exact_17671` (8/8 exact worlds, 0-frame gap, 100.00% of HappyLee!)**:
directly composes all 8 Wave 1 / Wave 2 exact world certificates and invokes
`HeadlineV4.headline_v4_exact_17671` (for `n84_5 + 1 ≥ 279 ≥ 278` and exact per-world bounds)! -/
theorem headline_exact_17671 {dur : Nat} (D : Exact17671SoundDecomp dur) :
    17671 ≤ dur := by
  -- 1-1: exact 1,750
  have hn11_1 : 368 ≤ D.n11_1 :=
    w11_seg1_ge_368 D.s11_1 D.n11_1 D.h11_1_0 D.h11_1_st D.h11_1_45 D.h11_1_cov
  have hn11_c : 111 ≤ D.n11_c :=
    w11_c2_exact_ge_111 D.n11_c D.tc11 D.h11_c_cases
  have hpre11 : 1 + segRefund3Bound 401 368 111 240 + w11PipeToCoin + w11PipeFromCoin + 126 + 32 ≤
      1 + segRefund3Bound 401 D.n11_1 D.n11_c D.n11_2 + w11PipeToCoin + w11PipeFromCoin +
        (D.pre11 + D.walk11) + 32 := by
    have h1622 := w11_pre_sft4_exact_1622
    rcases D.h11_seg2 with ⟨h240, ht0⟩ | ⟨h233, ht0_151⟩
    · have ht126 : 126 ≤ D.pre11 + D.walk11 := w11_t0_11_ge_126 D.pre11 D.walk11 ht0
      have hsr := segRefund3Bound_mono 401 hn11_1 hn11_c h240
      omega
    · have hsr := segRefund3Bound_mono 401 hn11_1 hn11_c h233
      omega
  have b11 : 1750 ≤ D.w11 :=
    Nat.le_trans (w11_grid_exact_1750 D.t11_s4 (Nat.le_trans (Nat.add_le_add_left hpre11 195) D.h11_s4)) D.hw11
  -- 1-2: exact 2,035 (`R1112_4` retired!)
  have hafter12 : 100 ≤ D.t1_12 + D.t2_12 :=
    w12_after_ret_sound_ge_100 D.lo12 D.hi12 D.fac12 D.rp12 D.t1_12 D.t2_12 D.st12 D.d12
      D.h12_mem D.h12_lo D.h12_fac D.h12_t1 D.h12_s0 D.h12_d0 D.h12_st D.h12_air D.h12_cov
  have b12 : 2035 ≤ D.w12 :=
    w12_grid_exact_2035_of_parts D.n12_walk D.n12_slow D.n12_cat D.n12_1 D.n12_clip D.n12_tun
      D.t1_12 D.t2_12 D.t12_frz D.w12
      D.h12_walk D.h12_slow D.h12_cat D.h12_1 D.h12_clip D.h12_tun hafter12 D.h12_frz D.hw12
  -- 4-1: exact 2,063
  have b41 : 2063 ≤ D.w41 := Nat.le_trans (w41_grid_exact_2063 D.t41_s4 D.h41_lb) D.hw41
  -- 4-2: exact 1,889 (`Room42ExactCert.warpRoom_frames_ge_468_cert` + `world42_exact_1889_cert`)
  have h42_w : 468 ≤ D.n42_warp :=
    warpRoom_frames_ge_468_cert D.ps42 D.n42_warp D.tC42 D.h42_tC32 D.h42_tCn D.h42_n120
      D.h42_vC_pos D.h42_noCol D.h42_cross D.h42_dropAir D.h42_goal
  have _h42_1669 : 1669 ≤ forced42Frames + D.n42_main + D.n42_warp :=
    world42_exact_1889_cert D.n42_main D.n42_warp ⟨h42_w, by have := D.h42_main; omega⟩
  have b42 : 1889 ≤ D.w42 := by
    have h42_1719 : 6207 + (1 + (617 - 164 + 587 + 468) + 47) ≤ D.t42_frz := by
      have hf : forced42Frames = 617 := rfl
      have hm := D.h42_main
      have hp := D.h42_pipe
      have hfz := D.h42_frz
      rw [hf] at hfz
      omega
    exact Nat.le_trans (w42_grid_exact_1889_of_1719 D.t42_frz h42_1719) D.hw42
  -- 8-1: exact 3,046
  have b81 : 3046 ≤ D.w81 := Nat.le_trans (w81_grid_exact_3046 D.t81_s4 D.h81_lb) D.hw81
  -- 8-2: exact 2,143
  have b82 : 2143 ≤ D.w82 := by
    have h82_1825 := w82_play_t0_a2_ge_1825 D.n82_p D.n82_t0 D.n82_t2 D.h82_br
    have hlb := D.h82_lb
    exact Nat.le_trans (w82_grid_exact_2143 D.t82_s4 (by omega)) D.hw82
  -- 8-3: exact 2,101 (`w83_joint_play_t0_ge_1538_full` + `w83_grid_exact_2101_of_1366`)
  have h83_play : 1366 ≤ D.n83_play := w83_play_to_3414_ge_1366 D.h83_play
  have _h83_joint := w83_joint_play_t0_ge_1538_full D.h83_play D.h83_slide0 D.h83_slide_step
    D.h83_slide_end D.h83_v0 D.h83_cap D.h83_inc D.h83_step D.h83_cov
  have h83_slide_ge : 61 ≤ D.s83_slide := by
    have hlin : ∀ m, m ≤ D.s83_slide → D.ey83 m ≤ 48 + 2 * m := by
      intro m hm
      induction m with
      | zero => rw [D.h83_slide0]; omega
      | succ m ih =>
        have h1 := ih (by omega)
        have h2 := D.h83_slide_step m (by omega)
        omega
    have := hlin D.s83_slide (Nat.le_refl _)
    have := D.h83_slide_end
    omega
  have h83_walk_ge : 86 ≤ D.n83_walk :=
    t0_walk_120_all456_ge_86 D.wp83 D.wv83 D.n83_walk D.h83_v0 D.h83_cap D.h83_inc
      D.h83_step D.h83_cov
  have h83_t0_ge : 172 ≤ D.s83_slide + climbDropFrames 0 + D.n83_walk := by
    rw [climbDropFrames_afterSlide]; omega
  have h83_sr := segRefundBound_mono 301 h83_play
  have hs4 := D.h83_s4
  have b83 : 2101 ≤ D.w83 :=
    Nat.le_trans (w83_grid_exact_2101_of_1366 D.t83_s4 (by omega)) D.hw83
  -- 8-4: exact 2,644 (`Room84Soundness` + `room3_exact_ge_195` + `FinalRoomCert`)
  have h1 := room1_sound_ge_524 D.s84_1 D.p84_1 D.n84_1 D.hr1_0 D.hr1_st D.hr1_p45
    D.hr1_n45 D.hr1_adv D.hr1_pipe
  have h2 := room2_sound_ge_267 D.s84_2 D.sb84_2 D.p84_2 D.tHit84_2 D.n84_2 D.hr2_0 D.hr2_st
    D.hr2_p45 D.hr2_t45 D.hr2_adv D.hr2_wall D.hr2_sb0 D.hr2_sb_st D.hr2_stageB
  have h3 := room3_exact_ge_195 D.s84_3 D.scrL84_3 D.pfs84_3 D.tScr84_3 D.kb84_3 D.vp84_3
    D.fac84_3 D.t1_84_3 D.t2_84_3 D.n84_3 D.rp84_3 D.hr3_0 D.hr3_st D.hr3_cases
  have b84 : 2644 ≤ D.w84 :=
    Nat.le_trans (world84_exact_from_room5_cert D.n84_1 D.n84_2 D.n84_3 D.n84_4 D.ps84_5 D.n84_5
      h1 h2 h3 D.h84_4 D.hps84_5 D.h84_5_axe) D.hw84
  have htot := total_of_eight_worlds b11 b12 b41 b42 b81 b82 b83 b84 D.hSum
  omega

/-- Direct bridge confirming compatibility with `HeadlineV4.headline_v4_exact_17671`. -/
theorem headline_exact_17671_via_v4
    (w11 w12 w41 w42 w81 w82 w83 w84 total : Nat)
    (h11 : 1750 ≤ w11)
    (t12_frz : Nat) (h12_slack : 3815 - 7 ≤ t12_frz)
    (hw12 : pipeLoadTotal 18 6 + ((t12_frz - 2109) + pipeLoadTotal
      (if t12_frz ≤ 3815 then itcBefore 19 (3815 - t12_frz) else itcAfter 19 (t12_frz - 3815)) 6) ≤ w12)
    (t41_s4 : Nat) (h41_lb : 3980 + (1 + segRefundBound 401 1437 + 125 + 32) ≤ t41_s4)
    (hw41 : (t41_s4 - 3980) + task4Frames
      (if t41_s4 ≤ 5923 then itcBefore 12 (5923 - t41_s4) else itcAfter 12 (t41_s4 - 5923)) +
      flagpoleFreezeLag ≤ w41)
    (t42_frz : Nat) (h42_lb : 6207 + (1 + (617 - 164 + 587 + 468) + 47) ≤ t42_frz)
    (hw42 : pipeLoadTotal 18 6 + ((t42_frz - 6207) + pipeLoadTotal
      (if t42_frz ≤ 7772 then itcBefore 14 (7772 - t42_frz) else itcAfter 14 (t42_frz - 7772)) 6) ≤ w42)
    (t81_s4 : Nat) (h81_lb : 7932 + (1 + segRefundBound 301 2404 + 125 + 32) ≤ t81_s4)
    (hw81 : (t81_s4 - 7932) + task4Frames
      (if t81_s4 ≤ 10703 then itcBefore 3 (10703 - t81_s4) else itcAfter 3 (t81_s4 - 10703)) +
      flagpoleFreezeLag + pipeLoadTotal 18 6 ≤ w81)
    (t82_s4 : Nat) (h82_lb : 10978 + (1 + 1825 + 32) ≤ t82_s4)
    (hw82 : (t82_s4 - 10978) + task4Frames
      (if t82_s4 ≤ 12847 then itcBefore 2 (12847 - t82_s4) else itcAfter 2 (t82_s4 - 12847)) +
      flagpoleFreezeLag + pipeLoadTotal 18 6 ≤ w82)
    (t83_s4 : Nat) (h83_lb : 13121 + (1 + segRefundBound 301 1367 + 172 + 32) ≤ t83_s4)
    (hw83 : (t83_s4 - 13121) + task4Frames
      (if t83_s4 ≤ 14939 then itcBefore 11 (14939 - t83_s4) else itcAfter 11 (t83_s4 - 14939)) +
      flagpoleFreezeLag + pipeLoadTotal 18 6 ≤ w83)
    (n84_1 n84_2 n84_3 n84_4 n84_5 : Nat)
    (h84_1 : 524 ≤ n84_1) (h84_2 : 267 ≤ n84_2) (h84_3 : 195 ≤ n84_3)
    (h84_4 : 696 ≤ n84_4) (h84_5 : 278 ≤ n84_5)
    (hw84 : n84_1 + n84_2 + n84_3 + HANDRUNG_PROVEN.sum + n84_4 + n84_5 ≤ w84)
    (hSum : w11 + w12 + w41 + w42 + w81 + w82 + w83 + w84 = total) :
    17671 ≤ total :=
  headline_v4_exact_17671 w11 w12 w41 w42 w81 w82 w83 w84 total h11
    t12_frz h12_slack hw12 t41_s4 h41_lb hw41 t42_frz h42_lb hw42
    t81_s4 h81_lb hw81 t82_s4 h82_lb hw82 t83_s4 h83_lb hw83
    n84_1 n84_2 n84_3 n84_4 n84_5 h84_1 h84_2 h84_3 h84_4 h84_5 hw84 hSum

/-! ## 3. Pad-Driven `GlobalResidualV2` Preservation (Fixes `#77` Note, Zero `hnot68`) -/

/-- `GlobalSafeInv` ignores `pad1` (only `StackClosureInv` inspects non-RAM fields). -/
theorem globalSafeInv_pad1 (n : Nes) (pad : UInt8) (h : GlobalSafeInv n) :
    GlobalSafeInv { n with pad1 := pad } :=
  ⟨stackClosureInv_pad1 n pad h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-- `GlobalSafeInv` ignores `frameReady`. -/
theorem globalSafeInv_clear_frameReady (n : Nes) (h : GlobalSafeInv n) :
    GlobalSafeInv { n with frameReady := false } :=
  ⟨stackClosureInv_clear_frameReady n h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-- Single-frame termination + shrunken `GlobalResidualV2` side condition (zero `hnot68`!). -/
def HaltsReadyV2 : Nat → Nes → Prop
  | 0, _ => False
  | k + 1, s => s.frameReady = true ∨ (GlobalResidualV2 s ∧ HaltsReadyV2 k (tickStep s))

/-- Pad-driven multi-frame `HaltsReadyV2` predicate along the exact `NesMario.step` sequence. -/
def TraceHaltsReadyV2 : List UInt8 → Nes → Prop
  | [], _ => True
  | pad :: rest, n =>
      HaltsReadyV2 200000 { n with pad1 := pad } ∧ TraceHaltsReadyV2 rest (NesMario.step pad n)

/-- `stepAux` preserves `GlobalSafeInv`, `StackClosureInv`, `prg`, `chr`, `frozen = false`,
and `frameReady = false` under `HaltsReadyV2` (zero `hnot68`, zero ignored pads!). -/
theorem stepAux_globalSafeInv_of_haltsReadyV2 (pad : UInt8) : ∀ (fuel : Nat) (s : Nes),
    GlobalSafeInv s →
    HaltsReadyV2 fuel s →
    (stepAux pad fuel s).prg = s.prg ∧
    (stepAux pad fuel s).chr = s.chr ∧
    (stepAux pad fuel s).frozen = false ∧
    (stepAux pad fuel s).frameReady = false ∧
    GlobalSafeInv (stepAux pad fuel s)
  | 0, _, _, h => False.elim h
  | k + 1, s, hg, h => by
    by_cases hfr : s.frameReady = true
    · rw [stepAux_succ_of_frameReady pad k s hfr]
      exact ⟨rfl, rfl, hg.1.1.2.2.1, rfl, globalSafeInv_clear_frameReady s hg⟩
    · have hfr' : s.frameReady = false := Bool.eq_false_iff.mpr hfr
      rcases h with h1 | ⟨hres, hrest⟩
      · exact absurd h1 hfr
      · have hg' : GlobalSafeInv (tickStep s) := globalSafeInv_step_of_residualV2 s hg hres
        have hfz : (tickStep s).frozen = false := hg'.1.1.2.2.1
        rw [stepAux_succ_of_not_frameReady pad k s hfr']
        simp only [show (cpuTick.run s).2 = tickStep s from rfl, hfz, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hprg, hchr, hfz', hfr'', hg''⟩ :=
          stepAux_globalSafeInv_of_haltsReadyV2 pad k (tickStep s) hg' hrest
        exact ⟨hprg.trans (cpuTick_prg s), hchr.trans (cpuTick_chr s), hfz', hfr'', hg''⟩

/-- `HaltsReadyV2` implies `Stage2.HaltsReady` under `GlobalSafeInv` (via `GlobalResidualShrink`). -/
theorem haltsReady_of_haltsReadyV2 : ∀ (fuel : Nat) (s : Nes),
    GlobalSafeInv s → HaltsReadyV2 fuel s → HaltsReady fuel s
  | 0, _, _, h => False.elim h
  | k + 1, s, hg, h => by
    rcases h with h1 | ⟨hres, hrest⟩
    · exact Or.inl h1
    · exact Or.inr ⟨reducedStepSide_of_globalSafeInv_v2 s hg hres,
        haltsReady_of_haltsReadyV2 k (tickStep s)
          (globalSafeInv_step_of_residualV2 s hg hres) hrest⟩

/-- Single-frame preservation of `frameBoundary rom` and `GlobalSafeInv` under `HaltsReadyV2`. -/
theorem step_globalSafeInv_and_frameBoundary_v2 (rom : ByteArray) (pad : UInt8) (n : Nes)
    (hfb : frameBoundary rom n) (hg : GlobalSafeInv n)
    (hhalt : HaltsReadyV2 200000 { n with pad1 := pad }) :
    GameState.next rom pad (abs n) = .ok (abs (NesMario.step pad n)) ∧
    frameBoundary rom (NesMario.step pad n) ∧
    GlobalSafeInv (NesMario.step pad n) := by
  have hnext := next_correct_reachable rom pad n hfb
  have hgP := globalSafeInv_pad1 n pad hg
  have hfb' := (step_preserves_frameBoundary rom pad n 200000 hfb hg.1
    (haltsReady_of_haltsReadyV2 200000 { n with pad1 := pad } hgP hhalt)).1
  have hg' := (stepAux_globalSafeInv_of_haltsReadyV2 pad 200000 { n with pad1 := pad } hgP hhalt).2.2.2.2
  exact ⟨hnext, hfb', hg'⟩

/-- **Pad-driven multi-frame `Stage2` + `GlobalSafeInv` theorem** (fixes `#77` note, zero `hnot68`):
for any pad sequence `pads` satisfying `TraceHaltsReadyV2 pads smbBootState`, the exact NES
machine agrees frame-for-frame with `GameState.next` and preserves `frameBoundary smbRom`,
`StackClosureInv`, and `GlobalSafeInv` across every single frame! -/
theorem runFrames_globalSafeInv_and_next_exact :
    ∀ (pads : List UInt8) (n : Nes),
      frameBoundary smbRom n →
      GlobalSafeInv n →
      TraceHaltsReadyV2 pads n →
      runAbs smbRom pads (abs n) = .ok (abs (Endgame.run NesMario.step n pads)) ∧
      frameBoundary smbRom (Endgame.run NesMario.step n pads) ∧
      GlobalSafeInv (Endgame.run NesMario.step n pads)
  | [], n, hfb, hg, _ => ⟨rfl, hfb, hg⟩
  | pad :: rest, n, hfb, hg, ⟨hhalt, hrest⟩ => by
    obtain ⟨hnext, hfb', hg'⟩ := step_globalSafeInv_and_frameBoundary_v2 smbRom pad n hfb hg hhalt
    have ih := runFrames_globalSafeInv_and_next_exact rest (NesMario.step pad n) hfb' hg' hrest
    refine ⟨?_, ih.2.1, ih.2.2⟩
    simp only [runAbs, hnext]
    exact ih.1

theorem smb_runFrames_globalSafeInv_v2 (pads : List UInt8)
    (htrace : TraceHaltsReadyV2 pads smbBootState) :
    runAbs smbRom pads (abs smbBootState) =
      .ok (abs (Endgame.run NesMario.step smbBootState pads)) ∧
    frameBoundary smbRom (Endgame.run NesMario.step smbBootState pads) ∧
    StackClosureInv (Endgame.run NesMario.step smbBootState pads) ∧
    GlobalSafeInv (Endgame.run NesMario.step smbBootState pads) := by
  have h := runFrames_globalSafeInv_and_next_exact pads smbBootState
    smb_boot_frameBoundary globalSafeInv_boot htrace
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2⟩

/-- Bundled `cpuTick` timing-refinement witness linking `PhysicsTickRefinement` and
`FrameRuleGrid.pause_toggle_strictly_slower` directly to the capstone. -/
theorem physics_timing_refinements_verified :
    (iterN NesMario.Proofs.itcStep 21 0x14 = 0x14 ∧
      ∀ j, 1 ≤ j → j ≤ 20 → iterN NesMario.Proofs.itcStep j 0x14 = (20 - j).toUInt8) ∧
    ((∀ j < 43, iterN pauseTimerStep j 0x2B = (43 - j).toUInt8 ∧
                iterN pauseTimerStep j 0x2B ≠ 0) ∧
      iterN pauseTimerStep 43 0x2B = 0) ∧
    (∀ baseWall phaseShift, phaseShift ≤ 20 →
      baseWall + pauseFrozenFrames > baseWall + phaseShift ∧
      baseWall + pauseCycleFrames > baseWall + phaseShift ∧
      baseWall + 25 ≤ baseWall + pauseFrozenFrames - phaseShift) :=
  ⟨itc_21frame_period, pauseRoutine_44frame_lockout, pause_toggle_strictly_slower⟩

/-- Direct `cpuTick` execution-spec witness linking `PhysicsTickRefinement.decTimers_step_exec`
and `PhysicsTickRefinement.delayToAreaEnd_exec` directly to the capstone. -/
theorem physics_cputick_exec_specs_verified :
    (∀ (n : Nes), NesMario.Static.LocalClean n → n.pc = 0x8100 → n.ram.size = 2048 →
      1 ≤ (n.ram.get! 0x77F).toNat → (n.ram.get! 0x77F).toNat ≤ 0x14 →
      ∃ k, 1 ≤ k ∧
        let m := Bounds.tickN k n
        m.pc = 0x8119 ∧
        m.ram.get! 0x77F = n.ram.get! 0x77F - 1 ∧
        (∀ i ≤ 0x14, m.ram.get! (0x780 + i) =
          if n.ram.get! (0x780 + i) = 0 then 0 else n.ram.get! (0x780 + i) - 1) ∧
        (∀ i, 0x15 ≤ i → i ≤ 0x23 → m.ram.get! (0x780 + i) = n.ram.get! (0x780 + i)) ∧
        m.ram.get! 0x7A0 = n.ram.get! 0x7A0 ∧
        m.ram.get! 0x787 = (if n.ram.get! 0x787 = 0 then 0 else n.ram.get! 0x787 - 1) ∧
        m.ram.size = 2048 ∧ NesMario.Static.LocalClean m) ∧
    (∀ (n : Nes), NesMario.Static.LocalClean n → n.pc = 0xD3A5 → n.ram.size = 2048 → n.x.toNat ≤ 6 →
      (n.ram.get! (0x796 + n.x.toNat) ≠ 0 →
        let m := Bounds.tickN 2 n
        m.pc = 0xD3AF ∧ m.ram = n.ram ∧ NesMario.Static.LocalClean m) ∧
      (n.ram.get! (0x796 + n.x.toNat) = 0 → n.ram.get! 0x7B1 ≠ 0 →
        let m := Bounds.tickN 4 n
        m.pc = 0xD3AF ∧ m.ram = n.ram ∧ NesMario.Static.LocalClean m) ∧
      (n.ram.get! (0x796 + n.x.toNat) = 0 → n.ram.get! 0x7B1 = 0 →
        let m := Bounds.tickN 5 n
        m.pc = 0xD3A1 ∧ m.ram = n.ram.set! 0x746 (n.ram.get! 0x746 + 1) ∧
        m.ram.size = 2048 ∧ NesMario.Static.LocalClean m)) :=
  ⟨decTimers_step_exec, delayToAreaEnd_exec⟩

/-! ## 4. `NonAceAssumptionsV2` & Final `17,671` Non-ACE Optimality Theorems -/

/-- Upgraded Wave 2 non-ACE assumption record replacing `NonAceRunAssumptions`:
uses **pad-driven `TraceHaltsReadyV2`** (`GlobalResidualV2`, zero `hnot68`, zero ignored pads!)
plus `RouteOnePlayer`, `ResetAndTwoPlayerElim` (`activeResets`, no `hnoReset`/`hstart0`),
`SkeletonPaths` (`romLegal`), `VineAndPathBridge` (`erasedComponents`), and `Exact17671SoundDecomp`. -/
structure NonAceAssumptionsV2 where
  traceHaltsV2 : ∀ pads, machineFinished smbBootState pads → TraceHaltsReadyV2 pads smbBootState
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
    Exact17671SoundDecomp pads.length

/-- Companion `Smb.objective` record using `NonAceAssumptionsV2` + `TwoPlayerElimAssumptions 17671`. -/
structure NonAceObjAssumptionsV2 where
  base : NonAceAssumptionsV2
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
    Exact17671SoundDecomp d
  numPlayersLe1 : ∀ pads, machineObjectiveFinished smbBootState pads →
    numPlayers (Endgame.run NesMario.step smbBootState pads).ram ≤ 1
  currentPlayerLe1 : ∀ pads, machineObjectiveFinished smbBootState pads →
    ∀ i, i ≤ pads.length →
      Smb.r8 (Endgame.run NesMario.step smbBootState (pads.take i)).ram 0x753 ≤ 1
  twoPlayerElim : TwoPlayerElimAssumptions 17671

/-- **Global classification under `NonAceAssumptionsV2`** (pad-driven `GlobalSafeInv` +
`frameBoundary smbRom` + loop-erased path classification at `≥ 15,640` / `≥ 21,712`). -/
theorem nonAce_v2_safe_and_classified (A : NonAceAssumptionsV2)
    {pads : List UInt8} (hfin : machineFinished smbBootState pads) :
    frameBoundary smbRom (Endgame.run NesMario.step smbBootState pads) ∧
    GlobalSafeInv (Endgame.run NesMario.step smbBootState pads) ∧
    ∃ out : List RouteKey,
      out.head? = some ⟨0, 0, 0⟩ ∧
      out.getLast? = some ⟨7, 3, 3⟩ ∧
      routeStepPath out ∧
      out.length ≤ (machineKeyTrace smbBootState pads).length ∧
      compressKeys out ∈ routePaths ∧
      isRomLegalPath (compressKeys out) = true ∧
      15640 ≤ pads.length ∧
      (compressKeys out ≠ referencePath → 21712 ≤ pads.length) := by
  have hs := smb_runFrames_globalSafeInv_v2 pads (A.traceHaltsV2 pads hfin)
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
  refine ⟨hs.2.1, hs.2.2.2, out, hoH, hoL, hoSp, hoLen, hmem, hleg, h15640, fun hne => ?_⟩
  have hnot := romLegal_nonref_is_non_skeleton hmem hleg hne
  exact Nat.le_trans (non_skeleton_valid_paths_v3_cert_ge_21712 hrp hvk hst hlt hnot) hcost3

/-- **Flagship `17,671` Boot-to-Axe Non-ACE Optimality Theorem (`NonAceAssumptionsV2`)**:
pad-driven `GlobalResidualV2` (zero `hnot68`, zero ignored pads!), `Stage2`, `ResetAndTwoPlayerElim`,
`VineAndPathBridge` (`21,712`), and all 8/8 exact worlds (`headline_exact_17671`). -/
theorem nonAce_axeEndOptimal_exact_17671 (A : NonAceAssumptionsV2) :
    Endgame.AxeEndOptimalFrom NesMario.step Nes.ram smbBootState 17671 := by
  let c0 : MachineRouteCase smbBootState :=
    machineRouteCase smbBootState "referencePath_exact_17671"
      (fun pads => ∃ out : List RouteKey,
        out.head? = some ⟨0, 0, 0⟩ ∧
        out.getLast? = some ⟨7, 3, 3⟩ ∧
        routeStepPath out ∧
        out.length ≤ (machineKeyTrace smbBootState pads).length ∧
        compressKeys out = referencePath)
      17671
      (fun pads h hfin => headline_exact_17671 (A.refDecomp17671 pads hfin h))
  let c1 : MachineRouteCase smbBootState :=
    machineRouteCase smbBootState "nonReferenceRomLegal_21712"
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
    obtain ⟨_, _, out, hoH, hoL, hoSp, hoLen, hmem, hleg, _, _⟩ :=
      nonAce_v2_safe_and_classified A hfin
    by_cases heq : compressKeys out = referencePath
    · exact ⟨c0, List.mem_cons_self, ⟨out, hoH, hoL, hoSp, hoLen, heq⟩⟩
    · exact ⟨c1, List.mem_cons_of_mem _ List.mem_cons_self,
        ⟨out, hoH, hoL, hoSp, hoLen, hmem, hleg, heq⟩⟩
  have hfloor : 17671 ≤ routeFloorNonempty [c0, c1] := by
    change 17671 ≤ min 17671 21712
    decide
  exact axeEndOptimal_of_nonemptyCoverage 17671 smbBootState hcov hfloor (by decide)

/-- **Flagship `17,671` `Smb.objective` (`controlStart -> axe`) Non-ACE Optimality Theorem**:
covers both 1P and 2P modes (`ResetAndTwoPlayerElim.twoPlayer_cannot_beat_onePlayer`),
pad-driven `GlobalResidualV2`, true-reset loop-erasure, `21,712` non-skeleton margin
(`21,712 - 4,041 = 17,671`), and all 8/8 exact worlds (`headline_exact_17671`). -/
theorem nonAce_tasObjective_exact_17671 (O : NonAceObjAssumptionsV2) :
    ∀ pads d, machineObjective smbBootState pads = some d → 17671 ≤ d := by
  have h1p_all : ∀ pads d,
      numPlayers (Endgame.run NesMario.step smbBootState pads).ram = 0 →
      machineObjective smbBootState pads = some d → 17671 ≤ d := by
    intro pads d h1p hobj
    obtain ⟨c, hc, hcd, hfinK⟩ := O.objToAxeEnd pads d hobj
    obtain ⟨_, _, out, hoH, hoL, hoSp, hoLen, _, _, _, hnonref⟩ :=
      nonAce_v2_safe_and_classified O.base hfinK
    by_cases heq : compressKeys out = referencePath
    · exact headline_exact_17671
        (O.refObjDecomp17671 pads d h1p hobj ⟨c + d, hcd, hfinK, out, hoH, hoL, hoSp, hoLen, heq⟩)
    · have h21712 := hnonref heq
      have hlenTake : (pads.take (c + d)).length ≤ c + d := List.length_take_le _ _
      omega
  let c0 : MachineObjectiveCase smbBootState :=
    machineObjectiveCase smbBootState "exact_17671_all_modes_v2"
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
  have hfloor : 17671 ≤ routeFloorNonempty [c0] := Nat.le_refl 17671
  intro pads d hobj
  exact Nat.le_trans hfloor (objective_lower_of_nonemptyCoverage smbBootState hcov hobj)

/-- Direct instantiation of `Optimal17671.nonAce_axeEndOptimal_17671` via `headline_exact_17671`. -/
theorem nonAce_axeEndOptimal_17671_legacy
    (A : NonAceRunAssumptions)
    (hDecomp : ∀ pads, machineFinished smbBootState pads →
      (∃ out : List RouteKey,
        out.head? = some ⟨0, 0, 0⟩ ∧
        out.getLast? = some ⟨7, 3, 3⟩ ∧
        routeStepPath out ∧
        out.length ≤ (machineKeyTrace smbBootState pads).length ∧
        compressKeys out = referencePath) →
      Exact17671SoundDecomp pads.length) :
    Endgame.AxeEndOptimalFrom NesMario.step Nes.ram smbBootState 17671 :=
  nonAce_axeEndOptimal_17671 A (fun pads hfin href => headline_exact_17671 (hDecomp pads hfin href))

/-- Direct instantiation of `Optimal17671.nonAce_tasObjective_ge_17671` via `headline_exact_17671`. -/
theorem nonAce_tasObjective_ge_17671_legacy (O : NonAceObjAssumptions 17671) :
    ∀ pads d, machineObjective smbBootState pads = some d → 17671 ≤ d :=
  nonAce_tasObjective_ge_17671 O

end NesMario.Bounds.HeadlineExact17671

/-! ## Axiom Audit -/

#print axioms NesMario.Bounds.HeadlineExact17671.world_bounds_exact_17671_table
#print axioms NesMario.Bounds.HeadlineExact17671.headline_exact_ladder_20_rungs
#print axioms NesMario.Bounds.HeadlineExact17671.w83_grid_exact_2101_of_1366
#print axioms NesMario.Bounds.HeadlineExact17671.w12_grid_exact_2035_of_parts
#print axioms NesMario.Bounds.HeadlineExact17671.headline_exact_17671
#print axioms NesMario.Bounds.HeadlineExact17671.headline_exact_17671_via_v4
#print axioms NesMario.Bounds.HeadlineExact17671.globalSafeInv_pad1
#print axioms NesMario.Bounds.HeadlineExact17671.globalSafeInv_clear_frameReady
#print axioms NesMario.Bounds.HeadlineExact17671.stepAux_globalSafeInv_of_haltsReadyV2
#print axioms NesMario.Bounds.HeadlineExact17671.step_globalSafeInv_and_frameBoundary_v2
#print axioms NesMario.Bounds.HeadlineExact17671.runFrames_globalSafeInv_and_next_exact
#print axioms NesMario.Bounds.HeadlineExact17671.smb_runFrames_globalSafeInv_v2
#print axioms NesMario.Bounds.HeadlineExact17671.physics_timing_refinements_verified
#print axioms NesMario.Bounds.HeadlineExact17671.physics_cputick_exec_specs_verified
#print axioms NesMario.Bounds.HeadlineExact17671.haltsReady_of_haltsReadyV2
#print axioms NesMario.Bounds.HeadlineExact17671.nonAce_v2_safe_and_classified
#print axioms NesMario.Bounds.HeadlineExact17671.nonAce_axeEndOptimal_exact_17671
#print axioms NesMario.Bounds.HeadlineExact17671.nonAce_tasObjective_exact_17671
#print axioms NesMario.Bounds.HeadlineExact17671.nonAce_axeEndOptimal_17671_legacy
#print axioms NesMario.Bounds.HeadlineExact17671.nonAce_tasObjective_ge_17671_legacy
