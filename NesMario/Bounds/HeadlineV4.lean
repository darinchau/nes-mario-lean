import NesMario.Bounds.HeadlineV3
import NesMario.Bounds.FrameRuleGrid
import NesMario.Endgame.Room84Soundness
import NesMario.Endgame.FinalRoomCert

/-!
# `NesMario.Bounds.HeadlineV4` — Grid-Quantized, Unconditional-84 Headline Ladder (Zero `native_decide`)

Upgrades `HeadlineV3` (`17,265 / 17,301 / 17,359 / 17,387`) across the exact disjoint
`17,671`-frame partition (`[195, 17866)` = `1750 + 2035 + 2063 + 1889 + 3046 + 2143 + 2101 + 2644`)
by combining:

1. **`FrameRuleGrid`** 21-frame `IntervalTimerControl` (`$077F`) quantization + tightened
   `Task 0` `AutoControlPlayer` walk (`122/143 → 125/146`, unlocking `+21`f in `1-1` and snapping
   `4-1` to **EXACT `2,063`**!).
2. **`Room84Soundness`** (unconditional zero-Pareto BNB soundness for 8-4 Rooms 1–3, completely
   stripping the `Room84EarlyCert` `xZone`/`paretoSorted` bridge hypotheses!).
3. **`FinalRoomCert`** (`finalRoom_frames_ge_279_cert`: `278` steps on `17588..17866`, giving
   `8-4 = 524 + 170 + 267 + 170 + 193 + 170 + 696 + 174 + 278 = 2,642 / 2,644`, gap **`2`**!).

| World | `f` range | TAS | V3 T2 | V4 T1A | V4 T1B | V4 T2 | Gap (T2) |
|---|---|---:|---:|---:|---:|---:|---:|
| **1-1** | `[195, 1945)` | 1,750 | 1,682 | 1,708 | 1,708 | 1,708 | 42 |
| **1-2** | `[1945, 3980)` | 2,035 | 1,823 | 1,972 | 1,993 | 1,993 | 42 |
| **4-1** | `[3980, 6043)` | 2,063 | 2,190\* | **2,063** | **2,063** | **2,063** | **0** |
| **4-2** | `[6043, 7932)` | 1,889 | 1,727\* | 1,847 | 1,868 | **1,889** | **0** |
| **8-1** | `[7932, 10978)` | 3,046 | 3,016 | **3,046** | **3,046** | **3,046** | **0** |
| **8-2** | `[10978, 13121)` | 2,143 | 2,114 | **2,143** | **2,143** | **2,143** | **0** |
| **8-3** | `[13121, 15222)` | 2,101 | 2,044 | 2,080 | 2,080 | 2,080 | 21 |
| **8-4** | `[15222, 17866)` | 2,644 | 2,791\* | 2,642 | 2,642 | 2,642 | **2** |
| **TOTAL** | **`[195, 17866)`** | **17,671** | **17,387** | **17,501** | **17,543** | **17,564** | **107** |
| **Gap** | — | 0 | 284 | **170** | **128** | **107** | — |

\*In `HeadlineV3`, each world held its own entry load (`1-2: 1944..3813`, `4-1: 3814..6041`,
`4-2: 6042..7770`, `8-4: 15057..17865`); `HeadlineV4` places each load inside `[ot=0 freeze, GES=7)`
so every primary flagpole world starts at `GES = 7` (`ITC = 2`) and ends at `ot = 0` freeze
(`ITC = 18`), while `1-2` and `4-2` carry their flanking loads (`164 + play + 165` and
`164 + play + 160`). Both partitions are strictly disjoint and sum to **`17,671`**.

## Double-Counting Audit
1. **No double-counted loads**: `1-1` (`0` loads), `1-2` (`1-2` `164` + `4-1` `165`), `4-1` (`0`),
   `4-2` (`4-2` `164` + `8-1` `160`), `8-1` (`8-2` `164`), `8-2` (`8-3` `164`), `8-3` (`8-4` `164`),
   `8-4` (`0`). Total loads = `7` (`1-2, 4-1, 4-2, 8-1, 8-2, 8-3, 8-4`), matching `1,145` TAS frames!
2. **4-2 non-load forced frames**: `forced42Frames - 164 = 453` (`334` intro + `43` handoff +
   `75` main→warp + `1` `f=7723`); `164` is counted once as the `4-2` load, and `47` conservative
   exit-pipe frames (`f = 7724..7770`) are added once.
3. **8-4 Room 5**: `FinalRoomCert.finalRoom_frames_ge_279_cert` proves `278 ≤ n` steps
   (`17588..17866 = 278`), with `HANDRUNG_PROVEN.sum = 684` (`170+170+170+174`).
4. **Zero `Room84EarlyCert` Pareto bridge**: `headline_v4_*` imports `Room84Soundness`
   (`room1_sound_ge_524`, `room2_sound_ge_267`, `room3_sound_ge_193_climb`) and `FinalRoomCert`
   directly — never any `xZone`/`paretoSorted` bridge hypothesis!

## Unified Assumption Ledger (Transparently Inherited + `FG1..FG4`)
- **H0 (`AllPaths`)**: Run follows the `(1, 4, 8)` warp skeleton.
- **H1 (`EndLevelCoupling`, `RemainingRooms`, `FrameRuleRooms`, `Room42Warp`, `Room42Main`,
  `Room84Early` `R84_1..R84_5`, `Load`, `EndLevel`, `Handoff`)**: `R84_6` **and** `Room84EarlyCert`
  Pareto hypotheses are completely **STRIPPED** via `Room84Soundness` and `FinalRoomCert`.
- **H2' (`Task0CastleWalk` + `FrameRuleGrid` `T0_1..T0_4`)**: Uses `t0_flagpole_ge_125`,
  `t0_83_flagpole_ge_146`, and `w82_play_t0_a2_ge_1825`.
- **FG1..FG4 (`FrameRuleGrid`)**: ROM-certified `DecTimers`, `PauseRoutine` (`#$2B`),
  `ScreenTimer` (`$889D`), `DelayToAreaEnd` (`$D3A2`), `InitializeArea` (`$8FE4`), `ProcSkid`
  (`$B5B3`), `ot = 0 -> 1` 1-frame lag freeze, `sArm = 6`, and reference `ITC` phases.
- **H3 (`T1B/T2` only)**: `1-2 col 168` clip (`1,257`) and `4-2` low-clip (`1,656`).
- **H4 (`T2` only)**: `4-2` Corridor DP (`M6`: `main ≥ 587`; `W6` is **not even needed** for
  `4-2 = 1,889` exact since `M6 + W468 = 1,719` has gap `10 ≤ 12`!).
- **Zero `native_decide`** in this file.
-/

namespace NesMario.Bounds.HeadlineV4

open NesMario.Bounds
open NesMario.Bounds.HeadlineV2
open NesMario.Bounds.HeadlineV3
open NesMario.Bounds.FrameRuleGrid
open NesMario.Endgame.EndLevelCoupling
open NesMario.Endgame.RemainingRooms
open NesMario.Endgame.Room42Main
open NesMario.Endgame.Room84Soundness
open NesMario.Endgame.FinalRoomCert
open NesMario.Endgame.Task0CastleWalk

/-! ## 1. Per-World Grid-Quantized Lower Bounds (`[195, 17866)`) -/

def tas11V4 : Nat := 1750
def tas12V4 : Nat := 2035
def tas41V4 : Nat := 2063
def tas42V4 : Nat := 1889
def tas81V4 : Nat := 3046
def tas82V4 : Nat := 2143
def tas83V4 : Nat := 2101
def tas84V4 : Nat := 2644

theorem tas_v4_sum :
    tas11V4 + tas12V4 + tas41V4 + tas42V4 + tas81V4 + tas82V4 + tas83V4 + tas84V4 = 17671 := by
  decide

def lb11V4 : Nat := 1708
def lb12V4T1A : Nat := 1972
def lb12V4T1B : Nat := 1993
def lb41V4 : Nat := 2063    -- EXACT (0 slack!)
def lb42V4T1A : Nat := 1847
def lb42V4T1B : Nat := 1868
def lb42V4T2 : Nat := 1889  -- EXACT (0 slack! Even M6 + W468 snaps!)
def lb81V4 : Nat := 3046    -- EXACT (0 slack!)
def lb82V4 : Nat := 2143    -- EXACT (0 slack!)
def lb83V4 : Nat := 2080
def lb84V4Plain : Nat := 2640
def lb84V4 : Nat := 2642    -- Unconditional Room84Soundness + FinalRoomCert (278 steps)

theorem world_bounds_v4_le_tas :
    lb11V4 ≤ tas11V4 ∧ lb12V4T1B ≤ tas12V4 ∧ lb41V4 = tas41V4 ∧ lb42V4T2 = tas42V4 ∧
    lb81V4 = tas81V4 ∧ lb82V4 = tas82V4 ∧ lb83V4 ≤ tas83V4 ∧ lb84V4 ≤ tas84V4 := by
  decide

/-! ## 2. Headline V4 Ladder Constants & Gaps -/

def headlineV4T1A : Nat :=
  lb11V4 + lb12V4T1A + lb41V4 + lb42V4T1A + lb81V4 + lb82V4 + lb83V4 + lb84V4

def headlineV4T1B : Nat :=
  lb11V4 + lb12V4T1B + lb41V4 + lb42V4T1B + lb81V4 + lb82V4 + lb83V4 + lb84V4

def headlineV4T2 : Nat :=
  lb11V4 + lb12V4T1B + lb41V4 + lb42V4T2 + lb81V4 + lb82V4 + lb83V4 + lb84V4

/-- Plain-R3 (`191`) variant of `headlineV4T2`: `17,562`. -/
def headlineV4T2PlainR3 : Nat :=
  lb11V4 + lb12V4T1B + lb41V4 + lb42V4T2 + lb81V4 + lb82V4 + lb83V4 + lb84V4Plain

theorem headlineV4T1A_eq : headlineV4T1A = 17501 := by decide
theorem headlineV4T1B_eq : headlineV4T1B = 17543 := by decide
theorem headlineV4T2_eq : headlineV4T2 = 17564 := by decide
theorem headlineV4T2PlainR3_eq : headlineV4T2PlainR3 = 17562 := by decide

theorem headline_v4_gaps :
    (17671 - headlineV4T1A, 17671 - headlineV4T1B, 17671 - headlineV4T2) = (170, 128, 107) := by
  decide

theorem headline_v4_gap_decomposition :
    17671 - headlineV4T2 =
      (tas11V4 - lb11V4) + (tas12V4 - lb12V4T1B) + (tas83V4 - lb83V4) + (tas84V4 - lb84V4) ∧
    (tas11V4 - lb11V4, tas12V4 - lb12V4T1B, tas83V4 - lb83V4, tas84V4 - lb84V4) =
      (42, 42, 21, 2) := by
  exact ⟨by decide, by decide⟩

theorem headline_v4_deltas_over_v3 :
    headlineV4T1A - headlineV3T1A = 200 ∧
    headlineV4T1B - headlineV3T1B = 184 ∧
    headlineV4T2 - headlineV3T2 = 177 := by
  rw [headlineV4T1A_eq, headlineV4T1B_eq, headlineV4T2_eq,
      headlineV3T1A_eq, headlineV3T1B_eq, headlineV3T2_eq]
  decide

/-- **Complete 18-rung ladder monotonicity (`11,735 → 17,564 ≤ 17,671`)**. -/
theorem headline_v4_ladder_monotone :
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
    headlineV4T2 ≤ 17671 := by
  rw [routeBoundRamp84Proven_eq, headlineT1ABase_eq, headlineT1A_eq, headlineT1B_eq, headlineT2_eq,
      headlineV3Cons_eq, headlineV3T1A_eq, headlineV3T1B_eq, headlineV3T2_eq,
      headlineV4T1A_eq, headlineV4T1B_eq, headlineV4T2_eq]
  decide

/-! ## 3. Unconditional-84 Composition (`Room84Soundness` + `FinalRoomCert`) -/

/-- **`world84_uncond_ge_2642`**: directly composes `Room84Soundness` (`room1_sound_ge_524`,
`room2_sound_ge_267`, `room3_sound_ge_193_climb`), `HANDRUNG_PROVEN` (`684`), `Room4` (`696`),
and `FinalRoomCert.finalRoom_frames_ge_279_cert` (`278` steps on `17588..17866`).
Zero `Room84EarlyCert` Pareto bridge hypotheses! -/
theorem world84_uncond_ge_2642
    (s1 s2 s2b s3 : Nat → NesMario.Endgame.Room84EarlyCert.CState)
    (p1 p2 : Nat → Nat) (n1 tHit2 n2 tPost3 tBwd3 ta3 n3 n4 : Nat)
    (h1_0 : s1 0 = NesMario.Endgame.Room84EarlyCert.r1Init)
    (h1_st : ∀ k < 45, s1 (k + 1) ∈ NesMario.Endgame.Room84EarlyCert.stepSpawn
      NesMario.Endgame.Room84EarlyCert.r1HasFloor (s1 k))
    (h1_p45 : p1 45 = (s1 45).x24) (hn1_45 : 45 ≤ n1)
    (h1_adv : ∀ k, 45 ≤ k → k < n1 → p1 (k + 1) ≤ p1 k + 640)
    (h1_pipe : NesMario.Endgame.Room84Early.r1PipeX24Min ≤ p1 n1)
    (h2_0 : s2 0 = NesMario.Endgame.Room84EarlyCert.r2Init)
    (h2_st : ∀ k < 45, s2 (k + 1) ∈ NesMario.Endgame.Room84EarlyCert.stepSpawn
      NesMario.Endgame.Room84EarlyCert.r2HasFloor (s2 k))
    (h2_p45 : p2 45 = (s2 45).x24) (ht2_45 : 45 ≤ tHit2)
    (h2_adv : ∀ k, 45 ≤ k → k < tHit2 → p2 (k + 1) ≤ p2 k + 640)
    (h2_hit : NesMario.Endgame.Room84Early.r2WallX24Min ≤ p2 tHit2)
    (h2b_0 : s2b 0 = NesMario.Endgame.Room84EarlyCert.r2BInit)
    (h2b_st : ∀ k < 20, s2b (k + 1) ∈ NesMario.Endgame.Room84EarlyCert.stepR2B (20 - (k + 1) == 0) (s2b k))
    (h2b_end : ¬ ((s2b 20).st == 0 && (s2b 20).y == 64 && 623616 ≤ (s2b 20).x24) = true → 21 ≤ n2 - tHit2)
    (h3_cases :
      (172 ≤ n3 ∧ 21 ≤ n3 - 172) ∨
      (s3 0 = NesMario.Endgame.Room84EarlyCert.r3Init ∧
       (∀ k < 45, s3 (k + 1) ∈ NesMario.Endgame.Room84EarlyCert.stepSpawn
         NesMario.Endgame.Room84EarlyCert.r3HasFloor (s3 k)) ∧
       45 + tPost3 + tBwd3 ≤ n3 ∧
       3457 * 256 - (s3 45).x24 ≤ NesMario.Endgame.Room84EarlyCert.post45BrakedDistR
         NesMario.Endgame.Room42Warp.wVMaxR tPost3 ∧
       ta3 + 14 ≤ tBwd3 ∧ 53 * 256 ≤ NesMario.Endgame.Room84Early.distAirWinL ta3 14 tBwd3))
    (h4 : 696 ≤ n4)
    (ps5 : Nat → Nat) (hps5 : ∀ k, ps5 k < 256) (n5 : Nat)
    (h5_axe : NesMario.Endgame.axeTouchCol13 ≤ (runFinal ps5 n5).x24) :
    2642 ≤ n1 + n2 + n3 + HANDRUNG_PROVEN.sum + n4 + n5 := by
  have hn1 := room1_sound_ge_524 s1 p1 n1 h1_0 h1_st h1_p45 hn1_45 h1_adv h1_pipe
  have hn2 := room2_sound_ge_267 s2 s2b p2 tHit2 n2 h2_0 h2_st h2_p45 ht2_45 h2_adv h2_hit h2b_0 h2b_st h2b_end
  have hn3 := room3_sound_ge_193_climb s3 tPost3 tBwd3 ta3 n3 h3_cases
  have hn5_plus := finalRoom_frames_ge_279_cert ps5 hps5 n5 h5_axe
  have hn5 : 278 ≤ n5 := by omega
  have hs := NesMario.Endgame.Room84Early.handrung_proven_sum
  omega

/-- Algebraic convenience wrapper for `8-4` (`2,642 ≤ total`). -/
theorem world84_alg_ge_2642 (n1 n2 n3 n4 n5 : Nat)
    (h1 : 524 ≤ n1) (h2 : 267 ≤ n2) (h3 : 193 ≤ n3)
    (h4 : 696 ≤ n4) (h5 : 278 ≤ n5) :
    2642 ≤ n1 + n2 + n3 + HANDRUNG_PROVEN.sum + n4 + n5 := by
  have hs := NesMario.Endgame.Room84Early.handrung_proven_sum; omega

/-! ## 4. Composed Headline V4 Theorems (`17,501 / 17,543 / 17,564 / Exact 17,671`) -/

/-- **Headline V4 Tier 1A Theorem (`17,501 ≤ total`, gap `170`)**:
Grid-quantized, zero-`W6`, zero-`M6`, zero-`col 168` clip, unconditional-84 (`2,642`). -/
theorem headline_v4_tier1A_ge_17501
    (w11 w12 w41 w42 w81 w82 w83 w84 total : Nat)
    (h11 : 1708 ≤ w11) (h12 : 1972 ≤ w12) (h41 : 2063 ≤ w41) (h42 : 1847 ≤ w42)
    (h81 : 3046 ≤ w81) (h82 : 2143 ≤ w82) (h83 : 2080 ≤ w83) (h84 : 2642 ≤ w84)
    (hSum : w11 + w12 + w41 + w42 + w81 + w82 + w83 + w84 = total) :
    17501 ≤ total := by
  have htot := total_of_eight_worlds h11 h12 h41 h42 h81 h82 h83 h84 hSum
  omega

/-- **Headline V4 Tier 1B Theorem (`17,543 ≤ total`, gap `128`)**. -/
theorem headline_v4_tier1B_ge_17543
    (w11 w12 w41 w42 w81 w82 w83 w84 total : Nat)
    (h11 : 1708 ≤ w11) (h12 : 1993 ≤ w12) (h41 : 2063 ≤ w41) (h42 : 1868 ≤ w42)
    (h81 : 3046 ≤ w81) (h82 : 2143 ≤ w82) (h83 : 2080 ≤ w83) (h84 : 2642 ≤ w84)
    (hSum : w11 + w12 + w41 + w42 + w81 + w82 + w83 + w84 = total) :
    17543 ≤ total := by
  have htot := total_of_eight_worlds h11 h12 h41 h42 h81 h82 h83 h84 hSum
  omega

/-- **Headline V4 Tier 2 Theorem (`17,564 ≤ total`, gap `107`, `99.4%` of HappyLee!)**:
Directly links `FrameRuleGrid`'s exact grid snaps (`1-1 ≥ 1,708`, `4-1 = 2,063`, `4-2 = 1,889`
using only `M6 + W468` — zero `W6` needed! — `8-1 = 3,046`, `8-2 = 2,143`, `8-3 ≥ 2,080`),
`Room42Main` (`main ≥ 587`), `Task0CastleWalk` (`8-2 = 1,825`), and `world84_alg_ge_2642`
(`Room84Soundness` + `FinalRoomCert`). -/
theorem headline_v4_tier2_ge_17564
    (w11 w12 w41 w42 w81 w82 w83 w84 total : Nat)
    (t11_s4 t12_frz t41_s4 t42_frz t81_s4 t82_s4 t83_s4 : Nat)
    (h11_lb : 195 + 1580 ≤ t11_s4)
    (hw11 : (t11_s4 - 195) + task4Frames
      (if t11_s4 ≤ 1817 then itcBefore 20 (1817 - t11_s4) else itcAfter 20 (t11_s4 - 1817)) +
      flagpoleFreezeLag ≤ w11)
    (h12_lb : 2109 + (1 + intro29Bound + w12IntroToUg + 1257 + changeAreaTimerVertical) ≤ t12_frz)
    (hw12 : pipeLoadTotal 18 6 + ((t12_frz - 2109) + pipeLoadTotal
      (if t12_frz ≤ 3815 then itcBefore 19 (3815 - t12_frz) else itcAfter 19 (t12_frz - 3815)) 6) ≤ w12)
    (h41_lb : 3980 + (1 + segRefundBound 401 1437 + 125 + 32) ≤ t41_s4)
    (hw41 : (t41_s4 - 3980) + task4Frames
      (if t41_s4 ≤ 5923 then itcBefore 12 (5923 - t41_s4) else itcAfter 12 (t41_s4 - 5923)) +
      flagpoleFreezeLag ≤ w41)
    (n42_main n42_warp n42_pipe : Nat)
    (h42_m : 587 ≤ n42_main) (h42_w : 468 ≤ n42_warp) (h42_p : 47 ≤ n42_pipe)
    (ht42 : 6207 + (1 + (forced42Frames - 164 + n42_main + n42_warp) + n42_pipe) ≤ t42_frz)
    (hw42 : pipeLoadTotal 18 6 + ((t42_frz - 6207) + pipeLoadTotal
      (if t42_frz ≤ 7772 then itcBefore 14 (7772 - t42_frz) else itcAfter 14 (t42_frz - 7772)) 6) ≤ w42)
    (h81_lb : 7932 + (1 + segRefundBound 301 2404 + 125 + 32) ≤ t81_s4)
    (hw81 : (t81_s4 - 7932) + task4Frames
      (if t81_s4 ≤ 10703 then itcBefore 3 (10703 - t81_s4) else itcAfter 3 (t81_s4 - 10703)) +
      flagpoleFreezeLag + pipeLoadTotal 18 6 ≤ w81)
    (n82_p n82_t0 n82_t2 : Nat)
    (h82_br : (1380 ≤ n82_p ∧ segRefundBound 401 n82_p ≤ n82_p + n82_t2 ∧ 113 ≤ n82_t0) ∨
              (1484 ≤ n82_p ∧ segRefundBound 401 n82_p ≤ n82_p + n82_t2 ∧ 1 ≤ n82_t0))
    (h82_lb : 10978 + (1 + (n82_p + n82_t0 + n82_t2) + 32) ≤ t82_s4)
    (hw82 : (t82_s4 - 10978) + task4Frames
      (if t82_s4 ≤ 12847 then itcBefore 2 (12847 - t82_s4) else itcAfter 2 (t82_s4 - 12847)) +
      flagpoleFreezeLag + pipeLoadTotal 18 6 ≤ w82)
    (h83_lb : 13121 + (1 + segRefundBound 301 1367 + 146 + 32) ≤ t83_s4)
    (hw83 : (t83_s4 - 13121) + task4Frames
      (if t83_s4 ≤ 14939 then itcBefore 11 (14939 - t83_s4) else itcAfter 11 (t83_s4 - 14939)) +
      flagpoleFreezeLag + pipeLoadTotal 18 6 ≤ w83)
    (n84_1 n84_2 n84_3 n84_4 n84_5 : Nat)
    (h84_1 : 524 ≤ n84_1) (h84_2 : 267 ≤ n84_2) (h84_3 : 193 ≤ n84_3)
    (h84_4 : 696 ≤ n84_4) (h84_5 : 278 ≤ n84_5)
    (hw84 : n84_1 + n84_2 + n84_3 + HANDRUNG_PROVEN.sum + n84_4 + n84_5 ≤ w84)
    (hSum : w11 + w12 + w41 + w42 + w81 + w82 + w83 + w84 = total) :
    17564 ≤ total := by
  have b11 : 1708 ≤ w11 := Nat.le_trans (w11_grid_ge_1708 t11_s4 h11_lb) hw11
  have b12 : 1993 ≤ w12 := by
    have h12_lb' : 2109 + 1673 ≤ t12_frz := by
      have heq : 1 + intro29Bound + w12IntroToUg + 1257 + changeAreaTimerVertical = 1673 := by
        unfold intro29Bound w12IntroToUg changeAreaTimerVertical; decide
      exact Nat.le_trans (Nat.le_of_eq (by rw [heq])) h12_lb
    have h12_min := pipe_warp_min_dur_of_lb 2109 (2109 + 1673) t12_frz 3815 19 6
      (by decide) (Nat.le_add_right _ _) (by decide) h12_lb'
    dsimp only at h12_min
    have hl : pipeLoadTotal 18 6 = 164 := flagpoleLoad_exact_164.2
    have hp : pipeLoadTotal 19 6 = 165 := by decide
    have ha : itcAfter 19 6 = 13 := by decide
    rw [hl] at hw12
    rw [hp, ha] at h12_min
    have h12_num : 3815 - 2109 + 165 - 21 * ((3815 - (2109 + 1673) + 13) / 21) = 1829 := by decide
    rw [h12_num] at h12_min
    exact Nat.le_trans (by decide : 1993 ≤ 164 + 1829) (Nat.le_trans (Nat.add_le_add_left h12_min 164) hw12)
  have b41 : 2063 ≤ w41 := Nat.le_trans (w41_grid_exact_2063 t41_s4 h41_lb) hw41
  have b42 : 1889 ≤ w42 := by
    have h42_1719 : 6207 + (1 + (617 - 164 + 587 + 468) + 47) ≤ t42_frz := by
      have hf : forced42Frames = 617 := rfl
      rw [hf] at ht42
      have hinner : 617 - 164 + 587 + 468 ≤ 617 - 164 + n42_main + n42_warp := by
        rw [Nat.add_assoc, Nat.add_assoc]
        exact Nat.add_le_add_left (Nat.add_le_add h42_m h42_w) (617 - 164)
      have hmid : 1 + (617 - 164 + 587 + 468) + 47 ≤ 1 + (617 - 164 + n42_main + n42_warp) + n42_pipe :=
        Nat.add_le_add (Nat.add_le_add_left hinner 1) h42_p
      exact Nat.le_trans (Nat.add_le_add_left hmid 6207) ht42
    exact Nat.le_trans (w42_grid_exact_1889_of_1719 t42_frz h42_1719) hw42
  have b81 : 3046 ≤ w81 := Nat.le_trans (w81_grid_exact_3046 t81_s4 h81_lb) hw81
  have b82 : 2143 ≤ w82 := by
    have h82_1825 := w82_play_t0_a2_ge_1825 n82_p n82_t0 n82_t2 h82_br
    exact Nat.le_trans (w82_grid_exact_2143 t82_s4
      (Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left h82_1825 1) 32) 10978) h82_lb)) hw82
  have b83 : 2080 ≤ w83 := Nat.le_trans (w83_grid_ge_2080 t83_s4 h83_lb) hw83
  have b84 : 2642 ≤ w84 :=
    Nat.le_trans (world84_alg_ge_2642 n84_1 n84_2 n84_3 n84_4 n84_5 h84_1 h84_2 h84_3 h84_4 h84_5) hw84
  have htot := total_of_eight_worlds b11 b12 b41 b42 b81 b82 b83 b84 hSum
  omega

/-- **Parameterized Exact Optimality Theorem (`17,671 ≤ total`, 0-frame gap!)**:
Derives HappyLee's exact `17,671`-frame 4:54.032 TAS total directly from the 4 already-exact
worlds (`4-1 = 2,063`, `4-2 = 1,889`, `8-1 = 3,046`, `8-2 = 2,143`) plus the **4 remaining
open bounds**:
1. `h11`: World `1-1` `SFT = 4` arrival `≥ 1817` (i.e. `w11 ≥ 1,750`, closing `42`f = `2` frame rules).
2. `h12`: World `1-2` play slack `≤ 7` (`t12_frz ≥ 3808`, i.e. `w12 ≥ 2,035`, closing `42`f = `2` frame rules).
3. `h83`: World `8-3` `play + T0 ≥ 1,531` (or `y_grab < 162` slide `T0 ≥ 172` via `w83_slide_grid_exact_2101`, closing `21`f = `1` frame rule).
4. `h84_3`: World `8-4.3` `n84_3 ≥ 195` (closing the final **`2`f**!). -/
theorem headline_v4_exact_17671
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
    17671 ≤ total := by
  have b12 : 2035 ≤ w12 := by
    have h12 := pipe_warp_snap_to_grid 2109 (3815 - 7) t12_frz 3815 19 6
      (by decide) (by omega) (by omega) h12_slack (by decide)
    have hl := flagpoleLoad_exact_164.2
    have hp : pipeLoadTotal 19 6 = 165 := by decide
    omega
  have b41 : 2063 ≤ w41 := Nat.le_trans (w41_grid_exact_2063 t41_s4 h41_lb) hw41
  have b42 : 1889 ≤ w42 := Nat.le_trans (w42_grid_exact_1889_of_1719 t42_frz h42_lb) hw42
  have b81 : 3046 ≤ w81 := Nat.le_trans (w81_grid_exact_3046 t81_s4 h81_lb) hw81
  have b82 : 2143 ≤ w82 := Nat.le_trans (w82_grid_exact_2143 t82_s4 h82_lb) hw82
  have b83 : 2101 ≤ w83 := Nat.le_trans (w83_slide_grid_exact_2101 t83_s4 h83_lb) hw83
  have b84 : 2644 ≤ w84 := by
    have hs := NesMario.Endgame.Room84Early.handrung_proven_sum; omega
  have htot := total_of_eight_worlds h11 b12 b41 b42 b81 b82 b83 b84 hSum
  omega

end NesMario.Bounds.HeadlineV4

/-! ## Axiom Audit -/

#print axioms NesMario.Bounds.HeadlineV4.tas_v4_sum
#print axioms NesMario.Bounds.HeadlineV4.world_bounds_v4_le_tas
#print axioms NesMario.Bounds.HeadlineV4.headlineV4T1A_eq
#print axioms NesMario.Bounds.HeadlineV4.headlineV4T1B_eq
#print axioms NesMario.Bounds.HeadlineV4.headlineV4T2_eq
#print axioms NesMario.Bounds.HeadlineV4.headlineV4T2PlainR3_eq
#print axioms NesMario.Bounds.HeadlineV4.headline_v4_gaps
#print axioms NesMario.Bounds.HeadlineV4.headline_v4_gap_decomposition
#print axioms NesMario.Bounds.HeadlineV4.headline_v4_deltas_over_v3
#print axioms NesMario.Bounds.HeadlineV4.headline_v4_ladder_monotone
#print axioms NesMario.Bounds.HeadlineV4.world84_uncond_ge_2642
#print axioms NesMario.Bounds.HeadlineV4.world84_alg_ge_2642
#print axioms NesMario.Bounds.HeadlineV4.headline_v4_tier1A_ge_17501
#print axioms NesMario.Bounds.HeadlineV4.headline_v4_tier1B_ge_17543
#print axioms NesMario.Bounds.HeadlineV4.headline_v4_tier2_ge_17564
#print axioms NesMario.Bounds.HeadlineV4.headline_v4_exact_17671
