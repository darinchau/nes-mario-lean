import NesMario.Bounds.Load
import NesMario.Bounds.EndLevel
import NesMario.Bounds.Handoff
import NesMario.Endgame.EndLevelCoupling
import NesMario.Endgame.FrameRuleRooms
import NesMario.Endgame.RemainingRooms
import NesMario.Endgame.Room42Main
import NesMario.Endgame.Room84Early

/-!
# `NesMario.Bounds.HeadlineV2` — Unified Headline Lower-Bound Ladder (HappyLee 4:54.032)

Composes every verified room, coupling, transition, and reload bound across the exact
disjoint 17,671-frame partition of HappyLee's 4:54.032 TAS (`f = 195..17865`):

| World | `f` range | TAS | Tier 1A (no T0/clip) | Tier 1A (+ T0/8-2) | Tier 1B (+ clips) | Tier 2 (+ DP) |
|---|---|---:|---:|---:|---:|---:|
| **1-1** | `195..1943` | 1,749 | 1,560 | 1,637 | 1,637 | 1,637 |
| **1-2** | `1944..3813` | 1,870 | 1,791 | 1,791 | 1,823 | 1,823 |
| **4-1** | `3814..6041` | 2,228 | 2,068 | 2,145 | 2,145 | 2,145 |
| **4-2** | `6042..7770` | 1,729 | 1,677 | 1,677 | 1,703 | 1,727 |
| **8-1** | `7771..10812` | 3,042 | 2,894 | 2,971 | 2,971 | 2,971 |
| **8-2** | `10813..12955` | 2,143 | 2,013 | 2,090 | 2,090 | 2,090 |
| **8-3** | `12956..15056` | 2,101 | 1,901 | 1,999 | 1,999 | 1,999 |
| **8-4** | `15057..17865` | 2,809 | 2,770 | 2,770 | 2,770 | 2,782 |
| **TOTAL** | **`195..17865`** | **17,671** | **16,674** | **17,080** | **17,138** | **17,174** |
| **Gap** | — | 0 | **997** | **591** | **533** | **497** |

## Double-Counting Audit (exact disjointness)
1. **World 4-2 load**: `Room42Main.forced42Frames = 617` already includes World 4-2's `163`-frame
   level load (`f = 6043..6205`). Therefore `HeadlineV2` counts `levelLoadFrames = 151` only on the
   **6** other loads (`1-2, 4-1, 8-1, 8-2, 8-3, 8-4`: `6 * 151 = 906`), *never* `7 * 151 = 1057`!
2. **World 4-2 → 8-1 exit pipe**: `forced42Frames = 617` includes `f = 7723` (`tail/commit 2`
   covers `7722..7723`), so `HeadlineV2` adds only **`47`** (not `48`) remaining pipe frames
   (`f = 7724..7770`).
3. **World 8-4 Room 5**: `Room279` counts inclusive `f = 17588..17866 = 279`, whereas
   `f = 15057..17865` ends at `17865` (`17589..17865 = 277`). Therefore `HeadlineV2` uses
   the strictly conservative `R5 = 276` (`Room84Early.world84_tier1_r5_276_ge_2619 = 2,619`,
   Tier 2 `2,631`).
4. **Rung A2 coupling**: Each flagpole level binds `n_play + n_T2` jointly via
   `segRefund3Bound` (`1-1`) or `segRefundBound` (`4-1, 8-1, 8-2, 8-3`).

## Progressive Headline Ladder
- `11,735` — `EightFour.routeBoundRamp84Proven` (gap `5,936`)
- `12,265` — `+ EndLevel.endLevelBound` (`+530`, gap `5,406`)
- `13,322` — `+ Load.loadFramesTotal` (`+1,057`, gap `4,349`)
- `13,482` — `+ EndLevelCoupling.flagRaiseTotal` (`+160`, gap `4,189`)
- `14,988` — `+ EndLevelCoupling.a2GainF16` (`+1,506`, gap `2,683`)
- `15,007` — `+ F-7` flagpole trigger (`+19`, gap `2,664`)
- `15,054` — `+ FrameRuleRooms` `vPot` cold-start (`+47`, gap `2,617`)
- **`16,674`** — **Tier 1A-base**: `+ 1-1 pipes/coin + 1-2 intro/handoff/warp + 4-2 T1 + 8-4 T1` (no T0/8-2 split, gap `997`)
- **`17,080`** — **Tier 1A**: `+ T0 walks (1-1/4-1/8-1/8-3) + 8-2 two-branch split` (gap `591`, **`+2,026`** over `15,054`)
- **`17,138`** — **Tier 1B**: `+ 1-2 col-168 clip + 4-2 low-clip 3-stage` (gap `533`)
- **`17,174`** — **Tier 2**: `+ 4-2 Corridor DP (M6/W6) + 8-4 R84_6 DP` (gap **`497`**, **`+2,120`** over `15,054`!)

## Unified Assumption Ledger
- **H0 (Route skeleton)**: Run follows the HappyLee `(1, 4, 8)` warp skeleton (other 4,701 paths
  in `RouteGraph.routePaths` are ruled out `≥ 18,714 > 17,671` in `NesMario.Bounds.AllPaths`).
- **H1 (ROM & model fidelity)**: `EndLevelCoupling` (`endLevelRomCert`), `RemainingRooms`
  (`remainingRomCert`), `FrameRuleRooms` (`FR1..FR3`), `Room42Warp` (`W1..W5`),
  `Room42Main` (`M1..M5`), `Room84Early` (`R84_1..R84_5`, `R84_7`), `Load`, `EndLevel`, `Handoff`.
- **H2 (Tier 1A — `RR4/RR5` only)**: `1-1, 4-1, 8-1, 8-3` execute `T0` castle walks (`1-1/4-1/8-1`
  have `0` cannons; `8-3`'s rightmost cannon is `2,048 px` left of the pole), and `8-2` takes Branch A
  (castle walk) or Branch B (cannon `3056` Bullet Bill). (`16,674` does *not* depend on `H2`.)
- **H3 (Tier 1B — clip paths only)**: `1-2` takes the `col 168..169` clip (`px = 2676 → 2691`,
  `pfs = 128`) and `4-2` takes the `col 30` low clip (`Room42Main.mainRoom_lowClip_frames_ge_571`).
- **H4 (Tier 2 — corridor DP only)**: `4-2` satisfies `W6` & `M6` (`world42_corridor_ge_1680`),
  and `8-4` satisfies `R84_6` (`R1 = 524, R2 = 267`).
-/

namespace NesMario.Bounds.HeadlineV2

open NesMario.Bounds
open NesMario.Endgame.EndLevelCoupling
open NesMario.Endgame.FrameRuleRooms
open NesMario.Endgame.RemainingRooms
open NesMario.Endgame.Room42Main
open NesMario.Endgame.Room84Early

/-! ## 1. HappyLee TAS World Totals (Exact Disjoint Partition of `f = 195..17865`) -/

def tas11 : Nat := 1749
def tas12 : Nat := 1870
def tas41 : Nat := 2228
def tas42 : Nat := 1729
def tas81 : Nat := 3042
def tas82 : Nat := 2143
def tas83 : Nat := 2101
def tas84 : Nat := 2809

theorem tas_worlds_sum :
    tas11 + tas12 + tas41 + tas42 + tas81 + tas82 + tas83 + tas84 = 17671 := by decide

/-! ## 2. Per-World Lower Bounds (Zero Double-Counting) -/

/-- World 1-1 without `T0` castle walk (`play + A2 + internal pipes + T3 + T4`). -/
def lb11Base : Nat :=
  segRefund3Bound 401 358 84 234 + w11PipeToCoin + w11PipeFromCoin +
  flagRaiseFrames starFlagInitY + 106

/-- World 1-1 with `T0` castle walk (`+77`). -/
def lb11 : Nat := lb11Base + 77

/-- World 1-2 Tier 1 (`load + intro + handoff + ug_T1A + exit pipe`). -/
def lb12T1 : Nat := levelLoadFrames + intro29Bound + w12IntroToUg + 1225 + changeAreaTimerVertical

/-- World 1-2 Tier 1B (`col 168` clip path: `1225 → 1257`). -/
def lb12Clip : Nat := levelLoadFrames + intro29Bound + w12IntroToUg + 1257 + changeAreaTimerVertical

/-- World 4-1 without / with `T0`. -/
def lb41Base : Nat := levelLoadFrames + segRefundBound 401 1437 + flagRaiseFrames starFlagInitY + 106
def lb41 : Nat := lb41Base + 77

/-- World 4-2 (`forced42Frames = 617` already includes the 4-2 load and `f = 7723`; add `47` pipe frames). -/
def lb42T1 : Nat := 1630 + 47
def lb42LowClip : Nat := 1656 + 47
def lb42T2 : Nat := 1680 + 47

/-- World 8-1 without / with `T0`. -/
def lb81Base : Nat := levelLoadFrames + segRefundBound 301 2404 + flagRaiseFrames starFlagInitY + 106
def lb81 : Nat := lb81Base + 77

/-- World 8-2 without `T0`/BB split (`1724`) and with unified two-branch split (`1801`). -/
def lb82Base : Nat := levelLoadFrames + segRefundBound 401 1380 + flagRaiseFrames starFlagInitY + 106
def lb82 : Nat := levelLoadFrames + 1801 + flagRaiseFrames starFlagInitY + 106

/-- World 8-3 without / with `T0` (`98`). -/
def lb83Base : Nat := levelLoadFrames + segRefundBound 301 1367 + flagRaiseFrames starFlagInitY + 106
def lb83 : Nat := lb83Base + 98

/-- World 8-4 (conservative `R5 = 276` inside `f = 15057..17865`). -/
def lb84T1 : Nat := levelLoadFrames + 2619
def lb84T2 : Nat := levelLoadFrames + 2631

theorem world_bounds_table :
    [lb11Base, lb11, lb12T1, lb12Clip, lb41Base, lb41, lb42T1, lb42LowClip, lb42T2] =
      [1560, 1637, 1791, 1823, 2068, 2145, 1677, 1703, 1727] ∧
    [lb81Base, lb81, lb82Base, lb82, lb83Base, lb83, lb84T1, lb84T2] =
      [2894, 2971, 2013, 2090, 1901, 1999, 2770, 2782] := by
  exact ⟨by decide, by decide⟩

/-- Every per-world bound stays strictly below its measured HappyLee world total. -/
theorem world_bounds_le_tas :
    lb11 ≤ tas11 ∧ lb12Clip ≤ tas12 ∧ lb41 ≤ tas41 ∧ lb42T2 ≤ tas42 ∧
    lb81 ≤ tas81 ∧ lb82 ≤ tas82 ∧ lb83 ≤ tas83 ∧ lb84T2 ≤ tas84 := by
  decide

/-! ## 3. Unified Headline Theorem Ladder -/

def headlineT1ABase : Nat :=
  lb11Base + lb12T1 + lb41Base + lb42T1 + lb81Base + lb82Base + lb83Base + lb84T1

def headlineT1A : Nat :=
  lb11 + lb12T1 + lb41 + lb42T1 + lb81 + lb82 + lb83 + lb84T1

def headlineT1B : Nat :=
  lb11 + lb12Clip + lb41 + lb42LowClip + lb81 + lb82 + lb83 + lb84T1

def headlineT2 : Nat :=
  lb11 + lb12Clip + lb41 + lb42T2 + lb81 + lb82 + lb83 + lb84T2

theorem headlineT1ABase_eq : headlineT1ABase = 16674 := by decide
theorem headlineT1A_eq : headlineT1A = 17080 := by decide
theorem headlineT1B_eq : headlineT1B = 17138 := by decide
theorem headlineT2_eq : headlineT2 = 17174 := by decide

theorem headline_gaps :
    (17671 - headlineT1ABase, 17671 - headlineT1A, 17671 - headlineT1B, 17671 - headlineT2) =
      (997, 591, 533, 497) := by decide

theorem headline_upgrades_over_15054 :
    let prev := kOtherVpot + fSumVpot + endLevelBound + loadFramesTotal + flagRaiseTotal
    prev = 15054 ∧
    headlineT1ABase - prev = 1620 ∧
    headlineT1A - prev = 2026 ∧
    headlineT1B - prev = 2084 ∧
    headlineT2 - prev = 2120 := by
  dsimp only
  rw [headline_vpot_a2_task3, headlineT1ABase_eq, headlineT1A_eq, headlineT1B_eq, headlineT2_eq]
  decide

/-- **Complete 10-rung ladder sanity theorem** (from `11,735` up to `17,174 ≤ 17,671`). -/
theorem headline_ladder_monotone :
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
    headlineT2 ≤ 17671 := by
  rw [routeBoundRamp84Proven_eq, headlineT1ABase_eq, headlineT1A_eq, headlineT1B_eq, headlineT2_eq]
  decide

/-! ## 4. Composed Per-Run Lower-Bound Theorems (directly linking upstream modules) -/

/-- Generic 8-world composition theorem (zero overlap: `hSum` witnesses the partition). -/
theorem total_of_eight_worlds
    {w11 w12 w41 w42 w81 w82 w83 w84 total : Nat}
    {b11 b12 b41 b42 b81 b82 b83 b84 : Nat}
    (h11 : b11 ≤ w11) (h12 : b12 ≤ w12) (h41 : b41 ≤ w41) (h42 : b42 ≤ w42)
    (h81 : b81 ≤ w81) (h82 : b82 ≤ w82) (h83 : b83 ≤ w83) (h84 : b84 ≤ w84)
    (hSum : w11 + w12 + w41 + w42 + w81 + w82 + w83 + w84 = total) :
    b11 + b12 + b41 + b42 + b81 + b82 + b83 + b84 ≤ total := by
  omega

/-- **Headline Tier 1A Theorem (`17,080 ≤ total`)**:
Connects the proved module theorems of `Load`, `EndLevel`, `Handoff`, `EndLevelCoupling`,
`FrameRuleRooms`, `RemainingRooms`, `Room42Main` (`1630`), and `Room84Early` (`2619`) directly! -/
theorem headline_tier1A_ge_17080
    (w11 w12 w41 w42 w81 w82 w83 w84 total : Nat)
    (n11_1 n11_c n11_2 n11_p1 n11_p2 n11_t0 n11_t2 n11_t3 n11_t4 : Nat)
    (h11_1 : 358 ≤ n11_1) (h11_c : 84 ≤ n11_c) (h11_2 : 234 ≤ n11_2)
    (h11_p1 : w11PipeToCoin ≤ n11_p1) (h11_p2 : w11PipeFromCoin ≤ n11_p2)
    (h11_a2 : segRefund3Bound 401 n11_1 n11_c n11_2 ≤ n11_1 + n11_c + n11_2 + n11_t2)
    (h11_t0 : 77 ≤ n11_t0) (h11_t3 : flagRaiseFrames starFlagInitY ≤ n11_t3) (h11_t4 : 106 ≤ n11_t4)
    (hw11 : n11_1 + n11_p1 + n11_c + n11_p2 + n11_2 + n11_t0 + n11_t2 + n11_t3 + n11_t4 ≤ w11)
    (h12 : lb12T1 ≤ w12)
    (n41_l n41_p n41_t0 n41_t2 n41_t3 n41_t4 : Nat)
    (h41_l : levelLoadFrames ≤ n41_l) (h41_p : 1437 ≤ n41_p)
    (h41_a2 : segRefundBound 401 n41_p ≤ n41_p + n41_t2)
    (h41_t0 : 77 ≤ n41_t0) (h41_t3 : flagRaiseFrames starFlagInitY ≤ n41_t3) (h41_t4 : 106 ≤ n41_t4)
    (hw41 : n41_l + n41_p + n41_t0 + n41_t2 + n41_t3 + n41_t4 ≤ w41)
    (n42_main n42_warp n42_pipe : Nat)
    (h42_m : 545 ≤ n42_main) (h42_w : 468 ≤ n42_warp) (h42_pipe : 47 ≤ n42_pipe)
    (hw42 : forced42Frames + n42_main + n42_warp + n42_pipe ≤ w42)
    (n81_l n81_p n81_t0 n81_t2 n81_t3 n81_t4 : Nat)
    (h81_l : levelLoadFrames ≤ n81_l) (h81_p : 2404 ≤ n81_p)
    (h81_a2 : segRefundBound 301 n81_p ≤ n81_p + n81_t2)
    (h81_t0 : 77 ≤ n81_t0) (h81_t3 : flagRaiseFrames starFlagInitY ≤ n81_t3) (h81_t4 : 106 ≤ n81_t4)
    (hw81 : n81_l + n81_p + n81_t0 + n81_t2 + n81_t3 + n81_t4 ≤ w81)
    (n82_l n82_p n82_t0 n82_t2 n82_t3 n82_t4 : Nat)
    (h82_l : levelLoadFrames ≤ n82_l)
    (h82_br : (1380 ≤ n82_p ∧ segRefundBound 401 n82_p ≤ n82_p + n82_t2 ∧ 77 ≤ n82_t0) ∨
              (1484 ≤ n82_p ∧ segRefundBound 401 n82_p ≤ n82_p + n82_t2 ∧ 1 ≤ n82_t0))
    (h82_t3 : flagRaiseFrames starFlagInitY ≤ n82_t3) (h82_t4 : 106 ≤ n82_t4)
    (hw82 : n82_l + n82_p + n82_t0 + n82_t2 + n82_t3 + n82_t4 ≤ w82)
    (n83_l n83_p n83_t0 n83_t2 n83_t3 n83_t4 : Nat)
    (h83_l : levelLoadFrames ≤ n83_l) (h83_p : 1367 ≤ n83_p)
    (h83_a2 : segRefundBound 301 n83_p ≤ n83_p + n83_t2)
    (h83_t0 : 98 ≤ n83_t0) (h83_t3 : flagRaiseFrames starFlagInitY ≤ n83_t3) (h83_t4 : 106 ≤ n83_t4)
    (hw83 : n83_l + n83_p + n83_t0 + n83_t2 + n83_t3 + n83_t4 ≤ w83)
    (n84_l n84_1 n84_2 n84_3 n84_4 n84_5 : Nat)
    (h84_l : levelLoadFrames ≤ n84_l)
    (h84_1 : 518 ≤ n84_1) (h84_2 : 261 ≤ n84_2) (h84_3 : 184 ≤ n84_3)
    (h84_4 : 696 ≤ n84_4) (h84_5 : 276 ≤ n84_5)
    (hw84 : n84_l + (n84_1 + n84_2 + n84_3 + HANDRUNG_PROVEN.sum + n84_4 + n84_5) ≤ w84)
    (hSum : w11 + w12 + w41 + w42 + w81 + w82 + w83 + w84 = total) :
    17080 ≤ total := by
  have b11 : lb11 ≤ w11 := by
    have hm := segRefund3Bound_mono 401 h11_1 h11_c h11_2
    unfold lb11 lb11Base; rw [flagRaiseFrames_init] at h11_t3 ⊢; omega
  have b41 : lb41 ≤ w41 := by
    have hm := segRefundBound_mono 401 h41_p
    unfold lb41 lb41Base; rw [flagRaiseFrames_init] at h41_t3 ⊢; omega
  have b42 : lb42T1 ≤ w42 := by
    have h42 := world42_tier1_drop_ge_1630 n42_main n42_warp h42_m h42_w
    unfold lb42T1; omega
  have b81 : lb81 ≤ w81 := by
    have hm := segRefundBound_mono 301 h81_p
    unfold lb81 lb81Base; rw [flagRaiseFrames_init] at h81_t3 ⊢; omega
  have b82 : lb82 ≤ w82 := by
    have h82 := w82_play_t0_a2_ge_1801 n82_p n82_t0 n82_t2 h82_br
    unfold lb82
    have hstep1 : levelLoadFrames + 1801 + flagRaiseFrames starFlagInitY + 106 ≤
        n82_l + (n82_p + n82_t0 + n82_t2) + n82_t3 + n82_t4 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h82_l h82) h82_t3) h82_t4
    have hstep2 : n82_l + (n82_p + n82_t0 + n82_t2) + n82_t3 + n82_t4 =
        n82_l + n82_p + n82_t0 + n82_t2 + n82_t3 + n82_t4 := by
      simp only [Nat.add_assoc]
    exact Nat.le_trans hstep1 (hstep2 ▸ hw82)
  have b83 : lb83 ≤ w83 := by
    have hm := segRefundBound_mono 301 h83_p
    unfold lb83 lb83Base; rw [flagRaiseFrames_init] at h83_t3 ⊢; omega
  have b84 : lb84T1 ≤ w84 := by
    have h84 := world84_tier1_r5_276_ge_2619 n84_1 n84_2 n84_3 n84_4 n84_5 h84_1 h84_2 h84_3 h84_4 h84_5
    have hle := Nat.add_le_add h84_l h84
    have hfin := Nat.le_trans hle hw84
    exact hfin
  have htot := total_of_eight_worlds b11 h12 b41 b42 b81 b82 b83 b84 hSum
  rw [show lb11 + lb12T1 + lb41 + lb42T1 + lb81 + lb82 + lb83 + lb84T1 = headlineT1A from rfl,
      headlineT1A_eq] at htot
  exact htot

/-- **Headline Tier 2 Theorem (`17,174 ≤ total`, gap `497`)**:
Upgrades `1-2` to `col 168` clip (`1257`), `4-2` to Corridor DP (`world42_corridor_ge_1680`),
and `8-4` to `R84_6` DP (`R1 = 524, R2 = 267, R5 = 276 → 2631`). -/
theorem headline_tier2_ge_17174
    (w11 w12 w41 w42 w81 w82 w83 w84 total : Nat)
    (h11 : lb11 ≤ w11) (h12 : lb12Clip ≤ w12) (h41 : lb41 ≤ w41)
    (n42_main n42_warp n42_pipe : Nat)
    (h42_m : 587 ≤ n42_main) (h42_w : 476 ≤ n42_warp) (h42_pipe : 47 ≤ n42_pipe)
    (hw42 : forced42Frames + n42_main + n42_warp + n42_pipe ≤ w42)
    (h81 : lb81 ≤ w81) (h82 : lb82 ≤ w82) (h83 : lb83 ≤ w83)
    (n84_l n84_1 n84_2 n84_3 n84_4 n84_5 : Nat)
    (h84_l : levelLoadFrames ≤ n84_l)
    (h84_1 : 524 ≤ n84_1) (h84_2 : 267 ≤ n84_2) (h84_3 : 184 ≤ n84_3)
    (h84_4 : 696 ≤ n84_4) (h84_5 : 276 ≤ n84_5)
    (hw84 : n84_l + (n84_1 + n84_2 + n84_3 + HANDRUNG_PROVEN.sum + n84_4 + n84_5) ≤ w84)
    (hSum : w11 + w12 + w41 + w42 + w81 + w82 + w83 + w84 = total) :
    17174 ≤ total := by
  have b42 : lb42T2 ≤ w42 := by
    have h42 := world42_corridor_ge_1680 n42_main n42_warp h42_m h42_w
    unfold lb42T2; omega
  have b84 : lb84T2 ≤ w84 := by
    have hs := handrung_proven_sum
    have h84 : 2631 ≤ n84_1 + n84_2 + n84_3 + HANDRUNG_PROVEN.sum + n84_4 + n84_5 := by omega
    have hle := Nat.add_le_add h84_l h84
    rw [show lb84T2 = levelLoadFrames + 2631 from rfl]
    exact Nat.le_trans hle hw84
  have htot := total_of_eight_worlds h11 h12 h41 b42 h81 h82 h83 b84 hSum
  rw [show lb11 + lb12Clip + lb41 + lb42T2 + lb81 + lb82 + lb83 + lb84T2 = headlineT2 from rfl,
      headlineT2_eq] at htot
  exact htot

end NesMario.Bounds.HeadlineV2

/-! ## Axiom Audit -/

#print axioms NesMario.Bounds.HeadlineV2.tas_worlds_sum
#print axioms NesMario.Bounds.HeadlineV2.world_bounds_table
#print axioms NesMario.Bounds.HeadlineV2.world_bounds_le_tas
#print axioms NesMario.Bounds.HeadlineV2.headlineT1ABase_eq
#print axioms NesMario.Bounds.HeadlineV2.headlineT1A_eq
#print axioms NesMario.Bounds.HeadlineV2.headlineT1B_eq
#print axioms NesMario.Bounds.HeadlineV2.headlineT2_eq
#print axioms NesMario.Bounds.HeadlineV2.headline_gaps
#print axioms NesMario.Bounds.HeadlineV2.headline_upgrades_over_15054
#print axioms NesMario.Bounds.HeadlineV2.headline_ladder_monotone
#print axioms NesMario.Bounds.HeadlineV2.headline_tier1A_ge_17080
#print axioms NesMario.Bounds.HeadlineV2.headline_tier2_ge_17174
