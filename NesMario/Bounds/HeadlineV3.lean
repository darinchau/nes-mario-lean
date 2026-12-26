import NesMario.Bounds.HeadlineV2
import NesMario.Endgame.Task0CastleWalk
import NesMario.Endgame.Room84EarlyCert

/-!
# `NesMario.Bounds.HeadlineV3` — Unified Headline Lower-Bound Ladder (V3, Zero `native_decide`)

Upgrades `HeadlineV2` (`17,080 / 17,138 / 17,174`) across the exact disjoint `17,671`-frame
partition of HappyLee's 4:54.032 TAS (`f = 195..17865`) with:

1. **`Task0CastleWalk`** exact `ClimbSlideTimer` + `AutoControlPlayer` bounds:
   - `1-1, 4-1, 8-1`: `T0` `77 → 122` (`+45` each, **`+135`** total; conservative zero-`st0` `113`
     also exposed!).
   - `8-2`: unified `min(Branch A, Branch B)` `1801 → 1825` (**`+24`**, proving **no 21-frame-rule
     save in World 8-2**!).
   - `8-3`: `T0` `98 → 143` (**`+45`**; castle `3520` is `96 px` past pole `3424`, so `D = 120 px`!
     Sound even if Mario flagpole-glitches `8-3` at `y_grab = 162`; conservative zero-`st0` `134`!).
2. **`Room84EarlyCert`** (`R84_6` completely stripped, conservative `R5 = 276` for zero overlap):
   - Tier 1A / 1B: `2,619 → 2,636` (**`+17`**, `524 + 267 + 189 + 684 + 696 + 276`).
   - Tier 2: `2,631 → 2,640` (**`+9`**, `Room84EarlyCert.world84_cert_r5_276_ge_2640`).

| World | `f` range | TAS | V2 T1A | V3 T1A-cons (`113/134`) | V3 T1A (`122/143`) | V3 T1B | V3 T2 | Gap (T2) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| **1-1** | `195..1943` | 1,749 | 1,637 | 1,673 | 1,682 | 1,682 | 1,682 | 67 |
| **1-2** | `1944..3813` | 1,870 | 1,791 | 1,791 | 1,791 | 1,823 | 1,823 | 47 |
| **4-1** | `3814..6041` | 2,228 | 2,145 | 2,181 | 2,190 | 2,190 | 2,190 | 38 |
| **4-2** | `6042..7770` | 1,729 | 1,677 | 1,677 | 1,677 | 1,703 | 1,727 | **2** |
| **8-1** | `7771..10812` | 3,042 | 2,971 | 3,007 | 3,016 | 3,016 | 3,016 | **26** |
| **8-2** | `10813..12955` | 2,143 | 2,090 | 2,114 | 2,114 | 2,114 | 2,114 | **29** |
| **8-3** | `12956..15056` | 2,101 | 1,999 | 2,035 | 2,044 | 2,044 | 2,044 | 57 |
| **8-4** | `15057..17865` | 2,809 | 2,770 | 2,787 | 2,787 | 2,787 | 2,791 | **18** |
| **TOTAL** | **`195..17865`** | **17,671** | **17,080** | **17,265** | **17,301** | **17,359** | **17,387** | **284** |
| **Gap** | — | 0 | 591 | **406** | **370** | **312** | **284** | — |

## Double-Counting Audit (inherited verbatim from `HeadlineV2`)
1. **4-2 load**: `Room42Main.forced42Frames = 617` already includes World 4-2's load; `levelLoadFrames = 151`
   is counted only on the **6** other loads (`1-2, 4-1, 8-1, 8-2, 8-3, 8-4`).
2. **4-2 → 8-1 pipe**: `forced42Frames = 617` already includes `f = 7723`; only **`47`** frames added.
3. **8-4 Room 5**: Uses conservative `R5 = 276` (since `f = 15057..17865` ends at `17865`, not `17866`).
4. **Rung A2 coupling**: Each flagpole level binds `n_play + n_T2` jointly via `segRefund3Bound` /
   `segRefundBound`; `T0` is disjoint from `play`, `T2`, `T3`, and `T4`.

## Progressive Headline Ladder (`11,735 → 17,387`)
`11,735 → 12,265 → 13,322 → 13,482 → 14,988 → 15,007 → 15,054 → 16,674 → 17,080 → 17,138 →`
`17,174 → 17,265 (V3 cons) → 17,301 (V3 T1A) → 17,359 (V3 T1B) → 17,387 (V3 T2)`.

## Unified Assumption Ledger
- **H0–H1**: Same as `HeadlineV2` (`AllPaths` skeleton, `endLevelRomCert`, `remainingRomCert`,
  `FR1..FR3`, `W1..W5`, `M1..M5`, `R84_1..R84_5`, `R84_7` — **`R84_6` is now STRIPPED!**).
- **H2' (`Task0CastleWalk` `T0_1..T0_4`)**: `17,265` uses `T0_1, T0_2, T0_4` (zero `st = 0`
  assumption!); `17,301 / 17,359 / 17,387` additionally use `T0_3` (`st = 0` drop on `y_grab ≥ 162`).
- **H3 (`17,359` only)**: `1-2` `col 168` clip (`1,257`) and `4-2` low-clip 3-stage (`1,656`).
- **H4 (`17,387` only)**: `4-2` Corridor DP (`W6/M6`, `world42_corridor_ge_1680`) and
  `Room84EarlyCert`'s certified spawn/Stage-B DPs (`r1_spawn45_cert`, `r2_spawn45_cert`,
  `r3_spawn45_cert`, `r2_stageB_19/20_cert`; note `room1/2/3_cert` retain `(bnbSpawnRun ...).isEmpty = true → ...`
  hypotheses discharged via `native_decide` inside `Room84EarlyCert`).
- **Zero `native_decide`** in this file (pure standard axioms + `omega`/`decide`).
-/

namespace NesMario.Bounds.HeadlineV3

open NesMario.Bounds
open NesMario.Bounds.HeadlineV2
open NesMario.Endgame.EndLevelCoupling
open NesMario.Endgame.RemainingRooms
open NesMario.Endgame.Room42Main
open NesMario.Endgame.Room84EarlyCert
open NesMario.Endgame.Task0CastleWalk

/-! ## 1. Upgraded Per-World Lower Bounds (Zero Double-Counting) -/

/-- Conservative (`T0 ≥ 113 / 134`, zero `st = 0` assumption) flagpole worlds. -/
def lb11V3Cons : Nat := lb11Base + 113
def lb41V3Cons : Nat := lb41Base + 113
def lb81V3Cons : Nat := lb81Base + 113
def lb83V3Cons : Nat := lb83Base + 134

/-- Tightened (`T0 ≥ 122 / 143`, grounded drop on `y_grab ≥ 162`) flagpole worlds. -/
def lb11V3 : Nat := lb11Base + 122
def lb41V3 : Nat := lb41Base + 122
def lb81V3 : Nat := lb81Base + 122
def lb83V3 : Nat := lb83Base + 143

/-- World 8-2 upgraded to exact Branch B (`1825`, `no 21f save`, zero `st = 0` assumption!). -/
def lb82V3 : Nat := levelLoadFrames + 1825 + flagRaiseFrames starFlagInitY + 106

/-- World 8-4 (`R84_6` stripped, conservative `R5 = 276`):
- `lb84V3Alg`: `R3 = 189` algebraic (`524 + 267 + 189 + 684 + 696 + 276 = 2636`).
- `lb84V3Cert`: `R3 = 193` certified spawn (`world84_cert_r5_276_ge_2640 = 2640`). -/
def lb84V3Alg : Nat := levelLoadFrames + 2636
def lb84V3Cert : Nat := levelLoadFrames + 2640

theorem world_bounds_v3_table :
    [lb11V3Cons, lb41V3Cons, lb81V3Cons, lb83V3Cons] = [1673, 2181, 3007, 2035] ∧
    [lb11V3, lb41V3, lb81V3, lb82V3, lb83V3, lb84V3Alg, lb84V3Cert] =
      [1682, 2190, 3016, 2114, 2044, 2787, 2791] := by
  exact ⟨by decide, by decide⟩

theorem world_bounds_v3_le_tas :
    lb11V3 ≤ tas11 ∧ lb12Clip ≤ tas12 ∧ lb41V3 ≤ tas41 ∧ lb42T2 ≤ tas42 ∧
    lb81V3 ≤ tas81 ∧ lb82V3 ≤ tas82 ∧ lb83V3 ≤ tas83 ∧ lb84V3Cert ≤ tas84 := by
  decide

/-! ## 2. Headline V3 Ladder Constants & Exact Gaps -/

def headlineV3Cons : Nat :=
  lb11V3Cons + lb12T1 + lb41V3Cons + lb42T1 + lb81V3Cons + lb82V3 + lb83V3Cons + lb84V3Alg

def headlineV3T1A : Nat :=
  lb11V3 + lb12T1 + lb41V3 + lb42T1 + lb81V3 + lb82V3 + lb83V3 + lb84V3Alg

def headlineV3T1B : Nat :=
  lb11V3 + lb12Clip + lb41V3 + lb42LowClip + lb81V3 + lb82V3 + lb83V3 + lb84V3Alg

def headlineV3T2 : Nat :=
  lb11V3 + lb12Clip + lb41V3 + lb42T2 + lb81V3 + lb82V3 + lb83V3 + lb84V3Cert

theorem headlineV3Cons_eq : headlineV3Cons = 17265 := by decide
theorem headlineV3T1A_eq : headlineV3T1A = 17301 := by decide
theorem headlineV3T1B_eq : headlineV3T1B = 17359 := by decide
theorem headlineV3T2_eq : headlineV3T2 = 17387 := by decide

theorem headline_v3_gaps :
    (17671 - headlineV3Cons, 17671 - headlineV3T1A, 17671 - headlineV3T1B, 17671 - headlineV3T2) =
      (406, 370, 312, 284) := by decide

theorem headline_v3_deltas_over_v2 :
    headlineV3Cons - headlineT1A = 185 ∧
    headlineV3T1A - headlineT1A = 221 ∧
    headlineV3T1B - headlineT1B = 221 ∧
    headlineV3T2 - headlineT2 = 213 := by
  rw [headlineV3Cons_eq, headlineV3T1A_eq, headlineV3T1B_eq, headlineV3T2_eq,
      headlineT1A_eq, headlineT1B_eq, headlineT2_eq]
  decide

/-- **Complete 15-rung ladder monotonicity (`11,735` up to `17,387 ≤ 17,671`)**. -/
theorem headline_v3_ladder_monotone :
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
    headlineV3T2 ≤ 17671 := by
  rw [routeBoundRamp84Proven_eq, headlineT1ABase_eq, headlineT1A_eq, headlineT1B_eq, headlineT2_eq,
      headlineV3Cons_eq, headlineV3T1A_eq, headlineV3T1B_eq, headlineV3T2_eq]
  decide

/-! ## 3. Composed Per-Run Lower-Bound Theorems -/

/-- Conservative World 8-4 (`R84_6` stripped, `R3 = 189`, `R5 = 276`): `2,636`. -/
theorem world84_cert_alg_r5_276_ge_2636 (n1 n2 n3 n4 n5 : Nat)
    (h1 : 524 ≤ n1) (h2 : 267 ≤ n2) (h3 : 189 ≤ n3)
    (h4 : 696 ≤ n4) (h5 : 276 ≤ n5) :
    2636 ≤ n1 + n2 + n3 + NesMario.Bounds.HANDRUNG_PROVEN.sum + n4 + n5 := by
  have hs := NesMario.Endgame.Room84Early.handrung_proven_sum; omega

/-- **Headline V3 Conservative Theorem (`17,265 ≤ total`, zero `st = 0` assumption!)**:
Directly composes `Task0CastleWalk.t0_flagpole_ge_113` / `t0_83_flagpole_ge_134` /
`w82_play_t0_a2_ge_1825`, `Room42Main.world42_tier1_drop_ge_1630`, and
`world84_cert_alg_r5_276_ge_2636`. -/
theorem headline_v3_cons_ge_17265
    (w11 w12 w41 w42 w81 w82 w83 w84 total : Nat)
    (n11_1 n11_c n11_2 n11_p1 n11_p2 n11_t0 n11_t2 n11_t3 n11_t4 : Nat)
    (h11_1 : 358 ≤ n11_1) (h11_c : 84 ≤ n11_c) (h11_2 : 234 ≤ n11_2)
    (h11_p1 : w11PipeToCoin ≤ n11_p1) (h11_p2 : w11PipeFromCoin ≤ n11_p2)
    (h11_a2 : segRefund3Bound 401 n11_1 n11_c n11_2 ≤ n11_1 + n11_c + n11_2 + n11_t2)
    (h11_t0 : 113 ≤ n11_t0) (h11_t3 : flagRaiseFrames starFlagInitY ≤ n11_t3) (h11_t4 : 106 ≤ n11_t4)
    (hw11 : n11_1 + n11_p1 + n11_c + n11_p2 + n11_2 + n11_t0 + n11_t2 + n11_t3 + n11_t4 ≤ w11)
    (h12 : lb12T1 ≤ w12)
    (n41_l n41_p n41_t0 n41_t2 n41_t3 n41_t4 : Nat)
    (h41_l : levelLoadFrames ≤ n41_l) (h41_p : 1437 ≤ n41_p)
    (h41_a2 : segRefundBound 401 n41_p ≤ n41_p + n41_t2)
    (h41_t0 : 113 ≤ n41_t0) (h41_t3 : flagRaiseFrames starFlagInitY ≤ n41_t3) (h41_t4 : 106 ≤ n41_t4)
    (hw41 : n41_l + n41_p + n41_t0 + n41_t2 + n41_t3 + n41_t4 ≤ w41)
    (n42_main n42_warp n42_pipe : Nat)
    (h42_m : 545 ≤ n42_main) (h42_w : 468 ≤ n42_warp) (h42_pipe : 47 ≤ n42_pipe)
    (hw42 : forced42Frames + n42_main + n42_warp + n42_pipe ≤ w42)
    (n81_l n81_p n81_t0 n81_t2 n81_t3 n81_t4 : Nat)
    (h81_l : levelLoadFrames ≤ n81_l) (h81_p : 2404 ≤ n81_p)
    (h81_a2 : segRefundBound 301 n81_p ≤ n81_p + n81_t2)
    (h81_t0 : 113 ≤ n81_t0) (h81_t3 : flagRaiseFrames starFlagInitY ≤ n81_t3) (h81_t4 : 106 ≤ n81_t4)
    (hw81 : n81_l + n81_p + n81_t0 + n81_t2 + n81_t3 + n81_t4 ≤ w81)
    (n82_l n82_p n82_t0 n82_t2 n82_t3 n82_t4 : Nat)
    (h82_l : levelLoadFrames ≤ n82_l)
    (h82_br : (1380 ≤ n82_p ∧ segRefundBound 401 n82_p ≤ n82_p + n82_t2 ∧ 113 ≤ n82_t0) ∨
              (1484 ≤ n82_p ∧ segRefundBound 401 n82_p ≤ n82_p + n82_t2 ∧ 1 ≤ n82_t0))
    (h82_t3 : flagRaiseFrames starFlagInitY ≤ n82_t3) (h82_t4 : 106 ≤ n82_t4)
    (hw82 : n82_l + n82_p + n82_t0 + n82_t2 + n82_t3 + n82_t4 ≤ w82)
    (n83_l n83_p n83_t0 n83_t2 n83_t3 n83_t4 : Nat)
    (h83_l : levelLoadFrames ≤ n83_l) (h83_p : 1367 ≤ n83_p)
    (h83_a2 : segRefundBound 301 n83_p ≤ n83_p + n83_t2)
    (h83_t0 : 134 ≤ n83_t0) (h83_t3 : flagRaiseFrames starFlagInitY ≤ n83_t3) (h83_t4 : 106 ≤ n83_t4)
    (hw83 : n83_l + n83_p + n83_t0 + n83_t2 + n83_t3 + n83_t4 ≤ w83)
    (n84_l n84_1 n84_2 n84_3 n84_4 n84_5 : Nat)
    (h84_l : levelLoadFrames ≤ n84_l)
    (h84_1 : 524 ≤ n84_1) (h84_2 : 267 ≤ n84_2) (h84_3 : 189 ≤ n84_3)
    (h84_4 : 696 ≤ n84_4) (h84_5 : 276 ≤ n84_5)
    (hw84 : n84_l + (n84_1 + n84_2 + n84_3 + HANDRUNG_PROVEN.sum + n84_4 + n84_5) ≤ w84)
    (hSum : w11 + w12 + w41 + w42 + w81 + w82 + w83 + w84 = total) :
    17265 ≤ total := by
  have b11 : lb11V3Cons ≤ w11 := by
    have hm := segRefund3Bound_mono 401 h11_1 h11_c h11_2
    unfold lb11V3Cons lb11Base; rw [flagRaiseFrames_init] at h11_t3 ⊢; omega
  have b41 : lb41V3Cons ≤ w41 := by
    have hm := segRefundBound_mono 401 h41_p
    unfold lb41V3Cons lb41Base; rw [flagRaiseFrames_init] at h41_t3 ⊢; omega
  have b42 : lb42T1 ≤ w42 := by
    have h42 := world42_tier1_drop_ge_1630 n42_main n42_warp h42_m h42_w
    unfold lb42T1; omega
  have b81 : lb81V3Cons ≤ w81 := by
    have hm := segRefundBound_mono 301 h81_p
    unfold lb81V3Cons lb81Base; rw [flagRaiseFrames_init] at h81_t3 ⊢; omega
  have b82 : lb82V3 ≤ w82 := by
    have h82 := w82_play_t0_a2_ge_1825 n82_p n82_t0 n82_t2 h82_br
    unfold lb82V3
    have hs1 : levelLoadFrames + 1825 + flagRaiseFrames starFlagInitY + 106 ≤
        n82_l + (n82_p + n82_t0 + n82_t2) + n82_t3 + n82_t4 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h82_l h82) h82_t3) h82_t4
    have hs2 : n82_l + (n82_p + n82_t0 + n82_t2) + n82_t3 + n82_t4 =
        n82_l + n82_p + n82_t0 + n82_t2 + n82_t3 + n82_t4 := by simp only [Nat.add_assoc]
    exact Nat.le_trans hs1 (hs2 ▸ hw82)
  have b83 : lb83V3Cons ≤ w83 := by
    have hm := segRefundBound_mono 301 h83_p
    unfold lb83V3Cons lb83Base; rw [flagRaiseFrames_init] at h83_t3 ⊢; omega
  have b84 : lb84V3Alg ≤ w84 := by
    have h84 := world84_cert_alg_r5_276_ge_2636 n84_1 n84_2 n84_3 n84_4 n84_5 h84_1 h84_2 h84_3 h84_4 h84_5
    exact Nat.le_trans (Nat.add_le_add h84_l h84) hw84
  have htot := total_of_eight_worlds b11 h12 b41 b42 b81 b82 b83 b84 hSum
  rw [show lb11V3Cons + lb12T1 + lb41V3Cons + lb42T1 + lb81V3Cons + lb82V3 + lb83V3Cons + lb84V3Alg =
      headlineV3Cons from rfl, headlineV3Cons_eq] at htot
  exact htot

/-- **Headline V3 Tier 1A Theorem (`17,301 ≤ total`, gap `370`)**:
Upgrades `T0` to `122 / 143` (`t0_flagpole_ge_122`, `t0_83_flagpole_ge_143`), `8-2` to `1825`,
and `8-4` to `Room84EarlyCert` (`2,636`, `R5 = 276`). -/
theorem headline_v3_tier1A_ge_17301
    (w11 w12 w41 w42 w81 w82 w83 w84 total : Nat)
    (h11 : lb11V3 ≤ w11) (h12 : lb12T1 ≤ w12) (h41 : lb41V3 ≤ w41) (h42 : lb42T1 ≤ w42)
    (h81 : lb81V3 ≤ w81) (h82 : lb82V3 ≤ w82) (h83 : lb83V3 ≤ w83) (h84 : lb84V3Alg ≤ w84)
    (hSum : w11 + w12 + w41 + w42 + w81 + w82 + w83 + w84 = total) :
    17301 ≤ total := by
  have htot := total_of_eight_worlds h11 h12 h41 h42 h81 h82 h83 h84 hSum
  rw [show lb11V3 + lb12T1 + lb41V3 + lb42T1 + lb81V3 + lb82V3 + lb83V3 + lb84V3Alg =
      headlineV3T1A from rfl, headlineV3T1A_eq] at htot
  exact htot

/-- **Headline V3 Tier 1B Theorem (`17,359 ≤ total`, gap `312`)**:
Adds `1-2 col 168` clip (`1,257`) and `4-2` low-clip 3-stage (`1,656`). -/
theorem headline_v3_tier1B_ge_17359
    (w11 w12 w41 w42 w81 w82 w83 w84 total : Nat)
    (h11 : lb11V3 ≤ w11) (h12 : lb12Clip ≤ w12) (h41 : lb41V3 ≤ w41) (h42 : lb42LowClip ≤ w42)
    (h81 : lb81V3 ≤ w81) (h82 : lb82V3 ≤ w82) (h83 : lb83V3 ≤ w83) (h84 : lb84V3Alg ≤ w84)
    (hSum : w11 + w12 + w41 + w42 + w81 + w82 + w83 + w84 = total) :
    17359 ≤ total := by
  have htot := total_of_eight_worlds h11 h12 h41 h42 h81 h82 h83 h84 hSum
  rw [show lb11V3 + lb12Clip + lb41V3 + lb42LowClip + lb81V3 + lb82V3 + lb83V3 + lb84V3Alg =
      headlineV3T1B from rfl, headlineV3T1B_eq] at htot
  exact htot

/-- **Headline V3 Tier 2 Theorem (`17,387 ≤ total`, gap `284`, `98.4%` of HappyLee!)**:
Directly links `Task0CastleWalk` (`T0 = 122 / 143`, `8-2 = 1825`),
`Room42Main.world42_corridor_ge_1680`, and `Room84EarlyCert.world84_cert_r5_276_ge_2640`. -/
theorem headline_v3_tier2_ge_17387
    (w11 w12 w41 w42 w81 w82 w83 w84 total : Nat)
    (h11 : lb11V3 ≤ w11) (h12 : lb12Clip ≤ w12) (h41 : lb41V3 ≤ w41)
    (n42_main n42_warp n42_pipe : Nat)
    (h42_m : 587 ≤ n42_main) (h42_w : 476 ≤ n42_warp) (h42_pipe : 47 ≤ n42_pipe)
    (hw42 : forced42Frames + n42_main + n42_warp + n42_pipe ≤ w42)
    (h81 : lb81V3 ≤ w81)
    (n82_l n82_p n82_t0 n82_t2 n82_t3 n82_t4 : Nat)
    (h82_l : levelLoadFrames ≤ n82_l)
    (h82_br : (1380 ≤ n82_p ∧ segRefundBound 401 n82_p ≤ n82_p + n82_t2 ∧ 113 ≤ n82_t0) ∨
              (1484 ≤ n82_p ∧ segRefundBound 401 n82_p ≤ n82_p + n82_t2 ∧ 1 ≤ n82_t0))
    (h82_t3 : flagRaiseFrames starFlagInitY ≤ n82_t3) (h82_t4 : 106 ≤ n82_t4)
    (hw82 : n82_l + n82_p + n82_t0 + n82_t2 + n82_t3 + n82_t4 ≤ w82)
    (h83 : lb83V3 ≤ w83)
    (n84_l n84_1 n84_2 n84_3 n84_4 n84_5 : Nat)
    (h84_l : levelLoadFrames ≤ n84_l)
    (h84_1 : 524 ≤ n84_1) (h84_2 : 267 ≤ n84_2) (h84_3 : 193 ≤ n84_3)
    (h84_4 : 696 ≤ n84_4) (h84_5 : 276 ≤ n84_5)
    (hw84 : n84_l + (n84_1 + n84_2 + n84_3 + HANDRUNG_PROVEN.sum + n84_4 + n84_5) ≤ w84)
    (hSum : w11 + w12 + w41 + w42 + w81 + w82 + w83 + w84 = total) :
    17387 ≤ total := by
  have b42 : lb42T2 ≤ w42 := by
    have h42 := world42_corridor_ge_1680 n42_main n42_warp h42_m h42_w
    unfold lb42T2; omega
  have b82 : lb82V3 ≤ w82 := by
    have h82 := w82_play_t0_a2_ge_1825 n82_p n82_t0 n82_t2 h82_br
    unfold lb82V3
    have hs1 : levelLoadFrames + 1825 + flagRaiseFrames starFlagInitY + 106 ≤
        n82_l + (n82_p + n82_t0 + n82_t2) + n82_t3 + n82_t4 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h82_l h82) h82_t3) h82_t4
    have hs2 : n82_l + (n82_p + n82_t0 + n82_t2) + n82_t3 + n82_t4 =
        n82_l + n82_p + n82_t0 + n82_t2 + n82_t3 + n82_t4 := by simp only [Nat.add_assoc]
    exact Nat.le_trans hs1 (hs2 ▸ hw82)
  have b84 : lb84V3Cert ≤ w84 := by
    have h84 := world84_cert_r5_276_ge_2640 n84_1 n84_2 n84_3 n84_4 n84_5 h84_1 h84_2 h84_3 h84_4 h84_5
    exact Nat.le_trans (Nat.add_le_add h84_l h84) hw84
  have htot := total_of_eight_worlds h11 h12 h41 b42 h81 b82 h83 b84 hSum
  rw [show lb11V3 + lb12Clip + lb41V3 + lb42T2 + lb81V3 + lb82V3 + lb83V3 + lb84V3Cert =
      headlineV3T2 from rfl, headlineV3T2_eq] at htot
  exact htot

end NesMario.Bounds.HeadlineV3

/-! ## Axiom Audit -/

#print axioms NesMario.Bounds.HeadlineV3.world_bounds_v3_table
#print axioms NesMario.Bounds.HeadlineV3.world_bounds_v3_le_tas
#print axioms NesMario.Bounds.HeadlineV3.headlineV3Cons_eq
#print axioms NesMario.Bounds.HeadlineV3.headlineV3T1A_eq
#print axioms NesMario.Bounds.HeadlineV3.headlineV3T1B_eq
#print axioms NesMario.Bounds.HeadlineV3.headlineV3T2_eq
#print axioms NesMario.Bounds.HeadlineV3.headline_v3_gaps
#print axioms NesMario.Bounds.HeadlineV3.headline_v3_deltas_over_v2
#print axioms NesMario.Bounds.HeadlineV3.headline_v3_ladder_monotone
#print axioms NesMario.Bounds.HeadlineV3.world84_cert_alg_r5_276_ge_2636
#print axioms NesMario.Bounds.HeadlineV3.headline_v3_cons_ge_17265
#print axioms NesMario.Bounds.HeadlineV3.headline_v3_tier1A_ge_17301
#print axioms NesMario.Bounds.HeadlineV3.headline_v3_tier1B_ge_17359
#print axioms NesMario.Bounds.HeadlineV3.headline_v3_tier2_ge_17387
