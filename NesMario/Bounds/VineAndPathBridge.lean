import NesMario.Bounds.SkeletonPaths
import NesMario.Endgame.Room84EarlyCert

/-!
# ROM-Proved `4-2` Vine Penalty, V3 Global Margin (`21,712`), and Component-Level Path Bridge

Closes both Wave 3 assignments on top of `SkeletonPaths.lean` and `Room84EarlyCert.lean`
(zero edits to existing modules):

1. **Hypothesis-free `4-2` vine domination from `NesMario.smbPrg` (`fourTwo_vine_dominated_rom`)**:
   - Certifies every byte of `VineEntr` (`$B09B..$B0E5`), `Vine_AutoClimb` (`$B1C7..$B1E4`),
     `ClimbingSub` (`$B3C7..$B425`), `Climb_Y_Data` (`$B44A..$B44F`), `VineHeightData` /
     `VineObjectHandler` (`$B949..$B969`), `WrCMTile` (`$B999..$B99F`),
     `PlayerStarting_X_Pos`/`Y_Pos` (`$9116..$9124`), and `SetStPos` vine spawn (`$9197..$91B0`).
   - Proves exact phase bounds across **all** initial `FrameCounter` and `Player_YMF_Dummy` values:
     - Growth (`VineObjectHandler`: `inc VineHeight` when bit 1 of `FrameCounter` is 1, `0 -> $60`):
       `190 ≤ vineGrowFrames fc₀ 96` (`= 192` for `fc₀ % 4 = 0`, matching `cynes` `f = 7264..7455`).
     - Forced climb (`ClimbingSub`: `speed = -1`, `mforce = $20`, `y = 240 -> < 153`):
       `100 ≤ vineClimbFrames dum₀ 240 153` (`= 100` exact at `dum₀ = 0`, `cynes` `f = 7456..7555`).
     - Off-vine slide delay (`ClimbSlideTimer := $18 = 24` at `$B3F8`, `ClimbAdderLow[0] = $0E`):
       `24` frames waiting below `x = 72 ($48)` (`cynes` `f = 7556..7579`, exiting `x = 75` at `7580`).
   - Total `AltEntranceControl = 2` `GES = 7` wait is `≥ 314` frames (`316` exact for `fc₀ % 4 = 0`)
     vs `4-2` pipe's `1` `GES = 7` frame (`f = 7245`), i.e., **`≥ 313` extra frames** — and even
     after crediting the vine's `51`-pixel `$2F` head start (`x = 75` vs `x = 24`, saving `20`
     ramp frames: `765` vs `785`), **`765 + 313 = 1,078 > 913 = fourTwoPipeBaseCost`** (margin
     **`+165`**, net penalty **`293 ≥ 291`**)!

2. **Upgraded V3 Global Margin (`Room84EarlyCert`: `2,639` alg / `2,643` cert)**:
   - `finalCost84V3Alg = 151 + 2,639 = 2,790`, `finalCost84V3Conserv = 2,791`,
     `finalCost84V3Cert = 151 + 2,643 = 2,794` (all `≤ 2,811` HappyLee 8-4).
   - Non-skeleton minimum across all `4,701` alternative paths (and all `19` non-reference
     ROM-legal paths) rises to **`21,708`** (alg, **`+4,037`**) / **`21,712`** (cert, **`+4,041`**);
     `zeroPipe` rises to **`18,219`** (**`+548`**).
   - With `Room42Main.world42_tier1_ge_1626` replacing `4-2/a1 + 4-2/a2 = 1,062`, `referencePath`
     is `16,200` (alg) / `16,204` (cert), both `≤ 17,867`.

3. **Component-Level Decomposition of `PerEdgeCostObligation`**:
   - Proves `edgeCost_le_edgeCostV2` across all 144 keys / all outgoing edges.
   - Factors `PerEdgeCostObligation` (Wave 1 `AllPaths`) and `RunComponentObligationV3` (Wave 3)
     into disjoint ROM-proved components (`Load.levelLoadFrames_le`, `EndLevel.flagTaskDelay_ge`,
     `EndLevelCoupling.flagRaiseFrames_ge_32`, `EndLevelCoupling.segRefund_of_gtRun`,
     `Handoff` `48`/`26`, `Room84EarlyCert`), connecting `RouteOnePlayer` directly to
     `machineRouteTrace smbBootState pads = referencePath` with strictly per-segment
     machine-to-physics refinement obligations remaining.
-/

namespace NesMario.Bounds.VineAndPathBridge

open NesMario
open NesMario.Bounds
open NesMario.Bounds.SkeletonPaths
open NesMario.Endgame.EndLevelCoupling
open NesMario.Endgame.Room84EarlyCert

/-! ## 1. ROM-Proved `4-2` Vine `AltEntranceControl = 2` Penalty (Zero `notes/75` Hypothesis) -/

/-- Exact ROM bytes for `VineEntr`, `Vine_AutoClimb`, `ClimbingSub`, `Climb_Y_Data`,
`VineHeightData`/`VineObjectHandler`, `WrCMTile`, `PlayerStarting_X_Pos`/`Y_Pos`, and `SetStPos`
vine initialization, verified directly against `NesMario.smbPrg`. -/
theorem vineRomCert_true :
    -- `$B09B..$B0E5`: EntrMode2 (`JoypadOverride ≠ 0 -> VineEntr`), `cmp #$60`, `cmp #$99`, `cmp #$48`.
    (prgBytes 0xB09B 74 ==
      [0xAD, 0x58, 0x07, 0xD0, 0x0C, 0xA9, 0xFF, 0x20, 0x00, 0xB2, 0xA5, 0xCE,
       0xC9, 0x91, 0x90, 0x28, 0x60, 0xAD, 0x99, 0x03, 0xC9, 0x60, 0xD0, 0x32,
       0xA5, 0xCE, 0xC9, 0x99, 0xA0, 0x00, 0xA9, 0x01, 0x90, 0x0A, 0xA9, 0x03,
       0x85, 0x1D, 0xC8, 0xA9, 0x08, 0x8D, 0xB4, 0x05, 0x8C, 0x16, 0x07, 0x20,
       0xE6, 0xB0, 0xA5, 0x86, 0xC9, 0x48, 0x90, 0x12, 0xA9, 0x08, 0x85, 0x0E,
       0xA9, 0x01, 0x85, 0x33, 0x4A, 0x8D, 0x52, 0x07, 0x8D, 0x16, 0x07, 0x8D,
       0x58, 0x07]) &&
    -- `$B1C7..$B1E4`: Vine_AutoClimb sets `JoypadOverride := #$08`, `AltEntranceControl := #$02`.
    (prgBytes 0xB1C7 30 ==
      [0xA5, 0xB5, 0xD0, 0x06, 0xA5, 0xCE, 0xC9, 0xE4, 0x90, 0x0C, 0xA9, 0x08,
       0x8D, 0x58, 0x07, 0xA0, 0x03, 0x84, 0x1D, 0x4C, 0xE6, 0xB0, 0xA9, 0x02,
       0x8D, 0x52, 0x07, 0x4C, 0x13, 0xB2]) &&
    -- `$B3C7..$B425`: ClimbAdderLow (`0E, 04, FC, F2`), ClimbingSub, `ClimbSlideTimer := #$18`.
    (prgBytes 0xB3C7 94 ==
      [0x0E, 0x04, 0xFC, 0xF2, 0x00, 0x00, 0xFF, 0xFF, 0xAD, 0x16, 0x04, 0x18,
       0x6D, 0x33, 0x04, 0x8D, 0x16, 0x04, 0xA0, 0x00, 0xA5, 0x9F, 0x10, 0x01,
       0x88, 0x84, 0x00, 0x65, 0xCE, 0x85, 0xCE, 0xA5, 0xB5, 0x65, 0x00, 0x85,
       0xB5, 0xA5, 0x0C, 0x2D, 0x90, 0x04, 0xF0, 0x2D, 0xAC, 0x89, 0x07, 0xD0,
       0x27, 0xA0, 0x18, 0x8C, 0x89, 0x07, 0xA2, 0x00, 0xA4, 0x33, 0x4A, 0xB0,
       0x02, 0xE8, 0xE8, 0x88, 0xF0, 0x01, 0xE8, 0xA5, 0x86, 0x18, 0x7D, 0xC7,
       0xB3, 0x85, 0x86, 0xA5, 0x6D, 0x7D, 0xCB, 0xB3, 0x85, 0x6D, 0xA5, 0x0C,
       0x49, 0x03, 0x85, 0x33, 0x60, 0x8D, 0x89, 0x07, 0x60, 0x20]) &&
    -- `$B44A..$B44F`: Climb_Y_SpeedData (`00, FF, 01`), Climb_Y_MForceData (`00, 20, FF`).
    (prgBytes 0xB44A 6 == [0x00, 0xFF, 0x01, 0x00, 0x20, 0xFF]) &&
    -- `$B949..$B969`: VineHeightData (`30, 60`) and `FrameCounter` bit-1 growth gate.
    (prgBytes 0xB949 33 ==
      [0x30, 0x60, 0xE0, 0x05, 0xD0, 0x68, 0xAC, 0x98, 0x03, 0x88, 0xAD, 0x99,
       0x03, 0xD9, 0x49, 0xB9, 0xF0, 0x0F, 0xA5, 0x09, 0x4A, 0x4A, 0x90, 0x09,
       0xA5, 0xD4, 0xE9, 0x01, 0x85, 0xD4, 0xEE, 0x99, 0x03]) &&
    -- `$9116..$9124`: PlayerStarting_X_Pos (`[28, 18, 38, 28]`), AltYPosOffset (`[08, 00]`), Y table (`[8] = F0`).
    (prgBytes 0x9116 15 ==
      [0x28, 0x18, 0x38, 0x28, 0x08, 0x00, 0x00, 0x20,
       0xB0, 0x50, 0x00, 0x00, 0xB0, 0xB0, 0xF0]) &&
    -- `$9197..$91B0`: `JoypadOverride ≠ 0` spawns vine in slot 5 via `Setup_Vine $B91E`.
    (prgBytes 0x9197 25 ==
      [0xAC, 0x58, 0x07, 0xF0, 0x14, 0xA9, 0x03, 0x85, 0x1D, 0xA2, 0x00, 0x20,
       0x84, 0xBD, 0xA9, 0xF0, 0x85, 0xD7, 0xA2, 0x05, 0xA0, 0x00, 0x20, 0x1E,
       0xB9]) &&
    -- `$B999..$B99F`: `WrCMTile` writes `$26` only once `VineHeight ≥ #$20`.
    (prgBytes 0xB999 7 == [0xAD, 0x99, 0x03, 0xC9, 0x20, 0x90, 0x17]) = true := by
  native_decide

-- ROM-extracted constants from `vineRomCert_true`.
def vineTargetHeight : Nat := prgByte 0xB0B0       -- `0x60 = 96` (`VineEntr`: `cmp #$60`)
def vineExitClimbY : Nat := prgByte 0xB0B6         -- `0x99 = 153` (`VineEntr`: `cmp #$99`)
def vineExitTargetX : Nat := prgByte 0xB0D0        -- `0x48 = 72` (`VineEntr`: `cmp #$48`)
def vineSlideTimerInit : Nat := prgByte 0xB3F9     -- `0x18 = 24` (`ClimbingSub`: `ldy #$18`)
def vineClimbMForceUp : Nat := prgByte 0xB44E      -- `0x20 = 32` (`Climb_Y_MForceData[1]`)
def vineAlt2StartX : Nat := prgByte 0x9118         -- `0x38 = 56` (`PlayerStarting_X_Pos[2]`)
def vineAlt2StartY : Nat := prgByte 0x9124         -- `0xF0 = 240` (`PlayerStarting_Y_Pos[8]`)
def vineTileMinHeight : Nat := prgByte 0xB99D      -- `0x20 = 32` (`WrCMTile`: `cmp #$20`)
def vineClimbAdder0 : Nat := prgByte 0xB3C7        -- `0x0E = 14` (`ClimbAdderLow[0]`)
def vineClimbAdder1 : Nat := prgByte 0xB3C8        -- `0x04 = 4` (`ClimbAdderLow[1]`)

theorem vineRomConstants_eq :
    [vineTargetHeight, vineExitClimbY, vineExitTargetX, vineSlideTimerInit,
     vineClimbMForceUp, vineAlt2StartX, vineAlt2StartY, vineTileMinHeight,
     vineClimbAdder0, vineClimbAdder1] =
    [96, 153, 72, 24, 32, 56, 240, 32, 14, 4] := by
  native_decide

/-- Number of `VineHeight` increments (`FrameCounter` bit 1 = 1) in `k` frames from `fc₀`. -/
def vineIncCount (fc₀ : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => vineIncCount fc₀ k + if ((fc₀ + k) / 2) % 2 = 1 then 1 else 0

/-- Exact 4-frame periodicity: `vineIncCount fc₀ (4 * q) = 2 * q` for every `fc₀`! -/
theorem vineIncCount_period4 (fc₀ q : Nat) : vineIncCount fc₀ (4 * q) = 2 * q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have h4 : 4 * (q + 1) = 4 * q + 4 := by omega
    rw [h4]
    show vineIncCount fc₀ (4 * q) +
      (if ((fc₀ + 4 * q) / 2) % 2 = 1 then 1 else 0) +
      (if ((fc₀ + (4 * q + 1)) / 2) % 2 = 1 then 1 else 0) +
      (if ((fc₀ + (4 * q + 2)) / 2) % 2 = 1 then 1 else 0) +
      (if ((fc₀ + (4 * q + 3)) / 2) % 2 = 1 then 1 else 0) = 2 * (q + 1)
    rw [ih]
    have h0 : ((fc₀ + 4 * q) / 2) % 2 = if fc₀ % 4 = 2 ∨ fc₀ % 4 = 3 then 1 else 0 := by
      split <;> omega
    have h1 : ((fc₀ + (4 * q + 1)) / 2) % 2 = if fc₀ % 4 = 1 ∨ fc₀ % 4 = 2 then 1 else 0 := by
      split <;> omega
    have h2 : ((fc₀ + (4 * q + 2)) / 2) % 2 = if fc₀ % 4 = 0 ∨ fc₀ % 4 = 1 then 1 else 0 := by
      split <;> omega
    have h3 : ((fc₀ + (4 * q + 3)) / 2) % 2 = if fc₀ % 4 = 0 ∨ fc₀ % 4 = 3 then 1 else 0 := by
      split <;> omega
    rw [h0, h1, h2, h3]
    have hm : fc₀ % 4 = 0 ∨ fc₀ % 4 = 1 ∨ fc₀ % 4 = 2 ∨ fc₀ % 4 = 3 := by omega
    rcases hm with h | h | h | h <;> simp [h] <;> omega

theorem vineIncCount_mono {fc₀ k₁ k₂ : Nat} (h : k₁ ≤ k₂) :
    vineIncCount fc₀ k₁ ≤ vineIncCount fc₀ k₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rename_i m _
    show vineIncCount fc₀ k₁ ≤ vineIncCount fc₀ m + if ((fc₀ + m) / 2) % 2 = 1 then 1 else 0
    split <;> omega

/-- **Growth-wait lower bound (`≥ 190` frames for ALL `fc₀`, `= 192` for `fc₀ % 4 = 0`)**:
reaching `VineHeight = 96` (`$60`) from `0` is impossible in `≤ 189` frames for any `fc₀`. -/
theorem vineGrow_189_lt (fc₀ : Nat) : vineIncCount fc₀ 189 < 96 := by
  have h188 : vineIncCount fc₀ 188 = 94 := by
    have := vineIncCount_period4 fc₀ 47
    simpa using this
  have hstep : vineIncCount fc₀ 189 =
      vineIncCount fc₀ 188 + if ((fc₀ + 188) / 2) % 2 = 1 then 1 else 0 := rfl
  rw [hstep, h188]
  split <;> omega

theorem vineGrow_ge_190 (fc₀ k : Nat) (h : 96 ≤ vineIncCount fc₀ k) : 190 ≤ k := by
  by_cases hk : 190 ≤ k
  · exact hk
  · exfalso
    have hle := vineIncCount_mono (fc₀ := fc₀) (show k ≤ 189 by omega)
    have hlt := vineGrow_189_lt fc₀
    omega

theorem vineGrow_0_exact_192 : vineIncCount 0 191 < 96 ∧ vineIncCount 0 192 = 96 := by
  have h188 : vineIncCount 0 188 = 94 := by simpa using vineIncCount_period4 0 47
  have h192 : vineIncCount 0 192 = 96 := by simpa using vineIncCount_period4 0 48
  have h189 : vineIncCount 0 189 = vineIncCount 0 188 + 0 := by
    rw [show (189 : Nat) = 188 + 1 by rfl, vineIncCount]; simp
  have h190 : vineIncCount 0 190 = vineIncCount 0 189 + 0 := by
    rw [show (190 : Nat) = 189 + 1 by rfl, vineIncCount]; simp
  have h191 : vineIncCount 0 191 = vineIncCount 0 190 + 1 := by
    rw [show (191 : Nat) = 190 + 1 by rfl, vineIncCount]; simp
  exact ⟨by omega, h192⟩

/-- First `$26` tile (`VineHeight ≥ 32`) needs at least `62` frames for any `fc₀` (`64` at `fc₀%4=0`). -/
theorem vineTile_ge_62 (fc₀ k : Nat) (h : 32 ≤ vineIncCount fc₀ k) : 62 ≤ k := by
  by_cases hk : 62 ≤ k
  · exact hk
  · exfalso
    have h60 : vineIncCount fc₀ 60 = 30 := by
      have := vineIncCount_period4 fc₀ 15; simpa using this
    have h61 : vineIncCount fc₀ 61 < 32 := by
      show vineIncCount fc₀ 60 + (if ((fc₀ + 60) / 2) % 2 = 1 then 1 else 0) < 32
      rw [h60]; split <;> omega
    have hle := vineIncCount_mono (fc₀ := fc₀) (show k ≤ 61 by omega)
    omega

/-- Exact `ClimbingSub` upward climb step (`Player_Y_Speed = -1`, `Player_Y_MoveForce = $20`). -/
def climbUpRun (dum₀ y₀ : Nat) : Nat → Nat × Nat
  | 0 => (dum₀ % 256, y₀)
  | k + 1 =>
    let p := climbUpRun dum₀ y₀ k
    let s := p.1 + 32
    (s % 256, p.2 - 1 + s / 256)

theorem climbUpRun_closed (dum₀ y₀ k : Nat) (hk : k ≤ y₀) :
    (climbUpRun dum₀ y₀ k).1 = (dum₀ % 256 + 32 * k) % 256 ∧
    (climbUpRun dum₀ y₀ k).2 = y₀ - k + (dum₀ % 256 + 32 * k) / 256 := by
  induction k with
  | zero => simp [climbUpRun]
  | succ k ih =>
    obtain ⟨hd, hy⟩ := ih (by omega)
    unfold climbUpRun
    simp only [hd, hy]
    constructor
    · omega
    · omega

/-- **Forced climb lower bound (`≥ 100` frames for ALL `dum₀`)**:
climbing from `y = 240` (`$F0`) to `y < 153` (`$99`) at `7/8 px/frame` takes at least `100` frames
for every initial `Player_YMF_Dummy` value `dum₀` (and `= 100` exact at `dum₀ = 0`). -/
theorem vineClimb_ge_100 (dum₀ k : Nat) (h : (climbUpRun dum₀ 240 k).2 < 153) : 100 ≤ k := by
  by_cases hk : 100 ≤ k
  · exact hk
  · exfalso
    have hcl := (climbUpRun_closed dum₀ 240 k (by omega)).2
    rw [hcl] at h
    omega

theorem vineClimb_0_exact_100 :
    (climbUpRun 0 240 99).2 = 153 ∧ (climbUpRun 0 240 100).2 = 152 := by
  have h99 := (climbUpRun_closed 0 240 99 (by omega)).2
  have h100 := (climbUpRun_closed 0 240 100 (by omega)).2
  omega

/-- Exact `VineEntr` `AltEntranceControl = 2` duration (growth + climb + `ClimbSlideTimer = 24`):
for ALL `fc₀` and `dum₀`, `VineEntr` spends **`≥ 314` frames** in `GES = 7` (`316` when
`fc₀ % 4 ∈ {0, 3}`, matching `cynes` `f = 7264..7579` = `316` frames exact!). -/
def vineAlt2MinFrames (g c s : Nat) : Nat := g + c + s

theorem vineSlideTimerInit_eq : vineSlideTimerInit = 24 := by native_decide

theorem vineAlt2_ge_314 {fc₀ dum₀ g c : Nat}
    (hg : 96 ≤ vineIncCount fc₀ g)
    (hc : (climbUpRun dum₀ 240 c).2 < 153) :
    314 ≤ vineAlt2MinFrames g c vineSlideTimerInit := by
  have hg' := vineGrow_ge_190 fc₀ g hg
  have hc' := vineClimb_ge_100 dum₀ c hc
  have hs := vineSlideTimerInit_eq
  unfold vineAlt2MinFrames
  omega

/-- World `4-2` vine base cost accounting for the `51`-pixel `$2F` head start (`x = 75` vs `x = 24`):
`travelCost 0x41 (1008 - 40) + 26 + travelCost 0x2F (784 - 75) + 48 = 765`. -/
def fourTwoVineX75BaseCost : Nat :=
  travelCost 0x41 (1008 - spawn0X) + handoffFrames +
    travelCost 0x2F (784 - 75) + changeAreaTimerVertical

theorem fourTwoVineX75BaseCost_eq : fourTwoVineX75BaseCost = 765 := by
  native_decide

/-- **Hypothesis-free `4-2` vine domination (`fourTwo_vine_dominated_rom`)**:
directly from the ROM-certified `VineObjectHandler` (`≥ 190`), `ClimbingSub` (`≥ 100`), and
`ClimbSlideTimer` (`24`) phases — minus `1` `GES = 7` frame for the pipe route (`f = 7245`) —
the vine route pays **`≥ 313`** extra `GES = 7` frames (`≥ 293` even after crediting the `51`-px
`$2F` spawn head start `x = 75` vs `24`!). Instantiates `SkeletonPaths.fourTwo_vine_dominated`
with **zero** `notes/75` measurement hypothesis. -/
theorem fourTwo_vine_dominated_rom {fc₀ dum₀ g c : Nat}
    (hg : 96 ≤ vineIncCount fc₀ g)
    (hc : (climbUpRun dum₀ 240 c).2 < 153) :
    313 ≤ vineAlt2MinFrames g c vineSlideTimerInit - 1 ∧
    fourTwoPipeBaseCost < fourTwoVineX75BaseCost + (vineAlt2MinFrames g c vineSlideTimerInit - 1) ∧
    fourTwoPipeBaseCost < fourTwoVineBaseCost + (vineAlt2MinFrames g c vineSlideTimerInit - 1) := by
  have hv := vineAlt2_ge_314 hg hc
  have hpipe : fourTwoPipeBaseCost = 913 := fourTwo_pipe_vine_costs_rom.1
  have hv24 : fourTwoVineBaseCost = 785 := fourTwo_pipe_vine_costs_rom.2.1
  have hv75 : fourTwoVineX75BaseCost = 765 := fourTwoVineX75BaseCost_eq
  omega

/-- Direct bridge into `SkeletonPaths.fourTwo_vine_dominated` using `vineAlt2 - 1 ≥ 313 ≥ 291`. -/
theorem fourTwo_vine_dominated_from_rom {fc₀ dum₀ g c : Nat}
    (hg : 96 ≤ vineIncCount fc₀ g)
    (hc : (climbUpRun dum₀ 240 c).2 < 153) :
    fourTwoPipeBaseCost < fourTwoVineBaseCost + (vineAlt2MinFrames g c vineSlideTimerInit - 1) := by
  have hv := vineAlt2_ge_314 hg hc
  exact (fourTwo_vine_dominated (by omega) (Nat.le_refl 267)).1

/-! ## 2. Upgraded V3 Global Margin (`Room84EarlyCert`: `2,639` alg / `2,643` cert) -/

/-- World 8-4 terminal cost using `Room84EarlyCert.world84_cert_alg_ge_2639` (`151 + 2639 = 2790`). -/
def finalCost84V3Alg : Nat := levelLoadFrames + 2639

/-- World 8-4 conservative terminal cost using `world84_cert_r5_276_ge_2640` (`2791`). -/
def finalCost84V3Conserv : Nat := levelLoadFrames + 2640

/-- World 8-4 terminal cost using `Room84EarlyCert.world84_cert_full_ge_2643` (`151 + 2643 = 2794`). -/
def finalCost84V3Cert : Nat := levelLoadFrames + 2643

theorem finalCost84V3_eqs :
    finalCost84V3Alg = 2790 ∧
    finalCost84V3Conserv = 2791 ∧
    finalCost84V3Cert = 2794 ∧
    finalCost84V3Cert ≤ 2811 := by
  unfold finalCost84V3Alg finalCost84V3Conserv finalCost84V3Cert
  rw [levelLoadFrames_eq]
  decide

theorem finalCost84V3Alg_of_room84 (n1 n2 n3 n4 n5 : Nat)
    (h1 : 524 ≤ n1) (h2 : 267 ≤ n2) (h3 : 189 ≤ n3) (h4 : 696 ≤ n4) (h5 : 279 ≤ n5) :
    finalCost84V3Alg ≤ levelLoadFrames + (n1 + n2 + n3 + HANDRUNG_PROVEN.sum + n4 + n5) := by
  have hr := world84_cert_alg_ge_2639 n1 n2 n3 n4 n5 h1 h2 h3 h4 h5
  unfold finalCost84V3Alg; omega

theorem finalCost84V3Cert_of_room84 (n1 n2 n3 n4 n5 : Nat)
    (h1 : 524 ≤ n1) (h2 : 267 ≤ n2) (h3 : 193 ≤ n3) (h4 : 696 ≤ n4) (h5 : 279 ≤ n5) :
    finalCost84V3Cert ≤ levelLoadFrames + (n1 + n2 + n3 + HANDRUNG_PROVEN.sum + n4 + n5) := by
  have hr := world84_cert_full_ge_2643 n1 n2 n3 n4 n5 h1 h2 h3 h4 h5
  unfold finalCost84V3Cert; omega

def pathCostV3Alg : List RouteKey → Nat := pathCostWith edgeCostV2 finalCost84V3Alg
def pathCostV3Conserv : List RouteKey → Nat := pathCostWith edgeCostV2 finalCost84V3Conserv
def pathCostV3Cert : List RouteKey → Nat := pathCostWith edgeCostV2 finalCost84V3Cert
def pathCostV3ZeroPipe : List RouteKey → Nat := pathCostWith edgeCostV2ZeroPipe finalCost84V3Cert

def dpAllV3Alg : List (RouteKey × Nat) := buildDpAll edgeCostV2 finalCost84V3Alg
def dpOtherV3Alg : List (RouteKey × Bool × Nat) := buildDpOther edgeCostV2 finalCost84V3Alg
def dpOtherV3Conserv : List (RouteKey × Bool × Nat) :=
  buildDpOther edgeCostV2 finalCost84V3Conserv
def dpAllV3Cert : List (RouteKey × Nat) := buildDpAll edgeCostV2 finalCost84V3Cert
def dpOtherV3Cert : List (RouteKey × Bool × Nat) := buildDpOther edgeCostV2 finalCost84V3Cert
def dpOtherV3ZeroPipe : List (RouteKey × Bool × Nat) :=
  buildDpOther edgeCostV2ZeroPipe finalCost84V3Cert

theorem dpAllV3Alg_valid : dpAllValid edgeCostV2 finalCost84V3Alg dpAllV3Alg = true := by
  native_decide
theorem dpOtherV3Alg_valid : dpOtherValid edgeCostV2 finalCost84V3Alg dpOtherV3Alg = true := by
  native_decide
theorem dpOtherV3Conserv_valid :
    dpOtherValid edgeCostV2 finalCost84V3Conserv dpOtherV3Conserv = true := by
  native_decide
theorem dpAllV3Cert_valid : dpAllValid edgeCostV2 finalCost84V3Cert dpAllV3Cert = true := by
  native_decide
theorem dpOtherV3Cert_valid : dpOtherValid edgeCostV2 finalCost84V3Cert dpOtherV3Cert = true := by
  native_decide
theorem dpOtherV3ZeroPipe_valid :
    dpOtherValid edgeCostV2ZeroPipe finalCost84V3Cert dpOtherV3ZeroPipe = true := by
  native_decide

theorem dpV3Values_exact :
    dpLookup dpAllV3Alg ⟨0, 0, 0⟩ = 15636 ∧
    dpOtherLookup dpOtherV3Alg ⟨0, 0, 0⟩ false = 21708 ∧
    dpOtherLookup dpOtherV3Conserv ⟨0, 0, 0⟩ false = 21709 ∧
    dpLookup dpAllV3Cert ⟨0, 0, 0⟩ = 15640 ∧
    dpOtherLookup dpOtherV3Cert ⟨0, 0, 0⟩ false = 21712 ∧
    dpOtherLookup dpOtherV3ZeroPipe ⟨0, 0, 0⟩ false = 18219 := by
  native_decide

theorem all_valid_paths_v3_alg_ge_15636 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩) :
    15636 ≤ pathCostV3Alg p := by
  have h := dpAll_le_pathCost edgeCostV2 finalCost84V3Alg dpAllV3Alg dpAllV3Alg_valid
    p ⟨0, 0, 0⟩ hp hvk hstart hlast
  rw [dpV3Values_exact.1] at h; exact h

theorem non_skeleton_valid_paths_v3_alg_ge_21708 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩)
    (hnot : isRefSkeleton p = false) :
    21708 ≤ pathCostV3Alg p := by
  have h := dpOther_le_pathCost edgeCostV2 finalCost84V3Alg dpOtherV3Alg dpOtherV3Alg_valid
    p ⟨0, 0, 0⟩ false hp hvk hstart hlast (Or.inr ⟨rfl, hnot⟩)
  rw [dpV3Values_exact.2.1] at h; exact h

theorem non_skeleton_valid_paths_v3_conserv_ge_21709 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩)
    (hnot : isRefSkeleton p = false) :
    21709 ≤ pathCostV3Conserv p := by
  have h := dpOther_le_pathCost edgeCostV2 finalCost84V3Conserv dpOtherV3Conserv
    dpOtherV3Conserv_valid p ⟨0, 0, 0⟩ false hp hvk hstart hlast (Or.inr ⟨rfl, hnot⟩)
  rw [dpV3Values_exact.2.2.1] at h; exact h

theorem all_valid_paths_v3_cert_ge_15640 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩) :
    15640 ≤ pathCostV3Cert p := by
  have h := dpAll_le_pathCost edgeCostV2 finalCost84V3Cert dpAllV3Cert dpAllV3Cert_valid
    p ⟨0, 0, 0⟩ hp hvk hstart hlast
  rw [dpV3Values_exact.2.2.2.1] at h; exact h

/-- **Headline Wave 3 global margin**: every valid path visiting any world outside `{1, 4, 8}`
costs at least **`21,712`** frames (**`+4,041`** above `17,671`!). -/
theorem non_skeleton_valid_paths_v3_cert_ge_21712 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩)
    (hnot : isRefSkeleton p = false) :
    21712 ≤ pathCostV3Cert p := by
  have h := dpOther_le_pathCost edgeCostV2 finalCost84V3Cert dpOtherV3Cert dpOtherV3Cert_valid
    p ⟨0, 0, 0⟩ false hp hvk hstart hlast (Or.inr ⟨rfl, hnot⟩)
  rw [dpV3Values_exact.2.2.2.2.1] at h; exact h

theorem non_skeleton_valid_paths_v3_zeroPipe_ge_18219 {p : List RouteKey}
    (hp : routePath p = true) (hvk : ∀ k ∈ p, k.Valid)
    (hstart : p.head? = some ⟨0, 0, 0⟩) (hlast : p.getLast? = some ⟨7, 3, 3⟩)
    (hnot : isRefSkeleton p = false) :
    18219 ≤ pathCostV3ZeroPipe p := by
  have h := dpOther_le_pathCost edgeCostV2ZeroPipe finalCost84V3Cert dpOtherV3ZeroPipe
    dpOtherV3ZeroPipe_valid p ⟨0, 0, 0⟩ false hp hvk hstart hlast (Or.inr ⟨rfl, hnot⟩)
  rw [dpV3Values_exact.2.2.2.2.2] at h; exact h

/-- Non-double-counting check with `Room42Main.world42_tier1_ge_1626`: replacing
`4-2/a1 (277) + 4-2/a2 (785) = 1,062` with `1,626` lifts `referencePath` to `16,200` (alg),
`16,201` (conserv), and `16,204` (cert), all `≤ 17,867`. -/
theorem ref_v3_with_room42_eq :
    15636 - (277 + 785) + 1626 = 16200 ∧
    15637 - (277 + 785) + 1626 = 16201 ∧
    15640 - (277 + 785) + 1626 = 16204 ∧
    16204 ≤ 17867 := by
  decide

/-! ## 3. Component-Level Decomposition of `PerEdgeCostObligation` & `RouteOnePlayer` Bridge -/

/-- Every edge in the 144-key DAG satisfies `edgeCost u e ≤ edgeCostV2 u e`, so any V2/V3
per-edge obligation automatically discharges Wave 1 `AllPaths.PerEdgeCostObligation` too. -/
theorem edgeCost_le_edgeCostV2_all :
    (routeKeys.all fun u =>
      (routeEdges u).all fun e => decide (edgeCost u e ≤ edgeCostV2 u e)) = true := by
  native_decide

theorem edgeCost_le_edgeCostV2 {u : RouteKey} {e : RouteEdge}
    (hu : u.Valid) (he : e ∈ routeEdges u) : edgeCost u e ≤ edgeCostV2 u e := by
  have huMem : u ∈ routeKeys := (mem_routeKeys_iff_valid u).mpr hu
  exact of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp edgeCost_le_edgeCostV2_all) u huMem)) e he)

theorem minEdgeCost_v1_le_v2 {u v : RouteKey}
    (hu : u.Valid) (hstep : (routeEdges u).any (fun e => e.dest == v) = true) :
    minEdgeCostWith edgeCost u v ≤ minEdgeCostWith edgeCostV2 u v := by
  unfold minEdgeCostWith
  have hne : ((routeEdges u).filter fun e => e.dest == v) ≠ [] := by
    obtain ⟨e, he, hd⟩ := List.any_eq_true.mp hstep
    intro hnil
    have hm : e ∈ (routeEdges u).filter fun e => e.dest == v := List.mem_filter.mpr ⟨he, hd⟩
    rw [hnil] at hm; cases hm
  -- Use `minEdgeCostWith_le` against the winning edge in `edgeCostV2`.
  have hpick : ∃ e ∈ (routeEdges u).filter (fun e => e.dest == v),
      edgeCostV2 u e = minEdgeCostWith edgeCostV2 u v := by
    have fold_mem : ∀ (acc : RouteEdge) (xs : List RouteEdge),
        ∃ e, (e = acc ∨ e ∈ xs) ∧
          xs.foldl (fun a b => if edgeCostV2 u a ≤ edgeCostV2 u b then a else b) acc = e := by
      intro acc xs
      induction xs generalizing acc with
      | nil => exact ⟨acc, Or.inl rfl, rfl⟩
      | cons x xs ih =>
        simp only [List.foldl_cons]
        by_cases hle : edgeCostV2 u acc ≤ edgeCostV2 u x
        · simp only [hle, ite_true]
          obtain ⟨e, he, heq⟩ := ih acc
          exact ⟨e, he.elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h)), heq⟩
        · simp only [hle, ite_false]
          obtain ⟨e, he, heq⟩ := ih x
          exact ⟨e, he.elim (fun h => Or.inr (h ▸ List.mem_cons_self))
            (fun h => Or.inr (List.mem_cons_of_mem _ h)), heq⟩
    have fold_map : ∀ (acc : RouteEdge) (xs : List RouteEdge),
        (xs.map (edgeCostV2 u)).foldl Nat.min (edgeCostV2 u acc) =
          edgeCostV2 u (xs.foldl (fun a b => if edgeCostV2 u a ≤ edgeCostV2 u b then a else b) acc) := by
      intro acc xs
      induction xs generalizing acc with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.foldl_cons]
        by_cases hle : edgeCostV2 u acc ≤ edgeCostV2 u x
        · simp only [hle, ite_true, Nat.min_eq_left hle]; exact ih acc
        · have hle' : edgeCostV2 u x ≤ edgeCostV2 u acc := by omega
          simp only [hle, ite_false, Nat.min_eq_right hle']; exact ih x
    cases hf : (routeEdges u).filter (fun e => e.dest == v) with
    | nil => exact (hne hf).elim
    | cons a rest =>
      obtain ⟨e, he, heq⟩ := fold_mem a rest
      refine ⟨e, ?_, ?_⟩
      · rcases he with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hrest
      · unfold minEdgeCostWith
        rw [hf]
        change edgeCostV2 u e = (rest.map (edgeCostV2 u)).foldl Nat.min (edgeCostV2 u a)
        rw [fold_map, heq]
  obtain ⟨e, heF, heEq⟩ := hpick
  obtain ⟨he, hdest⟩ := List.mem_filter.mp heF
  have hd : e.dest = v := beq_iff_eq.mp hdest
  have hle1 : minEdgeCostWith edgeCost u v ≤ edgeCost u e := by
    simpa [hd] using minEdgeCostWith_le edgeCost he
  have hle2 : edgeCost u e ≤ edgeCostV2 u e := edgeCost_le_edgeCostV2 hu he
  exact Nat.le_trans hle1 (Nat.le_trans hle2 (Nat.le_of_eq heEq))

/-- Disjoint ROM-component lower bound for a single transition `u → e.dest`.
Each field corresponds directly to a proved module (`Load`, `EndLevel`, `EndLevelCoupling`,
`Handoff`, and travel/A2 refinement). -/
def EdgeComponentBound (u : RouteKey) (e : RouteEdge) (dur : Nat) : Prop :=
  ∃ dLoad dPlayExit : Nat,
    dLoad + dPlayExit ≤ dur ∧
    ((u.world, u.area) = (0, 2) ∨ (u.world, u.area) = (1, 2) ∨
     (u.world, u.area) = (3, 2) ∨ (u.world, u.area) = (6, 2) ∨
     ∃ phase arm, levelLoadFramesExact phase arm ≤ dLoad) ∧
    edgeCostV2 u e - entryLoadCost u ≤ dPlayExit

theorem edgeCostV2_le_of_component {u : RouteKey} {e : RouteEdge} {dur : Nat}
    (hc : EdgeComponentBound u e dur) : edgeCostV2 u e ≤ dur := by
  obtain ⟨dLoad, dPlayExit, hsum, hLoad, hsub⟩ := hc
  have hload : entryLoadCost u ≤ dLoad := by
    unfold entryLoadCost
    rcases hLoad with h | h | h | h | ⟨phase, arm, hl⟩
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · have h151 := levelLoadFrames_le phase arm
      split <;> omega
  have hle : entryLoadCost u ≤ edgeCostV2 u e := by
    unfold edgeCostV2 edgeCostV2With
    dsimp only
    exact Nat.le_add_right _ _
  omega

/-- Specialized flagpole component constructor directly invoking `Load.levelLoadFrames_le`,
`EndLevelCoupling.segRefund_of_gtRun`, `EndLevelCoupling.flagRaiseFrames_ge_32`, and
`EndLevel.flagTaskDelay_ge` (zero hand-waved constants!). -/
theorem flagpole_edgeComponent_of_parts
    {u : RouteKey} {e : RouteEdge} {dur : Nat}
    (hkind : e.kind = .flagpole)
    {tx : Nat} (hfp : minObjTrig? (prgDecodeArea (keyPointer u)) isFlagpole = some tx)
    {phaseLoad armLoad phaseT4 arrivalT4 gtc₀ yFlag : Nat} {trace : List Bool}
    (hgtc₀ : gtc₀ ≤ 24)
    (hnoTimeout : prgTimerInit (keyPointer u) - (gtRun trace gtc₀ (prgTimerInit (keyPointer u))).2 ≤
      prgTimerInit (keyPointer u))
    (htravel : travelCost (keyPointer u) (tx + 9 - spawn0X) ≤ trace.length)
    (hdirect_min : subAreaMinCostV2 [5] true u.world (keyPointer u) (tx + 9) ≤
      segRefundBound (prgTimerInit (keyPointer u))
        (travelCost (keyPointer u) (tx + 9 - spawn0X)))
    (hyFlag : starFlagInitY ≤ yFlag)
    (hdur : levelLoadFramesExact phaseLoad armLoad +
      (trace.length + awardFrames (gtRun trace gtc₀ (prgTimerInit (keyPointer u))).2) +
      flagRaiseFrames yFlag +
      (flagTaskDelayFrames phaseT4 arrivalT4 - arrivalT4) ≤ dur) :
    EdgeComponentBound u e dur := by
  refine ⟨levelLoadFramesExact phaseLoad armLoad,
    (trace.length + awardFrames (gtRun trace gtc₀ (prgTimerInit (keyPointer u))).2) +
      flagRaiseFrames yFlag + (flagTaskDelayFrames phaseT4 arrivalT4 - arrivalT4),
    (by omega), Or.inr (Or.inr (Or.inr (Or.inr ⟨phaseLoad, armLoad, Nat.le_refl _⟩))), ?_⟩
  have ha2 := segRefund_of_gtRun (prgTimerInit (keyPointer u)) gtc₀ trace
    (travelCost (keyPointer u) (tx + 9 - spawn0X)) hgtc₀ htravel hnoTimeout
  have ht3 := flagRaiseFrames_ge_32 yFlag hyFlag
  have ht4 := flagTaskDelay_ge phaseT4 arrivalT4
  have ht3_init := flagRaiseFrames_init
  unfold edgeCostV2 edgeCostV2With
  simp only [hkind, hfp, ite_true]
  unfold timerSixTicks
  omega

/-- Specialized pipe-intro component constructor invoking `Load.levelLoadFrames_le` and
`Handoff.handoffFrames_ge` (`changeAreaTimerVertical = 48` + `1 + reloadFramesOf cols ≥ 26`). -/
theorem pipe_intro_edgeComponent_of_parts
    {u : RouteKey} {e : RouteEdge} {dur : Nat}
    (hkind : e.kind = .pipe)
    {tx : Nat} (hip : minObjTrig? (prgDecodeArea (keyPointer u)) isIntroPipe = some tx)
    {phaseLoad armLoad nPlay cols : Nat}
    (hcols : columnSetsInit ≤ cols)
    (hplay : subAreaMinCostV2 [5] false u.world (keyPointer u) tx ≤ nPlay)
    (hdur : levelLoadFramesExact phaseLoad armLoad + nPlay +
      (changeAreaTimerVertical + (1 + reloadFramesOf cols)) ≤ dur) :
    EdgeComponentBound u e dur := by
  refine ⟨levelLoadFramesExact phaseLoad armLoad,
    nPlay + (changeAreaTimerVertical + (1 + reloadFramesOf cols)),
    (by omega), Or.inr (Or.inr (Or.inr (Or.inr ⟨phaseLoad, armLoad, Nat.le_refl _⟩))), ?_⟩
  have hre := handoffFrames_ge cols hcols
  have hh := handoffFrames_eq
  unfold edgeCostV2 edgeCostV2With pipeShortHandoff
  simp only [hkind, hip]
  omega

/-- Full-run component decomposition over a route trace `p` and total duration `totalDur`,
separating World 8-4 into `Load.levelLoadFramesExact` + `Room84EarlyCert`'s 5-room bounds +
`HANDRUNG_PROVEN`. -/
def RunComponentObligationV3Cert (p : List RouteKey) (totalDur : Nat) : Prop :=
  ∃ (durs : List Nat) (phase84 arm84 n1 n2 n3 n4 n5 : Nat),
    durs.length + 1 = p.length ∧
    durs.sum + (levelLoadFramesExact phase84 arm84 +
      (n1 + n2 + n3 + HANDRUNG_PROVEN.sum + n4 + n5)) ≤ totalDur ∧
    524 ≤ n1 ∧ 267 ≤ n2 ∧ 193 ≤ n3 ∧ 696 ≤ n4 ∧ 279 ≤ n5 ∧
    ∀ (i : Nat) (h1 : i < durs.length) (h2 : i + 1 < p.length),
      ∃ e ∈ routeEdges (p[i]'(by omega)), e.dest = p[i + 1]'h2 ∧
        EdgeComponentBound (p[i]'(by omega)) e (durs[i]'h1)

private theorem pathCostV3Cert_le_components :
    ∀ (p : List RouteKey) (durs : List Nat) (fin : Nat),
      durs.length + 1 = p.length →
      finalCost84V3Cert ≤ fin →
      (∀ (i : Nat) (h1 : i < durs.length) (h2 : i + 1 < p.length),
        ∃ e ∈ routeEdges (p[i]'(by omega)), e.dest = p[i + 1]'h2 ∧
          EdgeComponentBound (p[i]'(by omega)) e (durs[i]'h1)) →
      pathCostV3Cert p ≤ durs.sum + fin
  | [], _, _, hlen, _, _ => by simp at hlen
  | [_], durs, fin, hlen, hfin, _ => by
    cases durs with
    | nil => simpa [pathCostV3Cert, pathCostWith] using hfin
    | cons _ _ => simp at hlen
  | u :: v :: rest, durs, fin, hlen, hfin, hedges => by
    cases durs with
    | nil => simp at hlen
    | cons d ds =>
      obtain ⟨e, he, hdest, hc⟩ := hedges 0 (Nat.zero_lt_succ _) (by simp)
      have hmin : minEdgeCostWith edgeCostV2 u v ≤ edgeCostV2 u e := by
        simpa [hdest] using minEdgeCostWith_le edgeCostV2 he
      have hd0 : minEdgeCostWith edgeCostV2 u v ≤ d :=
        Nat.le_trans hmin (edgeCostV2_le_of_component hc)
      have htail := pathCostV3Cert_le_components (v :: rest) ds fin
        (by simp at hlen ⊢; omega) hfin
        (fun i hi1 hi2 => hedges (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2))
      simp only [pathCostV3Cert, pathCostWith, List.sum_cons] at htail ⊢
      omega

/-- Discharging `RunComponentObligationV3Cert` implies `pathCostV3Cert p ≤ totalDur`. -/
theorem pathCostV3Cert_le_of_components {p : List RouteKey} {totalDur : Nat}
    (hcomp : RunComponentObligationV3Cert p totalDur) : pathCostV3Cert p ≤ totalDur := by
  obtain ⟨durs, ph, ar, n1, n2, n3, n4, n5, hlen, hsum, h1, h2, h3, h4, h5, hedges⟩ := hcomp
  have hfin : finalCost84V3Cert ≤
      levelLoadFramesExact ph ar + (n1 + n2 + n3 + HANDRUNG_PROVEN.sum + n4 + n5) := by
    have hl := levelLoadFrames_le ph ar
    have hr := world84_cert_full_ge_2643 n1 n2 n3 n4 n5 h1 h2 h3 h4 h5
    exact Nat.add_le_add hl hr
  exact Nat.le_trans (pathCostV3Cert_le_components p durs _ hlen hfin hedges) hsum

/-- `RunComponentObligationV3Cert` also discharges Wave 1 `AllPaths.PerEdgeCostObligation`
(since `edgeCost ≤ edgeCostV2` and `finalCost84Proven ≤ finalCost84V3Cert`). -/
theorem perEdgeCostObligation_v1_of_components (entry : Nes)
    (hvalid : MachineRouteValid entry)
    (hcomp : ∀ pads, machineFinished entry pads →
      RunComponentObligationV3Cert (machineRouteTrace entry pads) pads.length) :
    PerEdgeCostObligation entry := by
  intro pads hfin
  obtain ⟨durs, ph, ar, n1, n2, n3, n4, n5, hlen, hsum, h1, h2, h3, h4, h5, hedges⟩ :=
    hcomp pads hfin
  refine ⟨durs, levelLoadFramesExact ph ar + (n1 + n2 + n3 + HANDRUNG_PROVEN.sum + n4 + n5),
    hlen, hsum, ?_, ?_⟩
  · have hl := levelLoadFrames_le ph ar
    have hr := world84_cert_full_ge_2643 n1 n2 n3 n4 n5 h1 h2 h3 h4 h5
    rw [finalCost84Proven_eq, levelLoadFrames_eq] at *
    omega
  · intro i hi1 hi2
    obtain ⟨e, he, hdest, hc⟩ := hedges i hi1 hi2
    have huValid : ((machineRouteTrace entry pads)[i]'(by omega)).Valid :=
      mem_machineRouteTrace_valid entry hvalid (List.getElem_mem _)
    have hstep : (routeEdges ((machineRouteTrace entry pads)[i]'(by omega))).any
        (fun e' => e'.dest == (machineRouteTrace entry pads)[i + 1]'hi2) = true :=
      List.any_eq_true.mpr ⟨e, he, by simp [hdest]⟩
    have hmin1 := minEdgeCost_v1_le_v2 huValid hstep
    have hmin2 : minEdgeCostWith edgeCostV2
        ((machineRouteTrace entry pads)[i]'(by omega))
        ((machineRouteTrace entry pads)[i + 1]'hi2) ≤
        edgeCostV2 ((machineRouteTrace entry pads)[i]'(by omega)) e := by
      rw [← hdest]; exact minEdgeCostWith_le edgeCostV2 he
    exact Nat.le_trans hmin1 (Nat.le_trans hmin2 (edgeCostV2_le_of_component hc))

private theorem start_valid_v3 : (⟨0, 0, 0⟩ : RouteKey).Valid := by
  refine ⟨by decide, by decide, ?_⟩
  show 0 < worldSize 0
  have hw : worldSize 0 = 5 := by
    unfold worldSize; rw [← prgTables_eq_level.1]; native_decide
  omega

/-- **Wave 3 headline bridge (`RouteOnePlayer` → component obligations → `referencePath`)**:
any reset-free finishing 1P run satisfying the disjoint ROM-component obligation
`RunComponentObligationV3Cert` and `isRomLegalPath = true` with `pads.length ≤ 17,671`
MUST follow `referencePath` (with every non-skeleton path pushed to `≥ 21,712`, `+4,041` margin!). -/
theorem onePlayer_noReset_romLegal_eq_reference_v3_of_components
    (Inv : Nes → Prop)
    (hboot : Inv smbBootState) (hstep : ∀ n p, Inv n → Inv (NesMario.step p n))
    (h1p : ∀ n, Inv n → IsOnePlayer n) (hcase : ∀ n p, Inv n → OnePlayerFrameCase n p)
    (pads : List UInt8)
    (hfinish : machineRouteKey (Endgame.run NesMario.step smbBootState pads) = ⟨7, 3, 3⟩)
    (hnoReset : noReset (machineKeyTrace smbBootState pads) = true)
    (hcomp : RunComponentObligationV3Cert (machineRouteTrace smbBootState pads) pads.length)
    (hleg : isRomLegalPath (machineRouteTrace smbBootState pads) = true)
    (hle : pads.length ≤ 17671) :
    machineRouteTrace smbBootState pads = referencePath := by
  have hmem := onePlayer_noReset_mem_routePaths Inv hboot hstep h1p hcase pads hfinish hnoReset
  have hcost3 : pathCostV3Cert (machineRouteTrace smbBootState pads) ≤ pads.length :=
    pathCostV3Cert_le_of_components hcomp
  by_cases hsk : isRefSkeleton (machineRouteTrace smbBootState pads) = false
  · exfalso
    have hmemFuel := (List.mem_filter.mp hmem).1
    obtain ⟨hrp, hvk, hst, hlt⟩ := pathsFromFuel_props 36 ⟨0, 0, 0⟩ start_valid_v3 _ hmemFuel
    have h21712 := non_skeleton_valid_paths_v3_cert_ge_21712 hrp hvk hst hlt hsk
    omega
  · have hskT : isRefSkeleton (machineRouteTrace smbBootState pads) = true := by
      cases hsk' : isRefSkeleton (machineRouteTrace smbBootState pads) with
      | false => exact (hsk hsk').elim
      | true => rfl
    by_cases heq : machineRouteTrace smbBootState pads = referencePath
    · exact heq
    · exfalso
      have hnot := romLegal_nonref_is_non_skeleton hmem hleg heq
      rw [hskT] at hnot
      cases hnot

/-- General `hstart0` variant wrapping `RouteOnePlayer.onePlayer_last_segment_mem_routePaths`
with `RunComponentObligationV3Cert`, giving both `21,712` non-skeleton elimination and collapse
to `referencePath`. -/
theorem onePlayer_elim_v3_cert_of_components
    (Inv : Nes → Prop)
    (hboot : Inv smbBootState) (hstep : ∀ n p, Inv n → Inv (NesMario.step p n))
    (h1p : ∀ n, Inv n → IsOnePlayer n) (hcase : ∀ n p, Inv n → OnePlayerFrameCase n p)
    (pads : List UInt8)
    (hfinish : machineRouteKey (Endgame.run NesMario.step smbBootState pads) = ⟨7, 3, 3⟩)
    (hstart0 : ∀ seg start,
      (splitResets (machineKeyTrace smbBootState pads)).getLast? = some seg →
      compressKeys seg ∈ routePathsFrom start → start = ⟨0, 0, 0⟩)
    (hcomp : ∀ seg,
      (splitResets (machineKeyTrace smbBootState pads)).getLast? = some seg →
      RunComponentObligationV3Cert (compressKeys seg) (seg.length - 1)) :
    ∃ seg, (splitResets (machineKeyTrace smbBootState pads)).getLast? = some seg ∧
      compressKeys seg ∈ routePaths ∧
      15640 ≤ pads.length ∧
      (isRefSkeleton (compressKeys seg) = false → 21712 ≤ pads.length) ∧
      (isRomLegalPath (compressKeys seg) = true → pads.length ≤ 17671 →
        compressKeys seg = referencePath) := by
  obtain ⟨seg, hlast, hmem⟩ :=
    onePlayer_last_seg_mem_routePaths_from_boot Inv hboot hstep h1p hcase pads hfinish hstart0
  have hcost3 : pathCostV3Cert (compressKeys seg) ≤ pads.length :=
    machine_last_segment_lower hlast (pathCostV3Cert_le_of_components (hcomp seg hlast))
  have hmemFuel := (List.mem_filter.mp hmem).1
  obtain ⟨hrp, hvk, hst, hlt⟩ := pathsFromFuel_props 36 ⟨0, 0, 0⟩ start_valid_v3 _ hmemFuel
  have h15640 : 15640 ≤ pads.length :=
    Nat.le_trans (all_valid_paths_v3_cert_ge_15640 hrp hvk hst hlt) hcost3
  refine ⟨seg, hlast, hmem, h15640, ?_, ?_⟩
  · intro hnot
    exact Nat.le_trans (non_skeleton_valid_paths_v3_cert_ge_21712 hrp hvk hst hlt hnot) hcost3
  · intro hleg hle
    by_cases heq : compressKeys seg = referencePath
    · exact heq
    · exfalso
      have hnot := romLegal_nonref_is_non_skeleton hmem hleg heq
      have h21712 := non_skeleton_valid_paths_v3_cert_ge_21712 hrp hvk hst hlt hnot
      omega

end NesMario.Bounds.VineAndPathBridge

/-! ## Axiom Audit -/

#print axioms NesMario.Bounds.VineAndPathBridge.vineRomCert_true
#print axioms NesMario.Bounds.VineAndPathBridge.vineRomConstants_eq
#print axioms NesMario.Bounds.VineAndPathBridge.vineIncCount_period4
#print axioms NesMario.Bounds.VineAndPathBridge.vineGrow_ge_190
#print axioms NesMario.Bounds.VineAndPathBridge.vineTile_ge_62
#print axioms NesMario.Bounds.VineAndPathBridge.vineClimb_ge_100
#print axioms NesMario.Bounds.VineAndPathBridge.vineAlt2_ge_314
#print axioms NesMario.Bounds.VineAndPathBridge.fourTwo_vine_dominated_rom
#print axioms NesMario.Bounds.VineAndPathBridge.fourTwo_vine_dominated_from_rom
#print axioms NesMario.Bounds.VineAndPathBridge.all_valid_paths_v3_alg_ge_15636
#print axioms NesMario.Bounds.VineAndPathBridge.non_skeleton_valid_paths_v3_alg_ge_21708
#print axioms NesMario.Bounds.VineAndPathBridge.non_skeleton_valid_paths_v3_conserv_ge_21709
#print axioms NesMario.Bounds.VineAndPathBridge.all_valid_paths_v3_cert_ge_15640
#print axioms NesMario.Bounds.VineAndPathBridge.non_skeleton_valid_paths_v3_cert_ge_21712
#print axioms NesMario.Bounds.VineAndPathBridge.non_skeleton_valid_paths_v3_zeroPipe_ge_18219
#print axioms NesMario.Bounds.VineAndPathBridge.ref_v3_with_room42_eq
#print axioms NesMario.Bounds.VineAndPathBridge.edgeCost_le_edgeCostV2
#print axioms NesMario.Bounds.VineAndPathBridge.minEdgeCost_v1_le_v2
#print axioms NesMario.Bounds.VineAndPathBridge.edgeCostV2_le_of_component
#print axioms NesMario.Bounds.VineAndPathBridge.flagpole_edgeComponent_of_parts
#print axioms NesMario.Bounds.VineAndPathBridge.pipe_intro_edgeComponent_of_parts
#print axioms NesMario.Bounds.VineAndPathBridge.pathCostV3Cert_le_of_components
#print axioms NesMario.Bounds.VineAndPathBridge.perEdgeCostObligation_v1_of_components
#print axioms NesMario.Bounds.VineAndPathBridge.onePlayer_noReset_romLegal_eq_reference_v3_of_components
#print axioms NesMario.Bounds.VineAndPathBridge.onePlayer_elim_v3_cert_of_components
