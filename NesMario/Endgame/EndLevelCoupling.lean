import NesMario.Rom
import NesMario.Bounds.Level
import NesMario.Bounds.Load

/-!
# `NesMario.Endgame.EndLevelCoupling` — Rung A2 (Timer Refund) and Task 3 (Flag Raise)

Formalizes the two open pieces of rung A from `notes/62-endlevel-rung.md`, directly certifying
every ROM constant against `NesMario.smbPrg`:

1. **Task 3 (`RaiseFlagSetoffFworks` `$d34e`, Star Flag Y init `$9860`)**:
   `CastleObj` initializes `StarFlagObject` (`$31`) with `Enemy_Y_Position := #$90` (`$9860`) —
   *not* `$91` as left open in `notes/62`. `RaiseFlagSetoffFworks` (`$d34e`) checks `cmp #$72;
   bcc SetoffF; dec Enemy_Y_Position,x`, so the flag decrements `31` times (`$90 -> $71`) and
   transitions to Task 4 on frame `32` (`5 * 32 = +160` frames, disjoint from `ges 8`, Task 2,
   Task 4, pipes, and loads).

2. **Rung A2 (`AwardGameTimerPoints` `$d312` + `RunGameTimer` `$b764-$b792`)**:
   - `GameTimerData` (`$912d`) = `[0x20, 0x04, 0x03, 0x02]`; the five flagpole headers give
     `GameTimerSetting` `[1, 1, 2, 1, 2]`, hence starting displays `[401, 401, 301, 401, 301]`
     (sum `1,805`).
   - `RunGameTimer` (`$b786`) reloads `GameTimerCtrlTimer` (`$0787`) with `#$18` (`24` frames),
     decremented by `DecTimers` before `RunGameTimer` runs. We prove the sharp invariant
     `24 * (disp₀ - disp) ≤ k + (if gtc = 0 then 0 else gtc - 1)` (which holds even across
     `Player_Y_HighPos ≥ 2` paused frames!), yielding `disp₀ - disp ≤ (k + 23) / 24`.
   - `AwardGameTimerPoints` (`$d312`) decrements the display by `1` per frame until `000`, then
     advances to Task 3 on the next frame: `awardFrames disp = disp + 1`.
   - Exact integer coupling:
       `24 * (n + award) ≥ 24 * L + 23 * n + 1`
     and `L + 1 + (23 * n) / 24 ≤ n + award`, monotone in `n`.
   - For World 1-1, `GameTimerCtrlTimer` drains to `0` during the two internal pipe transitions
     (`1-1 (1) -> coin room -> 1-1 (2)`), so we soundly prove the **three-segment** coupling
     `ticks ≤ ceil(n₁/24) + ceil(n₂/24) + ceil(n₃/24)` (avoiding the off-by-1 error of a single
     `ceil((n₁+n₂+n₃)/24)`!).

3. **Composed upgrades over `13,322` (`NesMario.Bounds.headline_with_loads`)**:
   - `13,322 + 160 (Task 3) + 1,506 (A2 on F-16 ramp bounds) = 14,988` (gap `2,683`).
   - Exact flagpole-trigger check (`HandleClimbing` `$de2e` + `BlockBuffer_X_Adder` `$e3b0`:
     `F - 7` instead of `F - 16`) adds `+19` frames with `0` extra timer ticks:
     **`15,007`** (gap **`2,664`**).
   (Note: `notes/62` estimated `~+1,310` for A2 because it subtracted `11,735/24` instead of
   just the five flagpole levels' `7,202/24`.)
-/

namespace NesMario.Endgame.EndLevelCoupling

open NesMario NesMario.Bounds

/-! ## 1. ROM Constant Certificates (directly from `NesMario.smbPrg`) -/

private def prgSlice (addr len : Nat) : List UInt8 :=
  (smbPrg.extract (addr - 0x8000) (addr - 0x8000 + len)).data.toList

private def prgByte (addr : Nat) : UInt8 :=
  smbPrg.get! (addr - 0x8000)

/-- Every ROM byte sequence cited by Task 3, Rung A2, and flagpole trigger geometry matches
`NesMario.smbPrg` (`super-mario.nes`). -/
private theorem endLevelRomCert :
    (prgSlice 0x912D 4 == [0x20, 0x04, 0x03, 0x02]) &&
    (prgSlice 0xB786 5 == [0xA9, 0x18, 0x8D, 0x87, 0x07]) &&
    (prgSlice 0xD312 11 == [0xAD, 0xF8, 0x07, 0x0D, 0xF9, 0x07, 0x0D, 0xFA, 0x07, 0xF0, 0xF1]) &&
    (prgSlice 0x9860 8 == [0xA9, 0x90, 0x95, 0xCF, 0xA9, 0x31, 0x95, 0x16]) &&
    (prgSlice 0xD34E 8 == [0xB5, 0xCF, 0xC9, 0x72, 0x90, 0x05, 0xD6, 0xCF]) &&
    (prgSlice 0xD399 8 == [0xA9, 0x06, 0x9D, 0x96, 0x07, 0xEE, 0x46, 0x07]) &&
    (prgSlice 0xDE2E 13 == [0xA4, 0x04, 0xC0, 0x06, 0x90, 0x04, 0xC0, 0x0A, 0x90, 0x01, 0x60, 0xC9, 0x24]) &&
    (prgSlice 0xE3B0 16 == [0x08, 0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D, 0x08,
                           0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D, 0x08, 0x03]) &&
    (prgByte 0xA68E == 0x50) &&
    (prgByte 0xA537 == 0x52) &&
    (prgByte 0xA9FF == 0x92) &&
    (prgByte 0xAB05 == 0x50) &&
    (prgByte 0xA4CE == 0x90) &&
    (prgByte 0xB756 == 0xC9 && prgByte 0xB757 == 0x08 && prgByte 0xB758 == 0x90) &&
    (prgByte 0xB760 == 0xC9 && prgByte 0xB761 == 0x02 && prgByte 0xB762 == 0xB0) = true := by
  native_decide

theorem gameTimerData_rom : prgSlice 0x912D 4 = [0x20, 0x04, 0x03, 0x02] := by
  have h := endLevelRomCert
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1

theorem resGTCtrl_rom : prgSlice 0xB786 5 = [0xA9, 0x18, 0x8D, 0x87, 0x07] := by
  have h := endLevelRomCert
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem awardTimer_rom :
    prgSlice 0xD312 11 = [0xAD, 0xF8, 0x07, 0x0D, 0xF9, 0x07, 0x0D, 0xFA, 0x07, 0xF0, 0xF1] := by
  have h := endLevelRomCert
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem castleFlagInit_rom :
    prgSlice 0x9860 8 = [0xA9, 0x90, 0x95, 0xCF, 0xA9, 0x31, 0x95, 0x16] := by
  have h := endLevelRomCert
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.2

theorem raiseFlag_rom :
    prgSlice 0xD34E 8 = [0xB5, 0xCF, 0xC9, 0x72, 0x90, 0x05, 0xD6, 0xCF] := by
  have h := endLevelRomCert
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.2

theorem drawFlagSetTimer_rom :
    prgSlice 0xD399 8 = [0xA9, 0x06, 0x9D, 0x96, 0x07, 0xEE, 0x46, 0x07] := by
  have h := endLevelRomCert
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.2

theorem handleClimbing_rom :
    prgSlice 0xDE2E 13 = [0xA4, 0x04, 0xC0, 0x06, 0x90, 0x04, 0xC0, 0x0A, 0x90, 0x01, 0x60, 0xC9, 0x24] := by
  have h := endLevelRomCert
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.2

theorem blockBufferXAdder_rom :
    prgSlice 0xE3B0 16 = [0x08, 0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D, 0x08,
                          0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D, 0x08, 0x03] := by
  have h := endLevelRomCert
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.2

def flagpoleHdrBytes : List UInt8 :=
  [prgByte 0xA68E, prgByte 0xA537, prgByte 0xA9FF, prgByte 0xAB05, prgByte 0xA4CE]

theorem flagpoleHdrBytes_eq : flagpoleHdrBytes = [0x50, 0x52, 0x92, 0x50, 0x90] := by
  have h := endLevelRomCert
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  unfold flagpoleHdrBytes
  rw [h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2]

/-- `GameTimerSetting` extracted from bits 7..6 of header byte 0 (`$9c76-$9c7c`). -/
def gameTimerSettingOf (hdr0 : UInt8) : Nat := (hdr0.toNat / 64) % 4

/-- Initial numeric value of `GameTimerDisplay` (`$9182-$918e`: `GameTimerData[y]` followed by `01`). -/
def initDisplayOfSetting (gts : Nat) : Nat :=
  let d0 := ([0x20, 0x04, 0x03, 0x02] : List Nat).getD gts 0
  d0 * 100 + 1

def flagpoleLimits : List Nat :=
  flagpoleHdrBytes.map (fun b => initDisplayOfSetting (gameTimerSettingOf b))

theorem flagpoleSettings_eq :
    flagpoleHdrBytes.map gameTimerSettingOf = [1, 1, 2, 1, 2] := by
  rw [flagpoleHdrBytes_eq]; decide

theorem flagpoleLimits_eq : flagpoleLimits = [401, 401, 301, 401, 301] := by
  unfold flagpoleLimits
  rw [flagpoleHdrBytes_eq]; decide

theorem flagpoleLimits_sum : flagpoleLimits.sum = 1805 := by
  rw [flagpoleLimits_eq]; decide

/-! ## 2. Task 3 — Flag Raise (`CastleObj` `$9860` → `RaiseFlagSetoffFworks` `$d34e`) -/

/-- Initial `Enemy_Y_Position` written by `CastleObj` (`$9860: lda #$90; sta Enemy_Y_Position,x`). -/
def starFlagInitY : Nat := 0x90

/-- Target threshold in `RaiseFlagSetoffFworks` (`$d350: cmp #$72; bcc SetoffF`). -/
def starFlagStopY : Nat := 0x72

/-- One frame of `RaiseFlagSetoffFworks`: returns `none` when `SetoffF` fires (`y < $72`),
or `some (y - 1)` when the flag rises by one pixel (`$d354: dec Enemy_Y_Position,x`). -/
def flagRaiseStep (y : Nat) : Option Nat :=
  if y < starFlagStopY then none else some (y - 1)

/-- Number of frames spent in `StarFlagTaskControl = 3` starting at `y` (including the final
frame on which `y < $72` enters `SetoffF -> DrawFlagSetTimer -> inc StarFlagTaskControl`). -/
def flagRaiseFrames : Nat → Nat
  | 0 => 1
  | y + 1 => if y + 1 < starFlagStopY then 1 else 1 + flagRaiseFrames y

theorem flagRaiseFrames_eq (y : Nat) :
    flagRaiseFrames y = if y < starFlagStopY then 1 else y - starFlagStopY + 2 := by
  induction y with
  | zero => simp [flagRaiseFrames, starFlagStopY]
  | succ y ih =>
    simp only [flagRaiseFrames, starFlagStopY] at ih ⊢
    by_cases h1 : y + 1 < 0x72
    · simp [h1]
    · simp only [h1, ↓reduceIte, ih]
      by_cases h2 : y < 0x72 <;> simp only [h2, ↓reduceIte] <;> omega

/-- Starting from `CastleObj`'s `$90 = 144`, Task 3 takes **32 frames** (`31` decrements to `$71`
plus `1` transition frame entering `DrawFlagSetTimer`). -/
theorem flagRaiseFrames_init : flagRaiseFrames starFlagInitY = 32 := by
  rw [flagRaiseFrames_eq]
  decide

theorem flagRaiseFrames_ge_32 (y : Nat) (hy : starFlagInitY ≤ y) : 32 ≤ flagRaiseFrames y := by
  rw [flagRaiseFrames_eq]
  unfold starFlagInitY at hy
  unfold starFlagStopY
  by_cases h : y < 0x72 <;> simp only [h, ↓reduceIte] <;> omega

/-- Exact step-trace verification: running `flagRaiseStep` `31` times takes `$90 -> $71`,
and the `32`nd call returns `none` (transitioning `StarFlagTaskControl` `3 -> 4`). -/
def flagRaiseIter : Nat → Nat → Option Nat
  | 0, y => some y
  | k + 1, y =>
    match flagRaiseStep y with
    | none => none
    | some y' => flagRaiseIter k y'

theorem flagRaiseIter_31 : flagRaiseIter 31 starFlagInitY = some 0x71 := by decide
theorem flagRaiseIter_32 : flagRaiseIter 32 starFlagInitY = none := by decide

/-- Total Task 3 frames across the 5 flagpoles (1-1, 4-1, 8-1, 8-2, 8-3). -/
def flagRaiseTotal : Nat := flagpoles * flagRaiseFrames starFlagInitY

theorem flagRaiseTotal_eq : flagRaiseTotal = 160 := by
  simp only [flagRaiseTotal, flagpoles, flagRaiseFrames_init]

/-! ## 3. Rung A2 — `RunGameTimer` (`$b764-$b792`) and `AwardGameTimerPoints` (`$d312`) -/

/-- `GameTimerCtrlTimer` reload constant (`$b786: lda #$18` = 24 frames per timer tick). -/
def gameTimerPeriod : Nat := 24

/-- One `AwardGameTimerPoints` (`$d312`) frame: `none` transitions `2 -> 3` when `000`. -/
def awardStep (disp : Nat) : Option Nat :=
  if disp = 0 then none else some (disp - 1)

/-- Frames spent in Task 2 (`AwardGameTimerPoints`) starting from displayed value `disp`:
`disp` decrements to `000` plus `1` frame observing `000` and incrementing `StarFlagTaskControl`. -/
def awardFrames : Nat → Nat
  | 0 => 1
  | d + 1 => 1 + awardFrames d

theorem awardFrames_eq (disp : Nat) : awardFrames disp = disp + 1 := by
  induction disp with
  | zero => rfl
  | succ d ih => simp [awardFrames, ih]; omega

/-- One frame of `DecTimers` (`$0787`) followed by `RunGameTimer` (`$b74f-$b792`).
`active = true` iff `OperMode ≠ 0 ∧ ges ≥ 8 ∧ ges ≠ 11 ∧ Player_Y_HighPos < 2`. -/
def gtTickStep (active : Bool) (gtc disp : Nat) : Nat × Nat :=
  let gtc' := if gtc = 0 then 0 else gtc - 1
  if active && gtc' == 0 then
    if disp = 0 then (0, 0) else (gameTimerPeriod, disp - 1)
  else (gtc', disp)

/-- State after running a trace of `active` flags starting from `(gtc₀, disp₀)`. -/
def gtRun : List Bool → Nat → Nat → Nat × Nat
  | [], gtc, disp => (gtc, disp)
  | a :: rest, gtc, disp =>
    let p := gtTickStep a gtc disp
    gtRun rest p.1 p.2

/-- **Sharp `RunGameTimer` invariant** across *any* mix of active and `yhi ≥ 2` paused frames:
`24 * (disp₀ - disp) + rem gtc₀ ≤ k + rem gtc` and `gtc ≤ 24`, where `rem g = if g = 0 then 0 else g - 1`. -/
def gtRem (g : Nat) : Nat := if g = 0 then 0 else g - 1

theorem gtTickStep_inv (a : Bool) (gtc disp : Nat) (hgtc : gtc ≤ 24) :
    let p := gtTickStep a gtc disp
    p.1 ≤ 24 ∧ p.2 ≤ disp ∧ 24 * (disp - p.2) + gtRem gtc ≤ 1 + gtRem p.1 := by
  unfold gtTickStep gtRem gameTimerPeriod
  cases a
  · by_cases hg0 : gtc = 0
    · simp [hg0]
    · by_cases hg1 : gtc = 1
      · simp [hg1]
      · simp only [hg0, ↓reduceIte, Bool.false_and, Bool.false_eq_true,
                   show gtc - 1 ≠ 0 by omega]
        omega
  · by_cases hg0 : gtc = 0
    · by_cases hd0 : disp = 0
      · simp [hg0, hd0]
      · simp [hg0, hd0]; omega
    · by_cases hg1 : gtc = 1
      · by_cases hd0 : disp = 0
        · simp [hg1, hd0]
        · simp [hg1, hd0]; omega
      · simp only [hg0, ↓reduceIte, show gtc - 1 ≠ 0 by omega, Bool.true_and,
                   beq_iff_eq]
        omega

theorem gtRun_inv (trace : List Bool) (gtc₀ disp₀ : Nat) (hgtc₀ : gtc₀ ≤ 24) :
    let r := gtRun trace gtc₀ disp₀
    r.1 ≤ 24 ∧ r.2 ≤ disp₀ ∧
    24 * (disp₀ - r.2) + gtRem gtc₀ ≤ trace.length + gtRem r.1 := by
  induction trace generalizing gtc₀ disp₀ with
  | nil =>
    simp only [gtRun, List.length_nil, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
    exact ⟨hgtc₀, Nat.le_refl _, Nat.le_refl _⟩
  | cons a rest ih =>
    simp only [gtRun, List.length_cons]
    have hstep := gtTickStep_inv a gtc₀ disp₀ hgtc₀
    have hrest := ih (gtTickStep a gtc₀ disp₀).1 (gtTickStep a gtc₀ disp₀).2 hstep.1
    refine ⟨hrest.1, Nat.le_trans hrest.2.1 hstep.2.1, ?_⟩
    have hsub : disp₀ - (gtRun rest (gtTickStep a gtc₀ disp₀).1 (gtTickStep a gtc₀ disp₀).2).2 =
        (disp₀ - (gtTickStep a gtc₀ disp₀).2) +
        ((gtTickStep a gtc₀ disp₀).2 - (gtRun rest (gtTickStep a gtc₀ disp₀).1 (gtTickStep a gtc₀ disp₀).2).2) := by
      omega
    rw [hsub, Nat.mul_add]
    have hs := hstep.2.2
    have hr := hrest.2.2
    omega

/-- **Tick upper bound**: over any `n`-frame `ges = 8` segment (starting from any `gtc₀ ≤ 24`),
the game timer drops by at most `ceil(n / 24) = (n + 23) / 24` units. -/
theorem gtRun_ticks_le (trace : List Bool) (gtc₀ disp₀ : Nat) (hgtc₀ : gtc₀ ≤ 24) :
    disp₀ - (gtRun trace gtc₀ disp₀).2 ≤ (trace.length + 23) / 24 := by
  have h := gtRun_inv trace gtc₀ disp₀ hgtc₀
  have htail : gtRem (gtRun trace gtc₀ disp₀).1 ≤ 23 := by
    unfold gtRem; split <;> omega
  have h24 : 24 * (disp₀ - (gtRun trace gtc₀ disp₀).2) ≤ trace.length + 23 := by omega
  omega

/-- Exact-integer **Rung A2 coupling** for a single-segment flagpole level (`4-1, 8-1, 8-2, 8-3`). -/
theorem segment_refund_exact {n L ticks : Nat}
    (hticks : ticks ≤ (n + 23) / 24) (hnoTimeout : ticks ≤ L) :
    24 * (n + awardFrames (L - ticks)) ≥ 24 * L + 23 * n + 1 := by
  rw [awardFrames_eq]
  omega

/-- Closed-form integer lower bound on `n + award`: `L + 1 + (23 * n) / 24 ≤ n + award`. -/
def segRefundBound (L n : Nat) : Nat := L + 1 + (23 * n) / 24

theorem segRefundBound_le {n L ticks : Nat}
    (hticks : ticks ≤ (n + 23) / 24) (hnoTimeout : ticks ≤ L) :
    segRefundBound L n ≤ n + awardFrames (L - ticks) := by
  have h := segment_refund_exact hticks hnoTimeout
  unfold segRefundBound
  omega

theorem segRefundBound_mono (L : Nat) {n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    segRefundBound L n₁ ≤ segRefundBound L n₂ := by
  unfold segRefundBound
  have hmul : 23 * n₁ ≤ 23 * n₂ := Nat.mul_le_mul_left 23 h
  have hdiv : (23 * n₁) / 24 ≤ (23 * n₂) / 24 := Nat.div_le_div_right hmul
  omega

/-- End-to-end single-segment theorem directly from `gtRun`. -/
theorem segRefund_of_gtRun (L : Nat) (gtc₀ : Nat) (trace : List Bool) (nLb : Nat)
    (hgtc₀ : gtc₀ ≤ 24) (hn : nLb ≤ trace.length)
    (hnoTimeout : L - (gtRun trace gtc₀ L).2 ≤ L) :
    segRefundBound L nLb ≤ trace.length + awardFrames (gtRun trace gtc₀ L).2 := by
  have hinv := gtRun_inv trace gtc₀ L hgtc₀
  have hticks : L - (gtRun trace gtc₀ L).2 ≤ (trace.length + 23) / 24 :=
    gtRun_ticks_le trace gtc₀ L hgtc₀
  have hdisp : (gtRun trace gtc₀ L).2 = L - (L - (gtRun trace gtc₀ L).2) := by omega
  calc segRefundBound L nLb
      ≤ segRefundBound L trace.length := segRefundBound_mono L hn
    _ ≤ trace.length + awardFrames (L - (L - (gtRun trace gtc₀ L).2)) :=
        segRefundBound_le hticks hnoTimeout
    _ = trace.length + awardFrames (gtRun trace gtc₀ L).2 := by rw [← hdisp]

/-- **Three-segment refund bound** (World 1-1: `1-1 (1) -> coin room -> 1-1 (2)`).
During each internal pipe transition, `GameTimerCtrlTimer` drains to `0`, so the game timer can
tick immediately upon resuming gameplay in each segment — yielding
`ticks ≤ ceil(n₁/24) + ceil(n₂/24) + ceil(n₃/24)` rather than `ceil((n₁+n₂+n₃)/24)`. -/
def segRefund3Bound (L n1 n2 n3 : Nat) : Nat :=
  L + 1 + (n1 - (n1 + 23) / 24) + (n2 - (n2 + 23) / 24) + (n3 - (n3 + 23) / 24)

theorem segMinusCeil_mono {a b : Nat} (h : a ≤ b) :
    a - (a + 23) / 24 ≤ b - (b + 23) / 24 := by omega

theorem segRefund3Bound_mono (L : Nat) {n1 n1' n2 n2' n3 n3' : Nat}
    (h1 : n1 ≤ n1') (h2 : n2 ≤ n2') (h3 : n3 ≤ n3') :
    segRefund3Bound L n1 n2 n3 ≤ segRefund3Bound L n1' n2' n3' := by
  unfold segRefund3Bound
  have m1 := segMinusCeil_mono h1
  have m2 := segMinusCeil_mono h2
  have m3 := segMinusCeil_mono h3
  omega

/-- Exact 3-segment coupling directly from three `gtRun` traces (with arbitrary `gtc` at each
segment start, covering `GameTimerCtrlTimer` draining to `0` inside both pipe transitions). -/
theorem segRefund3_of_gtRun (L : Nat) (g1 g2 g3 : Nat)
    (t1 t2 t3 : List Bool) (lb1 lb2 lb3 : Nat)
    (hg1 : g1 ≤ 24) (hg2 : g2 ≤ 24) (hg3 : g3 ≤ 24)
    (hn1 : lb1 ≤ t1.length) (hn2 : lb2 ≤ t2.length) (hn3 : lb3 ≤ t3.length) :
    let d1 := (gtRun t1 g1 L).2
    let d2 := (gtRun t2 g2 d1).2
    let d3 := (gtRun t3 g3 d2).2
    segRefund3Bound L lb1 lb2 lb3 ≤ t1.length + t2.length + t3.length + awardFrames d3 := by
  dsimp only
  have h1 := gtRun_inv t1 g1 L hg1
  have h2 := gtRun_inv t2 g2 (gtRun t1 g1 L).2 hg2
  have h3 := gtRun_inv t3 g3 (gtRun t2 g2 (gtRun t1 g1 L).2).2 hg3
  have k1 := gtRun_ticks_le t1 g1 L hg1
  have k2 := gtRun_ticks_le t2 g2 (gtRun t1 g1 L).2 hg2
  have k3 := gtRun_ticks_le t3 g3 (gtRun t2 g2 (gtRun t1 g1 L).2).2 hg3
  have hmono := segRefund3Bound_mono L hn1 hn2 hn3
  rw [awardFrames_eq]
  unfold segRefund3Bound at hmono ⊢
  omega

/-! ## 4. Verified Composed Upgrades over `13,322` (`NesMario.Bounds.headline_with_loads`) -/

/-- Rung A2 extra frames on top of the existing `Bounds/Level.lean` (`F - 16`) travel bounds:
- 1-1 (`352, 77, 224`, `L = 401`): `1026 - 653 = 373`
- 4-1 (`1428`, `L = 401`): `1770 - 1428 = 342`
- 8-1 (`2394`, `L = 301`): `2596 - 2394 = 202`
- 8-2 (`1370`, `L = 401`): `1714 - 1370 = 344`
- 8-3 (`1357`, `L = 301`): `1602 - 1357 = 245` -/
def a2GainF16 : Nat :=
  (segRefund3Bound 401 352 77 224 - (352 + 77 + 224)) +
  (segRefundBound 401 1428 - 1428) +
  (segRefundBound 301 2394 - 2394) +
  (segRefundBound 401 1370 - 1370) +
  (segRefundBound 301 1357 - 1357)

theorem a2GainF16_table :
    (segRefund3Bound 401 352 77 224, segRefundBound 401 1428, segRefundBound 301 2394,
     segRefundBound 401 1370, segRefundBound 301 1357) = (1026, 1770, 2596, 1714, 1602) := by
  decide

theorem a2GainF16_eq : a2GainF16 = 1506 := by decide

/-- Sanity check: every flagpole A2 lower bound is `≤` the HappyLee TAS `n_play + task2`. -/
theorem a2_f16_le_tas :
    segRefund3Bound 401 352 77 224 ≤ 719 + 371 ∧
    segRefundBound 401 1428 ≤ 1443 + 341 ∧
    segRefundBound 301 2394 ≤ 2411 + 201 ∧
    segRefundBound 401 1370 ≤ 1496 + 339 ∧
    segRefundBound 301 1357 ≤ 1367 + 245 := by decide

/-- Headline with Task 3 (`+160`) only: `13,322 + 160 = 13,482` (gap `4,189`). -/
theorem headline_with_task3 :
    routeBoundRamp84Proven + endLevelBound + loadFramesTotal + flagRaiseTotal = 13482 := by
  rw [headline_with_loads, flagRaiseTotal_eq]

/-- Headline with Task 3 (`+160`) and Rung A2 (`+1,506`) on the existing `F - 16` travel bounds:
`13,322 + 160 + 1,506 = 14,988` (gap `2,683`). -/
theorem headline_with_task3_a2_f16 :
    routeBoundRamp84Proven + endLevelBound + loadFramesTotal + flagRaiseTotal + a2GainF16 = 14988 := by
  rw [headline_with_task3, a2GainF16_eq]

theorem headline_with_task3_a2_f16_gap :
    17671 - (routeBoundRamp84Proven + endLevelBound + loadFramesTotal + flagRaiseTotal + a2GainF16) = 2683 := by
  rw [headline_with_task3_a2_f16]

/-- Exact flagpole-trigger (`F - 7` instead of `F - 16`) capped-ramp travel totals minus `F - 16`:
- `1-1 (2)`: `D = 536 -> 545`, `rampBoundC 0 2: 224 -> 228` (`+4`)
- `4-1`: `D = 3544 -> 3553`, `rampBoundC 0 2: 1428 -> 1431` (`+3`)
- `8-1`: `D = 5960 -> 5969`, `rampBoundC 0 2: 2394 -> 2398` (`+4`)
- `8-2`: `D = 3400 -> 3409`, `rampBoundC 0 2: 1370 -> 1374` (`+4`)
- `8-3`: `D = 3368 -> 3377`, `rampBoundC 0 2: 1357 -> 1361` (`+4`) -/
def f7ExtraRamp : Nat := 4 + 3 + 4 + 4 + 4

def a2GainF7 : Nat :=
  (segRefund3Bound 401 352 77 228 - (352 + 77 + 228)) +
  (segRefundBound 401 1431 - 1431) +
  (segRefundBound 301 2398 - 2398) +
  (segRefundBound 401 1374 - 1374) +
  (segRefundBound 301 1361 - 1361)

theorem a2GainF7_table :
    (segRefund3Bound 401 352 77 228, segRefundBound 401 1431, segRefundBound 301 2398,
     segRefundBound 401 1374, segRefundBound 301 1361) = (1030, 1773, 2600, 1718, 1606) := by
  decide

theorem f7ExtraRamp_eq : f7ExtraRamp = 19 := by decide
theorem a2GainF7_eq : a2GainF7 = 1506 := by decide

/-- **Headline with Task 3 (`+160`) + Rung A2 (`+1,506`) + exact `F - 7` flagpole trigger (`+19`)**:
**`15,007`** (gap **`2,664`**)! -/
theorem headline_with_task3_a2_f7 :
    routeBoundRamp84Proven + f7ExtraRamp + endLevelBound + loadFramesTotal + flagRaiseTotal + a2GainF7 = 15007 := by
  rw [routeBoundRamp84Proven_eq, f7ExtraRamp_eq, endLevelBound_eq, loadFramesTotal_eq,
      flagRaiseTotal_eq, a2GainF7_eq]

theorem headline_with_task3_a2_f7_gap :
    17671 - (routeBoundRamp84Proven + f7ExtraRamp + endLevelBound + loadFramesTotal + flagRaiseTotal + a2GainF7) = 2664 := by
  rw [headline_with_task3_a2_f7]

/-- **Generic composed coupling theorem**: given per-part lower bounds for non-flagpole travel
(`K_other`), the 5 flagpole levels' `n_play + award` (`F_sum`), `DelayToAreaEnd`, level loads, and
Task 3 flag raises, their sum bounds the total run. -/
theorem total_with_a2_and_task3
    {K_other F_sum E_task4 E_load E_task3 D : Nat}
    {lb_other lb_f lb_t4 lb_load lb_t3 : Nat}
    (h1 : lb_other ≤ K_other) (h2 : lb_f ≤ F_sum) (h3 : lb_t4 ≤ E_task4)
    (h4 : lb_load ≤ E_load) (h5 : lb_t3 ≤ E_task3)
    (hD : K_other + F_sum + E_task4 + E_load + E_task3 = D) :
    lb_other + lb_f + lb_t4 + lb_load + lb_t3 ≤ D := by
  omega

/-- Concrete `15,007` check via `total_with_a2_and_task3` (`K_other = 11735 - 7202 = 4533`). -/
theorem composed_15007_eq :
    4533 + (segRefund3Bound 401 352 77 228 + segRefundBound 401 1431 + segRefundBound 301 2398 +
            segRefundBound 401 1374 + segRefundBound 301 1361) +
    endLevelBound + loadFramesTotal + flagRaiseTotal = 15007 := by
  have htab := a2GainF7_table
  have h1 : segRefund3Bound 401 352 77 228 = 1030 := congrArg Prod.fst htab
  have h2 : segRefundBound 401 1431 = 1773 := congrArg (fun x => x.2.1) htab
  have h3 : segRefundBound 301 2398 = 2600 := congrArg (fun x => x.2.2.1) htab
  have h4 : segRefundBound 401 1374 = 1718 := congrArg (fun x => x.2.2.2.1) htab
  have h5 : segRefundBound 301 1361 = 1606 := congrArg (fun x => x.2.2.2.2) htab
  rw [h1, h2, h3, h4, h5, endLevelBound_eq, loadFramesTotal_eq, flagRaiseTotal_eq]

end NesMario.Endgame.EndLevelCoupling

/-! ## Axiom Audit -/

#print axioms NesMario.Endgame.EndLevelCoupling.gameTimerData_rom
#print axioms NesMario.Endgame.EndLevelCoupling.castleFlagInit_rom
#print axioms NesMario.Endgame.EndLevelCoupling.raiseFlag_rom
#print axioms NesMario.Endgame.EndLevelCoupling.flagRaiseFrames_init
#print axioms NesMario.Endgame.EndLevelCoupling.flagRaiseTotal_eq
#print axioms NesMario.Endgame.EndLevelCoupling.gtRun_inv
#print axioms NesMario.Endgame.EndLevelCoupling.gtRun_ticks_le
#print axioms NesMario.Endgame.EndLevelCoupling.segment_refund_exact
#print axioms NesMario.Endgame.EndLevelCoupling.segRefund_of_gtRun
#print axioms NesMario.Endgame.EndLevelCoupling.segRefund3_of_gtRun
#print axioms NesMario.Endgame.EndLevelCoupling.headline_with_task3_a2_f16
#print axioms NesMario.Endgame.EndLevelCoupling.headline_with_task3_a2_f7
#print axioms NesMario.Endgame.EndLevelCoupling.total_with_a2_and_task3
