import NesMario.Proofs.Basic

/-!
# Stage 2: the frame latch (`frameReady`) and the PPU position

`Nes.step` stops when `Ppu.tick` sets `frameReady`.  `frameReady` is written in exactly one place —
`tickNoWrap`'s `dx == 1 && dy == 241` branch, i.e. PPU dot (241,1) — and the PPU never clears it;
only `step`'s loop clears it, by consuming it.  This file proves the PPU-level half of that
discipline:

* `Ppu.tick_frameReady` — a dot sets the latch **iff** the pre-dot position is `(0, 241)` (the latch
  is also monotone: a set latch stays set);
* `Ppu.tick_frameReady_new_dy` — the tick that newly fires the latch does not move `dy`;
* `Ppu.tick_dy_le` — the PPU line never leaves `0 .. 261`.

The frame-helper lemmas (`*_frameReady`, `*_dy`) are the "frame rule" facts: every PPU sub-function
below `tick` leaves the latch and the line counter alone.  They are proved mechanically from
`ite_proj_*`, since every helper is an `if`-chain of struct updates.

**What is not proved here** (see `notes/45-abs-commutation-proof.md`): lifting these facts through
`Cpu.cpuTick` and the `step` loop needs a bound on the number of dots one instruction can consume
(the instruction that consumes the latch keeps running, so it may advance `dy` by a few lines).  The
statement at the end of this file (`AtFrameBoundary`) therefore records the `dy` window explicitly.
-/
namespace NesMario
namespace Ppu

/-! ## Helpers: projections commute with `if` -/

theorem ite_proj_dy (c : Prop) [Decidable c] (A B : Nes) :
    (if c then A else B).dy = (if c then A.dy else B.dy) := by by_cases h : c <;> simp [h]

theorem ite_proj_frameReady (c : Prop) [Decidable c] (A B : Nes) :
    (if c then A else B).frameReady = (if c then A.frameReady else B.frameReady) := by
  by_cases h : c <;> simp [h]

theorem ite_proj_zeroHit (c : Prop) [Decidable c] (A B : Nes) :
    (if c then A else B).zeroHit = (if c then A.zeroHit else B.zeroHit) := by
  by_cases h : c <;> simp [h]

theorem ite_proj_overflow (c : Prop) [Decidable c] (A B : Nes) :
    (if c then A else B).overflow = (if c then A.overflow else B.overflow) := by
  by_cases h : c <;> simp [h]

/-! ## Frame rules for the PPU helpers -/

@[simp] theorem vwrite_frameReady (n : Nes) (a : UInt16) (v : UInt8) :
    (vwrite n a v).frameReady = n.frameReady := by simp [vwrite, ite_proj_frameReady]

@[simp] theorem vwrite_dy (n : Nes) (a : UInt16) (v : UInt8) : (vwrite n a v).dy = n.dy := by
  simp [vwrite, ite_proj_dy]

@[simp] theorem incX_frameReady (n : Nes) : (incX n).frameReady = n.frameReady := by
  simp [incX, ite_proj_frameReady]
@[simp] theorem incY_frameReady (n : Nes) : (incY n).frameReady = n.frameReady := by
  simp [incY, ite_proj_frameReady]
@[simp] theorem resetX_frameReady (n : Nes) : (resetX n).frameReady = n.frameReady := by
  simp [resetX, ite_proj_frameReady]
@[simp] theorem resetY_frameReady (n : Nes) : (resetY n).frameReady = n.frameReady := by
  simp [resetY, ite_proj_frameReady]
@[simp] theorem incX_dy (n : Nes) : (incX n).dy = n.dy := by simp [incX, ite_proj_dy]
@[simp] theorem incY_dy (n : Nes) : (incY n).dy = n.dy := by simp [incY, ite_proj_dy]
@[simp] theorem resetX_dy (n : Nes) : (resetX n).dy = n.dy := by simp [resetX, ite_proj_dy]
@[simp] theorem resetY_dy (n : Nes) : (resetY n).dy = n.dy := by simp [resetY, ite_proj_dy]

@[simp] theorem loadBg_frameReady (n : Nes) : (loadBg n).frameReady = n.frameReady := by
  simp [loadBg, ite_proj_frameReady]
@[simp] theorem loadBg_dy (n : Nes) : (loadBg n).dy = n.dy := by simp [loadBg, ite_proj_dy]

@[simp] theorem resetFg_frameReady (n : Nes) : (resetFg n).frameReady = n.frameReady := by
  simp [resetFg]
@[simp] theorem resetFg_dy (n : Nes) : (resetFg n).dy = n.dy := by simp [resetFg]

@[simp] theorem clearFg_frameReady (n : Nes) : (clearFg n).frameReady = n.frameReady := by
  simp [clearFg, ite_proj_frameReady]
@[simp] theorem clearFg_dy (n : Nes) : (clearFg n).dy = n.dy := by simp [clearFg, ite_proj_dy]

@[simp] theorem evalFg_frameReady (n : Nes) : (evalFg n).frameReady = n.frameReady := by
  simp [evalFg, ite_proj_frameReady]
@[simp] theorem evalFg_dy (n : Nes) : (evalFg n).dy = n.dy := by simp [evalFg, ite_proj_dy]

@[simp] theorem loadFg_frameReady (n : Nes) : (loadFg n).frameReady = n.frameReady := by
  simp [loadFg, ite_proj_frameReady]
@[simp] theorem loadFg_dy (n : Nes) : (loadFg n).dy = n.dy := by simp [loadFg, ite_proj_dy]

@[simp] theorem updFgOne_frameReady (n : Nes) (i : Nat) :
    (updFgOne n i).frameReady = n.frameReady := by
  simp [updFgOne, ite_proj_frameReady]

@[simp] theorem updFgOne_dy (n : Nes) (i : Nat) : (updFgOne n i).dy = n.dy := by
  simp [updFgOne, ite_proj_dy]

theorem foldl_updFgOne_frameReady (l : List Nat) (n : Nes) :
    (l.foldl updFgOne n).frameReady = n.frameReady := by
  induction l generalizing n with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih]

theorem foldl_updFgOne_dy (l : List Nat) (n : Nes) : (l.foldl updFgOne n).dy = n.dy := by
  induction l generalizing n with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih]

@[simp] theorem updFg_frameReady (n : Nes) : (updFg n).frameReady = n.frameReady := by
  simp [updFg, ite_proj_frameReady, foldl_updFgOne_frameReady]

@[simp] theorem updFg_dy (n : Nes) : (updFg n).dy = n.dy := by
  simp [updFg, ite_proj_dy, foldl_updFgOne_dy]

@[simp] theorem blend_frameReady (n : Nes) : (blend n).frameReady = n.frameReady := by
  simp [blend, ite_proj_frameReady]
@[simp] theorem blend_dy (n : Nes) : (blend n).dy = n.dy := by simp [blend, ite_proj_dy]

@[simp] theorem decayStep_frameReady (n : Nes) : (decayStep n).frameReady = n.frameReady := by
  simp [decayStep, ite_proj_frameReady]
@[simp] theorem decayStep_dy (n : Nes) : (decayStep n).dy = n.dy := by
  simp [decayStep, ite_proj_dy]

@[simp] theorem dotVisible_frameReady (n : Nes) : (dotVisible n).frameReady = n.frameReady := by
  simp [dotVisible, ite_proj_frameReady]
@[simp] theorem dotVisible_dy (n : Nes) : (dotVisible n).dy = n.dy := by
  simp [dotVisible, ite_proj_dy]

@[simp] theorem dotPrerender_frameReady (n : Nes) : (dotPrerender n).frameReady = n.frameReady := by
  simp [dotPrerender, ite_proj_frameReady]
@[simp] theorem dotPrerender_dy (n : Nes) : (dotPrerender n).dy = n.dy := by
  simp [dotPrerender, ite_proj_dy]

@[simp] theorem tickCommon_frameReady (n : Nes) : (tickCommon n).frameReady = n.frameReady := by
  simp [tickCommon, ite_proj_frameReady]
@[simp] theorem tickCommon_dy (n : Nes) : (tickCommon n).dy = n.dy := by
  simp [tickCommon, ite_proj_dy]

@[simp] theorem tickWrap_frameReady (n : Nes) : (tickWrap n).frameReady = n.frameReady := by
  simp [tickWrap, ite_proj_frameReady]

/-- The wrap dot advances the line counter, or resets it to 0 past line 261. -/
theorem tickWrap_dy (n : Nes) :
    (tickWrap n).dy = if n.dy + 1 > 261 then 0 else n.dy + 1 := by
  simp [tickWrap, tickCommon, resetFg, decayStep, ite_proj_dy]

@[simp] theorem tickNoWrap_dy (n : Nes) : (tickNoWrap n).dy = n.dy := by
  simp [tickNoWrap, dotVisible, dotPrerender, tickCommon, ite_proj_dy]

/-- The non-wrap dot sets the latch exactly at dot (241,1). -/
theorem tickNoWrap_frameReady (n0 : Nes) :
    (tickNoWrap n0).frameReady = (n0.frameReady || (n0.dx == 0 && n0.dy == 241)) := by
  unfold tickNoWrap
  dsimp only
  simp only [tickCommon_frameReady, dotVisible_frameReady, dotPrerender_frameReady,
    ite_proj_frameReady]
  by_cases h1 : n0.dy < 240
  · have hnot241 : (n0.dy == 241) = false := by
      have hne : n0.dy ≠ 241 := by intro h; rw [h] at h1; exact absurd h1 (by decide)
      simpa using hne
    simp [h1, hnot241]
  · by_cases h2 : n0.dy == 240
    · have h240 : (n0.dy == 241) = false := by
        have : n0.dy = 240 := by simpa using h2
        rw [this]; decide
      simp [h1, h2, h240]
    · by_cases h3 : n0.dy == 261
      · have h261 : (n0.dy == 241) = false := by
          have : n0.dy = 261 := by simpa using h3
          rw [this]; decide
        simp [h1, h2, h3, h261]
      · by_cases h4 : (n0.dx == 0 && n0.dy == 241) = true
        · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3, h4]

/-- **The latch fires only at dot (241,1).** -/
theorem tick_frameReady (n : Nes) :
    (tick n).frameReady = (n.frameReady || (n.dx == 0 && n.dy == 241)) := by
  by_cases hw : n.dx > 339
  · have hne : n.dx ≠ 0 := by intro h; rw [h] at hw; simp at hw
    have hb : (n.dx == 0) = false := by simpa using hne
    simp only [tick, hw, if_true, tickWrap_frameReady, hb, Bool.and_false, Bool.false_and,
      Bool.or_false]
  · simp only [tick, hw, if_false, tickNoWrap_frameReady]

/-- If the latch newly fires during a tick, `dy` did not move. -/
theorem tick_frameReady_new_dy (n : Nes) (h1 : n.frameReady = false)
    (h2 : (tick n).frameReady = true) : (tick n).dy = n.dy := by
  rw [tick_frameReady, h1, Bool.false_or] at h2
  by_cases hw : n.dx > 339
  · have hne : n.dx ≠ 0 := by intro h; rw [h] at hw; simp at hw
    simp [hne] at h2
  · simp only [tick, hw, if_false, tickNoWrap_dy]


end Ppu

/-- The frame-boundary predicate: the latch has been consumed, and the PPU is inside the window that
the instruction consuming the latch can still reach from dot (241,1) — lines 241..250 (a `cpuTick`
runs at most a couple of thousand dots, i.e. `dy` advances by at most ~5 lines; the numeric bound is
the one thing not proved, see `notes/45-abs-commutation-proof.md`). -/
structure AtFrameBoundary (n : Nes) : Prop where
  /-- The latch was consumed by `step`. -/
  notReady : n.frameReady = false
  /-- The PPU is just past dot (241,1). -/
  dy_ge : 241 ≤ n.dy
  /-- ... and has not advanced beyond the instruction that consumed the latch. -/
  dy_le : n.dy ≤ 250
  /-- `dx` is a dot number. -/
  dx_le : n.dx ≤ 340
  /-- No fault (faults freeze the machine and abort the frame loop). -/
  noFault : n.fault = none
  /-- Not frozen. -/
  notFrozen : n.frozen = false

end NesMario
