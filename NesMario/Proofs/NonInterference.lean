import NesMario.Proofs.Boundary

/-!
# Stage 1 (partial): the leak channels of the PPU pipeline

`abs` (`NesMario/Frame.lean`) forgets 21 PPU-pipeline fields (`bd0-3`, `bs0-3`, `fgData`, `fgSh`,
`fgAttr`, `fgPos`, `fgDp`, `fgCount`, `fgCountNext`, `fgRdDelay`, `fgAddr`, `zeroLine`,
`zeroShould`, `evalStep`, `oamPtr`) plus `cyc`, `frozen`, `fault`, `frameReady`, `pad1`, `prg`,
`chr`.  This file proves the structural facts of `notes/45-abs-commutation-proof.md` §4.2 that say
*which* abstract fields are reachable from the pipeline, and that the pipeline is (re)filled from
abstract data before its first use in a frame:

* `blend_zeroHit_of_fgCountNext_zero` — a line with no sprite dumps cannot set the sprite-0 latch,
  so line 0 (where `fgCountNext = 0`, because line 261 dumps nothing) is *locked out* of the only
  pipeline→abstract leak;
* `tickWrap_zeroHit_cleared` — the wrap dot that opens line 261 clears `zeroHit`/`overflow`
  (so a frame's sprite-0 latch cannot survive the pre-render line);
* `evalFg_overflow` — `evalFg` never copies pipeline data into `overflow`: it only ever *sets* it;
* `resetFg_next_is_count`, `resetFg_zeroShould`, `resetFg_fgCount` — the per-line reset that makes
  `fgCount`/`zeroShould`/`evalStep` line-local (`fgCountNext` inherits the *previous* line's count,
  which is why line 0 inherits `0` from line 261).

The full `step_respects_abs` is not proved; see the note for the remaining battery.
-/
namespace NesMario
namespace Ppu

/-! ## Line 0 is locked out of the sprite-0 latch -/

/-- `blendGo` finds nothing when the line has no sprite dumps. -/
theorem blendGo_none_of_fgCountNext_zero (n : Nes) (h : n.fgCountNext = 0) (i fuel : Nat) :
    blendGo n i fuel = none := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih => simp [blendGo, h, ih]

/-- A line with no sprite dumps is a `blend` fixed point (nothing to blend, `blendGo` finds no
sprite at `fgPos = 0`). -/
theorem blend_eq_self_of_fgCountNext_zero (n : Nes) (h : n.fgCountNext = 0) : blend n = n := by
  have hgo : blendGo n 0 8 = none := blendGo_none_of_fgCountNext_zero n h 0 8
  unfold blend
  dsimp only
  simp only [hgo]
  repeat' (first | rfl | split)
  all_goals simp_all

/-- **The only pipeline→`abs` write channel is disabled on a dump-less line.** -/
theorem blend_zeroHit_of_fgCountNext_zero (n : Nes) (h : n.fgCountNext = 0) :
    (blend n).zeroHit = n.zeroHit := by
  rw [blend_eq_self_of_fgCountNext_zero n h]

/-! ## The wrap clears the latch -/

/-- At the wrap dot that opens line 261, `zeroHit` is cleared. -/
theorem tickWrap_zeroHit (n : Nes) (h : n.dy + 1 == 261) : (tickWrap n).zeroHit = false := by
  have hd : n.dy + 1 = 261 := by simpa using h
  unfold tickWrap tickCommon
  dsimp only
  simp only [ite_proj_zeroHit]
  simp [hd, decayStep, resetFg, tickCommon, ite_proj_zeroHit]

/-- At the wrap dot that opens line 261, `overflow` is cleared. -/
theorem tickWrap_overflow (n : Nes) (h : n.dy + 1 == 261) : (tickWrap n).overflow = false := by
  have hd : n.dy + 1 = 261 := by simpa using h
  unfold tickWrap tickCommon
  dsimp only
  simp only [ite_proj_overflow]
  simp [hd, decayStep, resetFg, tickCommon, ite_proj_overflow]

/-! ## `evalFg` never copies pipeline data into `overflow` -/

/-- `evalFg` either leaves `overflow` alone or sets it — it is never *read* from the pipeline. -/
theorem evalFg_overflow (n : Nes) :
    (evalFg n).overflow = n.overflow ∨ (evalFg n).overflow = true := by
  unfold evalFg
  dsimp only
  by_cases h0 : n.dx % 2 != 0 || !n.rend
  · left; simp [h0, ite_proj_overflow]
  · by_cases h1 : n.evalStep == 0
    · left; simp [h0, h1, ite_proj_overflow]
    · by_cases h2 : n.evalStep == 1
      · by_cases h3 : n.fgRdDelay != 0
        · left; simp [h0, h1, h2, h3, ite_proj_overflow]
        · by_cases h4 : inRange n (n.oam.get! n.oamPtr.toNat) = true
          · right; simp [h0, h1, h2, h3, h4, ite_proj_overflow]
          · left; simp [h0, h1, h2, h3, h4, ite_proj_overflow]
      · left; simp [h0, h1, h2, ite_proj_overflow]

/-! ## The per-line reset -/

@[simp] theorem resetFg_fgCount (n : Nes) : (resetFg n).fgCount = 0 := by simp [resetFg]
@[simp] theorem resetFg_zeroShould (n : Nes) : (resetFg n).zeroShould = false := by simp [resetFg]
@[simp] theorem resetFg_evalStep (n : Nes) : (resetFg n).evalStep = 0 := by simp [resetFg]
@[simp] theorem resetFg_fgDp (n : Nes) : (resetFg n).fgDp = 0 := by simp [resetFg]
@[simp] theorem resetFg_fgCountNext (n : Nes) : (resetFg n).fgCountNext = n.fgCount := by
  simp [resetFg]
@[simp] theorem resetFg_zeroLine (n : Nes) : (resetFg n).zeroLine = n.zeroShould := by
  simp [resetFg]

end Ppu
end NesMario
