import NesMario.Bounds.HeadlineExact17671

/-!
# Unconditional `200,000`-Tick PPU Frame Termination (`FrameHaltsBound`)

Eliminates the `200,000`-tick termination assumption inside `HaltsReadyV2` and `TraceHaltsReadyV2`
by proving a strict PPU dot-distance decrease on every non-frozen `NesMario.cpuTick`:

1. **`PpuCoordsValid n`** (`n.dy.toNat ≤ 261 ∧ n.dx.toNat ≤ 340`) holds at `smbBootState` (in fact
   after *every* `NesMario.reset`, without `native_decide`) and is preserved by `Ppu.tick`,
   `regRead`, `regWrite`, `readCpu`, `writeCpu`, `rawRead`, `rawWrite`, `rawDummy`, `dmaLoop`,
   `dma`, `busRead`, `dummyRead`, `addr`, `exec`, `interrupt`, `cpuTick`, `{ n with pad1 := pad }`,
   `{ n with frameReady := false }`, `stepAux`, and `NesMario.step`.
2. **Monotonicity of `frameReady`**: once `n.frameReady = true`, `Ppu.tick` and every bus/CPU
   operation (including `cpuTick`) keep `frameReady = true`.
3. **Exact circular dot distance `ppuDotsTo241_1 dy dx`** to `(dy = 241, dx = 0 → 1)` on the
   `262 × 341 = 89,342`-dot PPU grid:
   - Every `Ppu.tick` from a valid state with `frameReady = false` either sets `frameReady = true`
     (at `(241, 0)`) or strictly decreases `ppuDotsTo241_1` by `≥ 1` (by `2` on the odd-frame
     pre-render skip `(261, 338) → (261, 340)`, which never skips `(241, 0)`).
   - Every non-frozen `cpuTick` begins with `fetch` (`rd pc` → `busRead` → `rawRead`), which runs
     `≥ 3` `Ppu.tick`s, so if `(cpuTick.run n).2.frameReady = false`, `ppuDotsTo241_1` strictly
     decreases by `≥ 3` — forcing `frameReady = true` within `89,341 / 3 + 2 = 29,782 ≤ 200,000`
     ticks!
4. **Master unconditional termination bridges** (`haltsReadyV2_29782_of_step_inv`,
   `haltsReadyV2_200000_of_step_inv`, `haltsReadyV2_200000_of_global_pred`,
   `traceHaltsReadyV2_of_globalResidual_inv`, and `smb_runFrames_globalSafeInv_of_residual_inv`):
   per-tick `GlobalResidualV2` implies `HaltsReadyV2 29782`, `HaltsReadyV2 200000`,
   `TraceHaltsReadyV2`, `frameBoundary smbRom`, and `GlobalSafeInv` with **zero fuel or termination
   hypothesis**.
-/

set_option maxHeartbeats 800000
set_option Elab.async false

namespace NesMario.Proofs

open NesMario NesMario.Bounds NesMario.Bounds.HeadlineExact17671

/-! ## 1. PPU Coordinate Validity & Circular Dot Distance to `(241, 0 → 1)` -/

/-- Valid PPU beam coordinates on the `262 × 341` dot grid (`0 ≤ dy ≤ 261`, `0 ≤ dx ≤ 340`). -/
def PpuCoordsValid (n : Nes) : Prop :=
  n.dy.toNat ≤ 261 ∧ n.dx.toNat ≤ 340

/-- Circular dot distance from `(dy, dx)` to `(241, 0)` (the pre-dot position whose `Ppu.tick`
fires `frameReady := true` at `(241, 1)`) on the `262 × 341 = 89,342`-dot grid. -/
def ppuDotsTo241_1 (dy dx : Nat) : Nat :=
  (241 * 341 + 89342 - (dy * 341 + dx)) % 89342

theorem ppuDotsTo241_1_lt (dy dx : Nat) : ppuDotsTo241_1 dy dx < 89342 :=
  Nat.mod_lt _ (by decide)

theorem ppuDotsTo241_1_eq_zero_iff {dy dx : Nat} (hdy : dy ≤ 261) (hdx : dx ≤ 340) :
    ppuDotsTo241_1 dy dx = 0 ↔ dy = 241 ∧ dx = 0 := by
  unfold ppuDotsTo241_1
  omega

/-- Maximum number of `cpuTick` steps to reach `frameReady = true` from any valid PPU coordinate
(`⌊89,341 / 3⌋ + 2 = 29,782`). -/
def maxCpuTicksPerFrame : Nat := 29782

theorem ppuDots_div3_add2_le_max (dy dx : Nat) :
    ppuDotsTo241_1 dy dx / 3 + 2 ≤ maxCpuTicksPerFrame := by
  have := ppuDotsTo241_1_lt dy dx
  dsimp [maxCpuTicksPerFrame]
  omega

theorem maxCpuTicksPerFrame_le_200000 : maxCpuTicksPerFrame ≤ 200000 := by decide

theorem ppuCoordsValid_pad1 (n : Nes) (pad : UInt8) (h : PpuCoordsValid n) :
    PpuCoordsValid { n with pad1 := pad } := h

theorem ppuCoordsValid_clear_frameReady (n : Nes) (h : PpuCoordsValid n) :
    PpuCoordsValid { n with frameReady := false } := h

/-! ## 2. Frame Rules for `dx`, `dy`, `frameReady` Across PPU Helpers -/

private theorem ite_dx (c : Prop) [Decidable c] (A B : Nes) :
    (if c then A else B).dx = (if c then A.dx else B.dx) := by by_cases h : c <;> simp [h]

private theorem vwrite_dx (n : Nes) (a : UInt16) (v : UInt8) : (Ppu.vwrite n a v).dx = n.dx := by
  simp [Ppu.vwrite, ite_dx]
private theorem incX_dx (n : Nes) : (Ppu.incX n).dx = n.dx := by simp [Ppu.incX, ite_dx]
private theorem incY_dx (n : Nes) : (Ppu.incY n).dx = n.dx := by simp [Ppu.incY, ite_dx]
private theorem resetX_dx (n : Nes) : (Ppu.resetX n).dx = n.dx := by simp [Ppu.resetX, ite_dx]
private theorem resetY_dx (n : Nes) : (Ppu.resetY n).dx = n.dx := by simp [Ppu.resetY, ite_dx]
private theorem loadBg_dx (n : Nes) : (Ppu.loadBg n).dx = n.dx := by
  simp [Ppu.loadBg, incX_dx, ite_dx]
private theorem resetFg_dx (n : Nes) : (Ppu.resetFg n).dx = n.dx := rfl
private theorem clearFg_dx (n : Nes) : (Ppu.clearFg n).dx = n.dx := by simp [Ppu.clearFg, ite_dx]
private theorem evalFg_dx (n : Nes) : (Ppu.evalFg n).dx = n.dx := by simp [Ppu.evalFg, ite_dx]
private theorem loadFg_dx (n : Nes) : (Ppu.loadFg n).dx = n.dx := by simp [Ppu.loadFg, ite_dx]
private theorem updFgOne_dx (n : Nes) (i : Nat) : (Ppu.updFgOne n i).dx = n.dx := by
  simp [Ppu.updFgOne, ite_dx]
private theorem foldl_updFgOne_dx (l : List Nat) (n : Nes) :
    (l.foldl Ppu.updFgOne n).dx = n.dx := by
  induction l generalizing n with
  | nil => rfl
  | cons x xs ih => simp [List.foldl_cons, ih, updFgOne_dx]
private theorem updFg_dx (n : Nes) : (Ppu.updFg n).dx = n.dx := by
  simp [Ppu.updFg, foldl_updFgOne_dx, ite_dx]
private theorem blend_dx (n : Nes) : (Ppu.blend n).dx = n.dx := by simp [Ppu.blend, ite_dx]
private theorem decayStep_dx (n : Nes) : (Ppu.decayStep n).dx = n.dx := by
  simp [Ppu.decayStep, ite_dx]
private theorem tickCommon_dx (n : Nes) : (Ppu.tickCommon n).dx = n.dx := by
  simp [Ppu.tickCommon, ite_dx]
private theorem dotVisible_dx (n : Nes) : (Ppu.dotVisible n).dx = n.dx := by
  simp [Ppu.dotVisible, loadBg_dx, incY_dx, resetX_dx, updFg_dx, clearFg_dx, evalFg_dx,
    loadFg_dx, blend_dx, ite_dx]

private theorem dotPrerender_dx (n : Nes) :
    (Ppu.dotPrerender n).dx = n.dx ∨ (n.dx = 339 ∧ (Ppu.dotPrerender n).dx = 340) := by
  have hf1 : ∀ s : Nes, (if n.dx == 1 then { s with vblank := false, nmiLine := false } else s).dx = s.dx := by
    intro s; rw [ite_dx]; split <;> rfl
  have hf2 : ∀ s : Nes, (if n.dx < 257 || (n.dx >= 321 && n.dx < 337) then Ppu.loadBg s else s).dx = s.dx := by
    intro s; rw [ite_dx]; split <;> simp [loadBg_dx]
  have hf3 : ∀ s : Nes, (if n.dx == 256 then Ppu.incY s else if n.dx == 257 then Ppu.resetX s
      else if n.dx >= 280 && n.dx < 305 then Ppu.resetY s else s).dx = s.dx := by
    intro s; simp only [ite_dx, incY_dx, resetX_dx, resetY_dx]; repeat' (first | rfl | (split <;> try rfl))
  have hf4 : ∀ s : Nes, (if n.dx > 1 then (if n.dx < 257 then Ppu.updFg s else if n.dx < 321 then Ppu.loadFg s else s) else s).dx = s.dx := by
    intro s; simp only [ite_dx, updFg_dx, loadFg_dx]; repeat' (first | rfl | (split <;> try rfl))
  have hlast : ∀ (s : Nes),
      (if s.rend && n.dx == 339 && s.oddLatch then { s with dx := 340 } else s).dx = s.dx ∨
      (n.dx = 339 ∧ (if s.rend && n.dx == 339 && s.oddLatch then { s with dx := 340 } else s).dx = 340) := by
    intro s
    by_cases h : (s.rend && n.dx == 339 && s.oddLatch) = true
    · right
      have h339 : n.dx = 339 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2
      exact ⟨h339, by simp only [h, ite_true]⟩
    · left; simp only [h, Bool.false_eq_true, ite_false]
  unfold Ppu.dotPrerender; dsimp only
  rcases hlast _ with heq | ⟨hx, h340⟩
  · exact Or.inl (by rw [heq, hf4, hf3, hf2, hf1])
  · exact Or.inr ⟨hx, h340⟩

/-! ## 3. Exact `Ppu.tick` Coordinate & Distance Theorems -/

theorem Ppu_tickWrap_dx (n : Nes) : (Ppu.tickWrap n).dx = 0 := by
  simp [Ppu.tickWrap, tickCommon_dx, resetFg_dx, decayStep_dx, ite_dx]

theorem Ppu_tickWrap_dy_toNat (n : Nes) :
    (Ppu.tickWrap n).dy.toNat = if n.dy + 1 > 261 then 0 else (n.dy + 1).toNat := by
  rw [Ppu.tickWrap_dy]
  split <;> rfl

theorem Ppu_tickNoWrap_dx (n : Nes) :
    (Ppu.tickNoWrap n).dx = n.dx + 1 ∨
      (n.dy = 261 ∧ n.dx = 338 ∧ (Ppu.tickNoWrap n).dx = 340) := by
  unfold Ppu.tickNoWrap
  dsimp only
  rw [tickCommon_dx]
  by_cases h1 : n.dy < 240
  · simp [h1, dotVisible_dx]
  · by_cases h2 : n.dy == 240 && n.dx == 0
    · simp [h1, h2]
    · by_cases h3 : n.dy == 261
      · have hdy : n.dy = 261 := beq_iff_eq.mp h3
        have h2f : (n.dy == 240 && n.dx == 0) = false := by
          rw [hdy, show ((261 : UInt16) == 240) = false by decide, Bool.false_and]
        have h1f : ¬ (n.dy < 240) := h1
        simp only [h1f, h2f, h3, ite_false, ite_true, Bool.false_eq_true]
        rcases dotPrerender_dx { n with dx := n.dx + 1 } with heq | ⟨hx339, hdx340⟩
        · exact Or.inl heq
        · refine Or.inr ⟨hdy, ?_, hdx340⟩
          have hx : n.dx + 1 = 339 := hx339
          have hsub : (n.dx + 1) - 1 = 338 := by rw [hx]; decide
          simpa using hsub
      · left
        have h1' : ¬ (n.dy < 240) := h1
        rw [ite_eq_right h1', ite_eq_right h2, ite_eq_right h3]
        by_cases h4 : (n.dx == 0 && n.dy == 241) = true
        · rw [ite_eq_left h4]; dsimp only; split <;> rfl
        · rw [ite_eq_right h4]

theorem Ppu_tick_coordsValid (n : Nes) (h : PpuCoordsValid n) : PpuCoordsValid (Ppu.tick n) := by
  by_cases hw : n.dx > 339
  · simp only [Ppu.tick, hw, ite_true]
    refine ⟨?_, ?_⟩
    · rw [Ppu_tickWrap_dy_toNat]
      split
      · decide
      · rename_i hle
        have hnot : ¬ (261 < (n.dy + 1).toNat) := by simpa [UInt16.lt_iff_toNat_lt] using hle
        rw [UInt16.toNat_add] at hnot ⊢
        have := h.1
        change ¬ (261 < (n.dy.toNat + 1) % 65536) at hnot
        change (n.dy.toNat + 1) % 65536 ≤ 261
        omega
    · rw [Ppu_tickWrap_dx]; decide
  · simp only [Ppu.tick, hw, ite_false]
    have hdx_le : n.dx.toNat ≤ 339 := by
      have : ¬ (339 < n.dx.toNat) := by simpa [UInt16.lt_iff_toNat_lt] using hw
      omega
    refine ⟨by rw [Ppu.tickNoWrap_dy]; exact h.1, ?_⟩
    rcases Ppu_tickNoWrap_dx n with heq | ⟨_, _, h340⟩
    · rw [heq, UInt16.toNat_add]
      change (n.dx.toNat + 1) % 65536 ≤ 340
      omega
    · rw [h340]; decide

theorem Ppu_tick_frameReady_mono (n : Nes) (h : n.frameReady = true) :
    (Ppu.tick n).frameReady = true := by
  rw [Ppu.tick_frameReady, h, Bool.true_or]

/-- Every `Ppu.tick` from valid coordinates with `frameReady = false` either sets
`frameReady = true` (uniquely at `(241, 0)`) or decreases `ppuDotsTo241_1` by at least `1`
(by `2` on the odd-frame pre-render skip `(261, 338) → (261, 340)`). -/
theorem Ppu_tick_dots_step (n : Nes) (hc : PpuCoordsValid n) (hfr : n.frameReady = false) :
    (Ppu.tick n).frameReady = true ∨
      ppuDotsTo241_1 (Ppu.tick n).dy.toNat (Ppu.tick n).dx.toNat + 1 ≤
        ppuDotsTo241_1 n.dy.toNat n.dx.toNat := by
  by_cases hit : n.dx == 0 && n.dy == 241
  · left
    rw [Ppu.tick_frameReady, hfr, Bool.false_or]
    exact hit
  · right
    have hne : ¬ (n.dy.toNat = 241 ∧ n.dx.toNat = 0) := by
      rintro ⟨hdy, hdx⟩
      have h1 : n.dy = 241 := UInt16.toNat.inj (by simpa using hdy)
      have h2 : n.dx = 0 := UInt16.toNat.inj (by simpa using hdx)
      exact hit (by simp [h1, h2])
    have ⟨hdy_le, hdx_le⟩ := hc
    by_cases hw : n.dx > 339
    · have hdx340 : n.dx.toNat = 340 := by
        have : 339 < n.dx.toNat := by simpa [UInt16.lt_iff_toNat_lt] using hw
        omega
      simp only [Ppu.tick, hw, ite_true, Ppu_tickWrap_dx, Ppu_tickWrap_dy_toNat]
      change ppuDotsTo241_1 (if n.dy + 1 > 261 then 0 else (n.dy + 1).toNat) 0 + 1 ≤
        ppuDotsTo241_1 n.dy.toNat n.dx.toNat
      have hdy_add : (n.dy + 1).toNat = n.dy.toNat + 1 := by
        rw [UInt16.toNat_add]; change (n.dy.toNat + 1) % 65536 = n.dy.toNat + 1; omega
      by_cases hwrap : n.dy + 1 > 261
      · have hdy261 : n.dy.toNat = 261 := by
          have : 261 < (n.dy + 1).toNat := by simpa [UInt16.lt_iff_toNat_lt] using hwrap
          omega
        simp only [hwrap, ite_true, hdy261, hdx340, ppuDotsTo241_1]
        decide
      · have hdy_lt : n.dy.toNat < 261 := by
          have : ¬ (261 < (n.dy + 1).toNat) := by simpa [UInt16.lt_iff_toNat_lt] using hwrap
          omega
        simp only [hwrap, ite_false, hdy_add, hdx340, ppuDotsTo241_1]
        omega
    · have hdx_lt : n.dx.toNat ≤ 339 := by
        have : ¬ (339 < n.dx.toNat) := by simpa [UInt16.lt_iff_toNat_lt] using hw
        omega
      simp only [Ppu.tick, hw, ite_false, Ppu.tickNoWrap_dy]
      rcases Ppu_tickNoWrap_dx n with heq | ⟨hdy261, hdx338, h340⟩
      · rw [heq]
        have hdx_add : (n.dx + 1).toNat = n.dx.toNat + 1 := by
          rw [UInt16.toNat_add]; change (n.dx.toNat + 1) % 65536 = n.dx.toNat + 1; omega
        rw [hdx_add]
        unfold ppuDotsTo241_1
        omega
      · rw [h340, hdy261, hdx338]
        unfold ppuDotsTo241_1
        decide

theorem Ppu_tick_dots_lt (n : Nes) (hc : PpuCoordsValid n) (hfr : n.frameReady = false) :
    (Ppu.tick n).frameReady = true ∨
      ppuDotsTo241_1 (Ppu.tick n).dy.toNat (Ppu.tick n).dx.toNat <
        ppuDotsTo241_1 n.dy.toNat n.dx.toNat := by
  rcases Ppu_tick_dots_step n hc hfr with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

/-! ## 4. Register, Bus, DMA, and `cpuTick` Preservation + `≥ 3`-Dot Progress -/

private theorem regRead_dx (n : Nes) (r : UInt16) : (Ppu.regRead n r).1.dx = n.dx := by
  unfold Ppu.regRead
  repeat' split
  all_goals first | rfl | simp [ite_dx, incX_dx, incY_dx]
  all_goals (dsimp only; split <;> simp [ite_dx, incX_dx, incY_dx])

private theorem regRead_dy (n : Nes) (r : UInt16) : (Ppu.regRead n r).1.dy = n.dy := by
  unfold Ppu.regRead
  repeat' split
  all_goals first | rfl | simp [Ppu.ite_proj_dy, Ppu.incX_dy, Ppu.incY_dy]
  all_goals (dsimp only; split <;> simp [Ppu.ite_proj_dy, Ppu.incX_dy, Ppu.incY_dy])

private theorem regRead_fr (n : Nes) (r : UInt16) :
    (Ppu.regRead n r).1.frameReady = n.frameReady := by
  unfold Ppu.regRead
  repeat' split
  all_goals first | rfl | simp [Ppu.ite_proj_frameReady, Ppu.incX_frameReady, Ppu.incY_frameReady]
  all_goals (dsimp only; split <;> simp [Ppu.ite_proj_frameReady, Ppu.incX_frameReady, Ppu.incY_frameReady])

private theorem regWrite_dx (n : Nes) (r : UInt16) (v : UInt8) :
    (Ppu.regWrite n r v).dx = n.dx := by
  unfold Ppu.regWrite
  split <;> simp [ite_dx, vwrite_dx, incX_dx, incY_dx]

private theorem regWrite_dy (n : Nes) (r : UInt16) (v : UInt8) :
    (Ppu.regWrite n r v).dy = n.dy := by
  unfold Ppu.regWrite
  split <;> simp [Ppu.ite_proj_dy, Ppu.vwrite_dy, Ppu.incX_dy, Ppu.incY_dy]

private theorem regWrite_fr (n : Nes) (r : UInt16) (v : UInt8) :
    (Ppu.regWrite n r v).frameReady = n.frameReady := by
  unfold Ppu.regWrite
  split <;> simp [Ppu.ite_proj_frameReady, Ppu.vwrite_frameReady, Ppu.incX_frameReady, Ppu.incY_frameReady]

theorem readCpu_coords_fr (n : Nes) (a : UInt16) :
    (readCpu n a).1.dx = n.dx ∧ (readCpu n a).1.dy = n.dy ∧
      (readCpu n a).1.frameReady = n.frameReady := by
  unfold readCpu
  repeat' (first
    | exact ⟨rfl, rfl, rfl⟩
    | exact ⟨regRead_dx .., regRead_dy .., regRead_fr ..⟩
    | split)

theorem writeCpu_coords_fr (n : Nes) (a : UInt16) (v : UInt8) :
    (writeCpu n a v).dx = n.dx ∧ (writeCpu n a v).dy = n.dy ∧
      (writeCpu n a v).frameReady = n.frameReady := by
  unfold writeCpu
  repeat' (first
    | exact ⟨rfl, rfl, rfl⟩
    | exact ⟨regWrite_dx .., regWrite_dy .., regWrite_fr ..⟩
    | (simp [Nes.setFault]; try exact ⟨rfl, rfl, rfl⟩)
    | split)

private theorem false_of_mono {a b : Bool} (hm : a = true → b = true) (hb : b = false) :
    a = false := by
  cases ha : a
  · rfl
  · have := hm ha; rw [hb] at this; cases this

private theorem ppu3pre_progress (n : Nes) (hc : PpuCoordsValid n) :
    PpuCoordsValid (ppu3pre n) ∧
    (n.frameReady = true → (ppu3pre n).frameReady = true) ∧
    ((ppu3pre n).frameReady = false →
      ppuDotsTo241_1 (ppu3pre n).dy.toNat (ppu3pre n).dx.toNat + 2 ≤
        ppuDotsTo241_1 n.dy.toNat n.dx.toNat) := by
  have hc1 := Ppu_tick_coordsValid n hc
  have hc2 := Ppu_tick_coordsValid (Ppu.tick n) hc1
  refine ⟨hc2, fun h => Ppu_tick_frameReady_mono _ (Ppu_tick_frameReady_mono n h), fun hfr2 => ?_⟩
  have hfr1 : (Ppu.tick n).frameReady = false :=
    false_of_mono (Ppu_tick_frameReady_mono (Ppu.tick n)) hfr2
  have hfr0 : n.frameReady = false :=
    false_of_mono (Ppu_tick_frameReady_mono n) hfr1
  have s1 : ppuDotsTo241_1 (Ppu.tick n).dy.toNat (Ppu.tick n).dx.toNat + 1 ≤
      ppuDotsTo241_1 n.dy.toNat n.dx.toNat := by
    rcases Ppu_tick_dots_step n hc hfr0 with ht | hle
    · rw [hfr1] at ht; cases ht
    · exact hle
  have s2 : ppuDotsTo241_1 (Ppu.tick (Ppu.tick n)).dy.toNat (Ppu.tick (Ppu.tick n)).dx.toNat + 1 ≤
      ppuDotsTo241_1 (Ppu.tick n).dy.toNat (Ppu.tick n).dx.toNat := by
    rcases Ppu_tick_dots_step (Ppu.tick n) hc1 hfr1 with ht | hle
    · change (ppu3pre n).frameReady = true at ht; rw [hfr2] at ht; cases ht
    · exact hle
  change ppuDotsTo241_1 (Ppu.tick (Ppu.tick n)).dy.toNat (Ppu.tick (Ppu.tick n)).dx.toNat + 2 ≤ _
  omega

private theorem tick_after_mid (n n1 : Nes) (hc : PpuCoordsValid n)
    (hmid : n1.dx = (ppu3pre n).dx ∧ n1.dy = (ppu3pre n).dy ∧ n1.frameReady = (ppu3pre n).frameReady) :
    PpuCoordsValid (poll (Ppu.tick n1)) ∧
    (n.frameReady = true → (poll (Ppu.tick n1)).frameReady = true) ∧
    ((poll (Ppu.tick n1)).frameReady = false →
      ppuDotsTo241_1 (poll (Ppu.tick n1)).dy.toNat (poll (Ppu.tick n1)).dx.toNat + 3 ≤
        ppuDotsTo241_1 n.dy.toNat n.dx.toNat) := by
  have hp := ppu3pre_progress n hc
  have hcm : PpuCoordsValid n1 := ⟨by rw [hmid.2.1]; exact hp.1.1, by rw [hmid.1]; exact hp.1.2⟩
  refine ⟨Ppu_tick_coordsValid n1 hcm, fun h => ?_, fun hfr3 => ?_⟩
  · change (Ppu.tick n1).frameReady = true
    exact Ppu_tick_frameReady_mono n1 (by rw [hmid.2.2]; exact hp.2.1 h)
  · change (Ppu.tick n1).frameReady = false at hfr3
    have hfrm : n1.frameReady = false := false_of_mono (Ppu_tick_frameReady_mono n1) hfr3
    have s3 : ppuDotsTo241_1 (Ppu.tick n1).dy.toNat (Ppu.tick n1).dx.toNat + 1 ≤
        ppuDotsTo241_1 n1.dy.toNat n1.dx.toNat := by
      rcases Ppu_tick_dots_step n1 hcm hfrm with ht | hle
      · rw [hfr3] at ht; cases ht
      · exact hle
    have s12 := hp.2.2 (by rw [← hmid.2.2]; exact hfrm)
    rw [hmid.2.1, hmid.1] at s3
    change ppuDotsTo241_1 (Ppu.tick n1).dy.toNat (Ppu.tick n1).dx.toNat + 3 ≤ _
    omega

theorem rawRead_progress (n : Nes) (a : UInt16) (hc : PpuCoordsValid n) :
    PpuCoordsValid (rawRead n a).1 ∧
    (n.frameReady = true → (rawRead n a).1.frameReady = true) ∧
    ((rawRead n a).1.frameReady = false →
      ppuDotsTo241_1 (rawRead n a).1.dy.toNat (rawRead n a).1.dx.toNat + 3 ≤
        ppuDotsTo241_1 n.dy.toNat n.dx.toNat) := by
  dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    have hm := readCpu_coords_fr (ppu3pre (apuTick n)) a
    rw [hrc] at hm
    exact tick_after_mid (apuTick n) { n1 with openBus := v } hc hm

theorem rawWrite_progress (n : Nes) (a : UInt16) (v : UInt8) (hc : PpuCoordsValid n) :
    PpuCoordsValid (rawWrite n a v) ∧
    (n.frameReady = true → (rawWrite n a v).frameReady = true) ∧
    ((rawWrite n a v).frameReady = false →
      ppuDotsTo241_1 (rawWrite n a v).dy.toNat (rawWrite n a v).dx.toNat + 3 ≤
        ppuDotsTo241_1 n.dy.toNat n.dx.toNat) := by
  dsimp [rawWrite]
  exact tick_after_mid (apuTick n) (writeCpu (ppu3pre (apuTick n)) a v) hc
    (writeCpu_coords_fr (ppu3pre (apuTick n)) a v)

theorem rawDummy_progress (n : Nes) (hc : PpuCoordsValid n) :
    PpuCoordsValid (rawDummy n) ∧
    (n.frameReady = true → (rawDummy n).frameReady = true) ∧
    ((rawDummy n).frameReady = false →
      ppuDotsTo241_1 (rawDummy n).dy.toNat (rawDummy n).dx.toNat + 3 ≤
        ppuDotsTo241_1 n.dy.toNat n.dx.toNat) := by
  dsimp [rawDummy]
  exact tick_after_mid (apuTick n) (ppu3pre (apuTick n)) hc ⟨rfl, rfl, rfl⟩

private theorem dmaLoop_progress (base : UInt16) (i fuel : Nat) (n : Nes) (hc : PpuCoordsValid n) :
    PpuCoordsValid (dmaLoop base i fuel n) ∧
    (n.frameReady = true → (dmaLoop base i fuel n).frameReady = true) ∧
    ((dmaLoop base i fuel n).frameReady = false →
      ppuDotsTo241_1 (dmaLoop base i fuel n).dy.toNat (dmaLoop base i fuel n).dx.toNat ≤
        ppuDotsTo241_1 n.dy.toNat n.dx.toNat) := by
  induction fuel generalizing i n with
  | zero => exact ⟨hc, id, fun _ => Nat.le_refl _⟩
  | succ fuel ih =>
    dsimp [dmaLoop]
    cases hr : rawRead n (base + i.toUInt16) with
    | mk n1 v =>
      have hp1 := rawRead_progress n (base + i.toUInt16) hc; rw [hr] at hp1; dsimp only at hp1
      have hp2 := rawWrite_progress n1 0x2004 v hp1.1
      have hp3 := ih (i + 1) (rawWrite n1 0x2004 v) hp2.1
      refine ⟨hp3.1, fun h => hp3.2.1 (hp2.2.1 (hp1.2.1 h)), fun hfr3 => ?_⟩
      have hfr2 : (rawWrite n1 0x2004 v).frameReady = false := false_of_mono hp3.2.1 hfr3
      have hfr1 : n1.frameReady = false := false_of_mono hp2.2.1 hfr2
      have d3 := hp3.2.2 hfr3
      have d2 := hp2.2.2 hfr2
      have d1 := hp1.2.2 hfr1
      exact Nat.le_trans d3 (by omega)

theorem dma_progress (n : Nes) (hc : PpuCoordsValid n) :
    PpuCoordsValid (dma n) ∧
    (n.frameReady = true → (dma n).frameReady = true) ∧
    ((dma n).frameReady = false →
      ppuDotsTo241_1 (dma n).dy.toNat (dma n).dx.toNat ≤
        ppuDotsTo241_1 n.dy.toNat n.dx.toNat) := by
  dsimp [dma]
  obtain ⟨n1, hn1⟩ : ∃ x,
      (if !({ n with dmaPending := false }).apuLatch
       then rawDummy { n with dmaPending := false }
       else { n with dmaPending := false }) = x := ⟨_, rfl⟩
  have hstep1 : PpuCoordsValid n1 ∧ (n.frameReady = true → n1.frameReady = true) ∧
      (n1.frameReady = false → ppuDotsTo241_1 n1.dy.toNat n1.dx.toNat ≤ ppuDotsTo241_1 n.dy.toNat n.dx.toNat) := by
    rw [← hn1]
    split
    · have h := rawDummy_progress { n with dmaPending := false } hc
      exact ⟨h.1, h.2.1, fun hf => Nat.le_of_lt (Nat.lt_of_lt_of_le (by omega) (h.2.2 hf))⟩
    · exact ⟨hc, id, fun _ => Nat.le_refl _⟩
  rw [hn1]
  have h2 := rawDummy_progress n1 hstep1.1
  have h3 := dmaLoop_progress ((rawDummy n1).dmaPage.toUInt16 <<< 8) 0 256 (rawDummy n1) h2.1
  refine ⟨h3.1, fun h => h3.2.1 (h2.2.1 (hstep1.2.1 h)), fun hfr3 => ?_⟩
  have hfr2 : (rawDummy n1).frameReady = false := false_of_mono h3.2.1 hfr3
  have hfr1 : n1.frameReady = false := false_of_mono h2.2.1 hfr2
  have d3 := h3.2.2 hfr3
  have d2 := h2.2.2 hfr2
  have d1 := hstep1.2.2 hfr1
  omega

theorem busRead_progress (n : Nes) (a : UInt16) (hc : PpuCoordsValid n) :
    PpuCoordsValid (busRead n a).1 ∧
    (n.frameReady = true → (busRead n a).1.frameReady = true) ∧
    ((busRead n a).1.frameReady = false →
      ppuDotsTo241_1 (busRead n a).1.dy.toNat (busRead n a).1.dx.toNat + 3 ≤
        ppuDotsTo241_1 n.dy.toNat n.dx.toNat) := by
  dsimp [busRead]
  split
  · have hd := dma_progress n hc
    have hr := rawRead_progress (dma n) a hd.1
    refine ⟨hr.1, fun h => hr.2.1 (hd.2.1 h), fun hfr => ?_⟩
    have hfrd : (dma n).frameReady = false := false_of_mono hr.2.1 hfr
    have d1 := hd.2.2 hfrd
    have d2 := hr.2.2 hfr
    omega
  · exact rawRead_progress n a hc

theorem dummyRead_coordsValid (n : Nes) (hc : PpuCoordsValid n) :
    PpuCoordsValid (dummyRead n) := by
  dsimp [dummyRead]
  split
  · exact (rawDummy_progress (dma n) (dma_progress n hc).1).1
  · exact (rawDummy_progress n hc).1

/-! ### `ProgM` and `FrMonoM` monad combinators -/

/-- State-monad progress predicate: preserves `PpuCoordsValid`, keeps `frameReady = true`,
and decreases `ppuDotsTo241_1` by at least `k` whenever the post-state has `frameReady = false`. -/
def ProgM {α : Type} (k : Nat) (f : M α) : Prop :=
  ∀ n : Nes, PpuCoordsValid n →
    PpuCoordsValid (f.run n).2 ∧
    (n.frameReady = true → (f.run n).2.frameReady = true) ∧
    ((f.run n).2.frameReady = false →
      ppuDotsTo241_1 (f.run n).2.dy.toNat (f.run n).2.dx.toNat + k ≤
        ppuDotsTo241_1 n.dy.toNat n.dx.toNat)

private theorem ProgM.weaken {α : Type} {k1 k2 : Nat} {f : M α} (hle : k1 ≤ k2)
    (hf : ProgM k2 f) : ProgM k1 f := fun n hc =>
  let ⟨h1, h2, h3⟩ := hf n hc
  ⟨h1, h2, fun hfr => by have := h3 hfr; omega⟩

private theorem ProgM.pure {α : Type} (a : α) : ProgM 0 (Pure.pure a : M α) := fun _ hc =>
  ⟨hc, id, fun _ => Nat.le_refl _⟩

private theorem ProgM.get : ProgM 0 (MonadState.get : M Nes) := fun _ hc =>
  ⟨hc, id, fun _ => Nat.le_refl _⟩

private theorem ProgM.modify {f : Nes → Nes}
    (hf : ∀ n, (f n).dx = n.dx ∧ (f n).dy = n.dy ∧ (f n).frameReady = n.frameReady) :
    ProgM 0 (modify f : M Unit) := fun n hc => by
  have h := hf n
  show PpuCoordsValid (f n) ∧ (n.frameReady = true → (f n).frameReady = true) ∧
    ((f n).frameReady = false → ppuDotsTo241_1 (f n).dy.toNat (f n).dx.toNat + 0 ≤ _)
  exact ⟨⟨by rw [h.2.1]; exact hc.1, by rw [h.1]; exact hc.2⟩,
    fun hfr => by rw [h.2.2]; exact hfr,
    fun _ => by rw [h.2.1, h.1]; omega⟩

private theorem ProgM.modifyGet {α : Type} {f : Nes → α × Nes}
    (hf : ∀ n, (f n).2.dx = n.dx ∧ (f n).2.dy = n.dy ∧ (f n).2.frameReady = n.frameReady) :
    ProgM 0 (MonadStateOf.modifyGet f : M α) := fun n hc => by
  have h := hf n
  show PpuCoordsValid (f n).2 ∧ (n.frameReady = true → (f n).2.frameReady = true) ∧
    ((f n).2.frameReady = false → ppuDotsTo241_1 (f n).2.dy.toNat (f n).2.dx.toNat + 0 ≤ _)
  exact ⟨⟨by rw [h.2.1]; exact hc.1, by rw [h.1]; exact hc.2⟩,
    fun hfr => by rw [h.2.2]; exact hfr,
    fun _ => by rw [h.2.1, h.1]; omega⟩

private theorem ProgM.bind {α β : Type} {k1 k2 : Nat} {f : M α} {g : α → M β}
    (hf : ProgM k1 f) (hg : ∀ a, ProgM k2 (g a)) : ProgM (k1 + k2) (f >>= g) := fun n hc => by
  have hp1 := hf n hc
  have hp2 := hg (f.run n).1 (f.run n).2 hp1.1
  change PpuCoordsValid ((g (f.run n).1).run (f.run n).2).2 ∧ _
  refine ⟨hp2.1, fun h => hp2.2.1 (hp1.2.1 h), fun hfr2 => ?_⟩
  have hfr1 : (f.run n).2.frameReady = false := false_of_mono hp2.2.1 hfr2
  have d2 := hp2.2.2 hfr2
  have d1 := hp1.2.2 hfr1
  change ppuDotsTo241_1 ((g (f.run n).1).run (f.run n).2).2.dy.toNat
      ((g (f.run n).1).run (f.run n).2).2.dx.toNat + (k1 + k2) ≤ _
  exact Nat.le_trans (by omega) d1

private theorem ProgM.bind0 {α β : Type} {f : M α} {g : α → M β}
    (hf : ProgM 0 f) (hg : ∀ a, ProgM 0 (g a)) : ProgM 0 (f >>= g) :=
  ProgM.bind hf hg

private theorem ProgM.rd (a : UInt16) : ProgM 3 (NesMario.rd a) := fun n hc =>
  busRead_progress n a hc

private theorem ProgM.wr (a : UInt16) (v : UInt8) : ProgM 3 (NesMario.wr a v) := fun n hc =>
  rawWrite_progress n a v hc

private theorem ProgM.rd0 (a : UInt16) : ProgM 0 (NesMario.rd a) :=
  ProgM.weaken (by decide) (ProgM.rd a)

private theorem ProgM.wr0 (a : UInt16) (v : UInt8) : ProgM 0 (NesMario.wr a v) :=
  ProgM.weaken (by decide) (ProgM.wr a v)

private theorem ProgM.setTa (a : UInt16) : ProgM 0 (NesMario.setTa a) :=
  ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩
private theorem ProgM.setRm (v : UInt8) : ProgM 0 (NesMario.setRm v) :=
  ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩
private theorem ProgM.getTa : ProgM 0 NesMario.getTa := ProgM.get
private theorem ProgM.modP (f : UInt8 → UInt8) : ProgM 0 (NesMario.modP f) :=
  ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩
private theorem ProgM.flag (f : UInt8) : ProgM 0 (NesMario.flag f) :=
  ProgM.bind0 ProgM.get fun _ => ProgM.pure _
private theorem ProgM.setA (v : UInt8) : ProgM 0 (NesMario.setA v) :=
  ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩
private theorem ProgM.setX (v : UInt8) : ProgM 0 (NesMario.setX v) :=
  ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩
private theorem ProgM.setY (v : UInt8) : ProgM 0 (NesMario.setY v) :=
  ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩
private theorem ProgM.adc (v : UInt8) : ProgM 0 (NesMario.adc v) :=
  ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩
private theorem ProgM.cmp (r v : UInt8) : ProgM 0 (NesMario.cmp r v) := ProgM.modP _
private theorem ProgM.fault (msg : String) : ProgM 0 (NesMario.fault msg) :=
  ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩

private theorem ProgM.accOp (f : UInt8 → Bool → UInt8 × Bool) : ProgM 0 (NesMario.accOp f) := by
  unfold NesMario.accOp
  refine ProgM.bind0 ProgM.get fun s => ?_
  refine ProgM.bind0 (ProgM.flag Flag.C) fun c => ?_
  exact ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩

private theorem ProgM.fetch : ProgM 3 NesMario.fetch :=
  ProgM.bind (ProgM.modifyGet fun _ => ⟨rfl, rfl, rfl⟩) fun pc => ProgM.rd pc

private theorem ProgM.fetch0 : ProgM 0 NesMario.fetch :=
  ProgM.weaken (by decide) ProgM.fetch

private theorem ProgM.rdM0 (a : UInt16) : ProgM 0 (NesMario.rdM a) :=
  ProgM.bind0 (ProgM.rd0 a) fun v => ProgM.setRm v

private theorem ProgM.push0 (v : UInt8) : ProgM 0 (NesMario.push v) :=
  ProgM.bind0 (ProgM.modifyGet fun _ => ⟨rfl, rfl, rfl⟩) fun s =>
    ProgM.wr0 (0x100 ||| s.toUInt16) v

private theorem ProgM.pullS : ProgM 0 NesMario.pullS :=
  ProgM.modifyGet fun _ => ⟨rfl, rfl, rfl⟩

private theorem ProgM.rmw (f : UInt8 → Bool → UInt8 × Option Bool) : ProgM 0 (NesMario.rmw f) := by
  unfold NesMario.rmw
  refine ProgM.bind0 ProgM.getTa fun ta =>
    ProgM.bind0 ProgM.get fun s =>
      ProgM.bind0 (ProgM.wr0 ta s.rm) fun _ =>
        ProgM.bind0 (ProgM.flag Flag.C) fun c => ?_
  cases f s.rm c with
  | mk r cf =>
    exact ProgM.bind0 (ProgM.modP _) fun _ =>
      ProgM.bind0 (ProgM.setRm r) fun _ => ProgM.wr0 ta r

private theorem ProgM.branch (c : Bool) : ProgM 0 (NesMario.branch c) := by
  unfold NesMario.branch
  cases c
  · exact ProgM.pure ()
  · refine ProgM.bind0 ProgM.get fun st =>
      ProgM.bind0 (ProgM.rd0 st.pc) fun _ =>
        ProgM.bind0 ProgM.getTa fun ta => ?_
    by_cases h : ((ta + st.pc) &&& 0xFF00 != st.pc &&& 0xFF00) = true
    · rw [ite_eq_left h]
      exact ProgM.bind0 (ProgM.rd0 st.pc) fun _ => ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_right h]
      exact ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩

private theorem ProgM.mAbw : ProgM 0 mAbw :=
  ProgM.bind0 ProgM.fetch0 fun _ => ProgM.bind0 ProgM.fetch0 fun _ => ProgM.setTa _

private theorem ProgM.mAbsIdx (i : UInt8) (fix : Bool) : ProgM 0 (NesMario.mAbsIdx i fix) := by
  unfold NesMario.mAbsIdx
  refine ProgM.bind0 ProgM.fetch0 fun _ =>
    ProgM.bind0 ProgM.fetch0 fun _ => ProgM.bind0 (ProgM.rdM0 _) fun _ => ?_
  split
  · refine ProgM.bind0 (ProgM.setTa _) fun _ => ?_
    split
    · exact ProgM.rdM0 _
    · exact ProgM.pure ()
  · exact ProgM.setTa _

private theorem ProgM.mIxw : ProgM 0 NesMario.mIxw :=
  ProgM.bind0 ProgM.fetch0 fun _ => ProgM.bind0 (ProgM.rdM0 _) fun _ =>
    ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.rd0 _) fun _ =>
      ProgM.bind0 (ProgM.rd0 _) fun _ => ProgM.setTa _

private theorem ProgM.mIy (fix : Bool) : ProgM 0 (NesMario.mIy fix) := by
  unfold NesMario.mIy
  refine ProgM.bind0 ProgM.fetch0 fun _ => ProgM.bind0 (ProgM.rd0 _) fun _ =>
    ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.rd0 _) fun _ =>
      ProgM.bind0 (ProgM.rdM0 _) fun _ => ?_
  split
  · refine ProgM.bind0 (ProgM.setTa _) fun _ => ?_
    split
    · exact ProgM.rdM0 _
    · exact ProgM.pure ()
  · exact ProgM.setTa _

private theorem ProgM.mZi (i : UInt8) : ProgM 0 (mZi i) :=
  ProgM.bind0 ProgM.fetch0 fun _ => ProgM.bind0 (ProgM.rdM0 _) fun _ => ProgM.setTa _

theorem addr_progM (m : Mode) : ProgM 0 (NesMario.addr m) := by
  cases m <;> simp only [NesMario.addr]
  · exact ProgM.bind0 ProgM.mAbw fun _ => ProgM.bind0 ProgM.get fun _ => ProgM.rdM0 _
  · exact ProgM.mAbw
  · exact ProgM.bind0 ProgM.get fun _ => ProgM.rdM0 _
  · exact ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.mAbsIdx _ false) fun _ =>
      ProgM.bind0 ProgM.get fun _ => ProgM.rdM0 _
  · exact ProgM.bind0 ProgM.get fun _ => ProgM.mAbsIdx _ true
  · exact ProgM.bind0 ProgM.get fun _ => ProgM.mAbsIdx _ false
  · exact ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.mAbsIdx _ false) fun _ =>
      ProgM.bind0 ProgM.get fun _ => ProgM.rdM0 _
  · exact ProgM.bind0 ProgM.get fun _ => ProgM.mAbsIdx _ true
  · exact ProgM.bind0 ProgM.get fun _ => ProgM.mAbsIdx _ false
  · exact ProgM.bind0 ProgM.fetch0 fun v => ProgM.setRm v
  · exact ProgM.bind0 ProgM.get fun _ => ProgM.rdM0 _
  · exact ProgM.bind0 ProgM.fetch0 fun _ => ProgM.bind0 ProgM.fetch0 fun _ =>
      ProgM.bind0 (ProgM.rd0 _) fun _ => ProgM.bind0 (ProgM.rd0 _) fun _ => ProgM.setTa _
  · exact ProgM.bind0 ProgM.mIxw fun _ => ProgM.bind0 ProgM.get fun _ => ProgM.rdM0 _
  · exact ProgM.mIxw
  · exact ProgM.bind0 (ProgM.mIy false) fun _ => ProgM.bind0 ProgM.get fun _ => ProgM.rdM0 _
  · exact ProgM.mIy true
  · exact ProgM.mIy false
  · exact ProgM.bind0 ProgM.fetch0 fun _ => ProgM.setTa _
  · exact ProgM.bind0 ProgM.fetch0 fun _ => ProgM.bind0 (ProgM.setTa _) fun _ =>
      ProgM.bind0 ProgM.get fun _ => ProgM.rdM0 _
  · exact ProgM.bind0 ProgM.fetch0 fun _ => ProgM.setTa _
  · exact ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.mZi _) fun _ =>
      ProgM.bind0 ProgM.get fun _ => ProgM.rdM0 _
  · exact ProgM.bind0 ProgM.get fun _ => ProgM.mZi _
  · exact ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.mZi _) fun _ =>
      ProgM.bind0 ProgM.get fun _ => ProgM.rdM0 _
  · exact ProgM.bind0 ProgM.get fun _ => ProgM.mZi _

theorem exec_progM (mn : Mn) : ProgM 0 (NesMario.exec mn) := by
  unfold NesMario.exec
  refine ProgM.bind0 ProgM.get fun s => ?_
  cases mn
  case LDA => exact ProgM.setA _
  case LDX => exact ProgM.setX _
  case LDY => exact ProgM.setY _
  case STA => exact ProgM.bind0 ProgM.getTa fun ta => ProgM.bind0 ProgM.get fun t => ProgM.wr0 ta t.a
  case STX => exact ProgM.bind0 ProgM.getTa fun ta => ProgM.bind0 ProgM.get fun t => ProgM.wr0 ta t.x
  case STY => exact ProgM.bind0 ProgM.getTa fun ta => ProgM.bind0 ProgM.get fun t => ProgM.wr0 ta t.y
  case ADC => exact ProgM.adc _
  case SBC => exact ProgM.adc _
  case AND => exact ProgM.bind0 ProgM.get fun t => ProgM.setA _
  case ORA => exact ProgM.bind0 ProgM.get fun t => ProgM.setA _
  case EOR => exact ProgM.bind0 ProgM.get fun t => ProgM.setA _
  case CMP => exact ProgM.bind0 ProgM.get fun t => ProgM.cmp _ _
  case CPX => exact ProgM.bind0 ProgM.get fun t => ProgM.cmp _ _
  case CPY => exact ProgM.bind0 ProgM.get fun t => ProgM.cmp _ _
  case BIT => exact ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩
  case ASL | LSR | ROL | ROR | INC | DEC => exact ProgM.rmw _
  case SLO =>
    exact ProgM.bind0 ProgM.getTa fun ta => ProgM.bind0 ProgM.get fun t =>
      ProgM.bind0 (ProgM.wr0 ta t.rm) fun _ => ProgM.bind0 (ProgM.modP _) fun _ =>
        ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.setA _) fun _ =>
          ProgM.bind0 (ProgM.wr0 ta _) fun _ => ProgM.setRm _
  case RLA =>
    exact ProgM.bind0 ProgM.getTa fun ta => ProgM.bind0 ProgM.get fun t =>
      ProgM.bind0 (ProgM.wr0 ta t.rm) fun _ => ProgM.bind0 (ProgM.flag Flag.C) fun _ =>
        ProgM.bind0 (ProgM.modP _) fun _ =>
          ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.setA _) fun _ =>
            ProgM.bind0 (ProgM.wr0 ta _) fun _ => ProgM.setRm _
  case SRE =>
    exact ProgM.bind0 ProgM.getTa fun ta => ProgM.bind0 ProgM.get fun t =>
      ProgM.bind0 (ProgM.wr0 ta t.rm) fun _ => ProgM.bind0 (ProgM.modP _) fun _ =>
        ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.setA _) fun _ =>
          ProgM.bind0 (ProgM.wr0 ta _) fun _ => ProgM.setRm _
  case RRA =>
    exact ProgM.bind0 ProgM.getTa fun ta => ProgM.bind0 ProgM.get fun t =>
      ProgM.bind0 (ProgM.wr0 ta t.rm) fun _ => ProgM.bind0 (ProgM.flag Flag.C) fun _ =>
        ProgM.bind0 (ProgM.modP _) fun _ => ProgM.bind0 (ProgM.adc _) fun _ =>
          ProgM.bind0 (ProgM.wr0 ta _) fun _ => ProgM.setRm _
  case DCP =>
    exact ProgM.bind0 ProgM.getTa fun ta => ProgM.bind0 ProgM.get fun t =>
      ProgM.bind0 (ProgM.wr0 ta t.rm) fun _ => ProgM.bind0 ProgM.get fun _ =>
        ProgM.bind0 (ProgM.cmp _ _) fun _ => ProgM.bind0 (ProgM.wr0 ta _) fun _ => ProgM.setRm _
  case ISC =>
    exact ProgM.bind0 ProgM.getTa fun ta => ProgM.bind0 ProgM.get fun t =>
      ProgM.bind0 (ProgM.wr0 ta t.rm) fun _ => ProgM.bind0 (ProgM.adc _) fun _ =>
        ProgM.bind0 (ProgM.wr0 ta _) fun _ => ProgM.setRm _
  case SAX =>
    exact ProgM.bind0 ProgM.getTa fun ta => ProgM.bind0 ProgM.get fun _ =>
      ProgM.bind0 ProgM.get fun _ => ProgM.wr0 ta _
  case LAX | LXA => exact ProgM.bind0 (ProgM.setA _) fun _ => ProgM.setX _
  case LAS => exact ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩
  case ANC =>
    exact ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.setA _) fun _ => ProgM.modP _
  case ALR =>
    exact ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.modP _) fun _ => ProgM.setA _
  case ARR =>
    exact ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.flag Flag.C) fun _ =>
      ProgM.bind0 ProgM.get fun _ => ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩
  case SBX =>
    exact ProgM.bind0 ProgM.get fun _ => ProgM.bind0 ProgM.get fun _ =>
      ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩
  case ANE | USB | JAM | TXS | CLC | SEC | CLI | SEI | CLD | SED | CLV =>
    first | exact ProgM.adc _ | exact ProgM.modP _ | exact ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩
  case SHA =>
    exact ProgM.bind0 ProgM.getTa fun ta => ProgM.bind0 ProgM.get fun _ =>
      ProgM.bind0 ProgM.get fun _ => ProgM.wr0 ta _
  case SHX | SHY =>
    exact ProgM.bind0 ProgM.getTa fun ta => ProgM.bind0 ProgM.get fun _ => ProgM.wr0 _ _
  case TAS =>
    exact ProgM.bind0 ProgM.getTa fun ta => ProgM.bind0 ProgM.get fun _ =>
      ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩) fun _ =>
        ProgM.wr0 ta _
  case AAL | LAR | RAL | RAR => exact ProgM.accOp _
  case INX | DEX => exact ProgM.bind0 ProgM.get fun _ => ProgM.setX _
  case INY | DEY => exact ProgM.bind0 ProgM.get fun _ => ProgM.setY _
  case TAX | TSX => exact ProgM.bind0 ProgM.get fun _ => ProgM.setX _
  case TAY => exact ProgM.bind0 ProgM.get fun _ => ProgM.setY _
  case TXA | TYA => exact ProgM.bind0 ProgM.get fun _ => ProgM.setA _
  case NOP => exact ProgM.pure ()
  case BCC | BCS | BNE | BEQ | BPL | BMI | BVC | BVS =>
    exact ProgM.bind0 (ProgM.flag _) fun _ => ProgM.branch _
  case JMP => exact ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩
  case JSR =>
    exact ProgM.bind0 ProgM.get fun t => ProgM.bind0 (ProgM.rd0 t.pc) fun _ =>
      ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.push0 _) fun _ =>
        ProgM.bind0 (ProgM.push0 _) fun _ => ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩
  case RTS =>
    exact ProgM.bind0 ProgM.pullS fun _ => ProgM.bind0 ProgM.get fun _ =>
      ProgM.bind0 (ProgM.rd0 _) fun _ => ProgM.bind0 ProgM.get fun _ =>
        ProgM.bind0 (ProgM.rd0 _) fun _ => ProgM.bind0 (ProgM.rd0 _) fun _ =>
          ProgM.bind0 ProgM.pullS fun _ => ProgM.bind0 (ProgM.rd0 _) fun _ =>
            ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩
  case RTI =>
    exact ProgM.bind0 ProgM.pullS fun _ => ProgM.bind0 ProgM.get fun _ =>
      ProgM.bind0 (ProgM.rd0 _) fun _ => ProgM.bind0 (ProgM.rd0 _) fun _ =>
        ProgM.bind0 (ProgM.modP _) fun _ => ProgM.bind0 ProgM.pullS fun _ =>
          ProgM.bind0 (ProgM.rd0 _) fun _ => ProgM.bind0 ProgM.pullS fun _ =>
            ProgM.bind0 (ProgM.rd0 _) fun _ => ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩
  case PHA | PHP => exact ProgM.bind0 ProgM.get fun _ => ProgM.push0 _
  case PLA =>
    exact ProgM.bind0 ProgM.pullS fun _ => ProgM.bind0 ProgM.get fun _ =>
      ProgM.bind0 (ProgM.rd0 _) fun _ => ProgM.bind0 (ProgM.rd0 _) fun _ => ProgM.setA _
  case PLP =>
    exact ProgM.bind0 ProgM.pullS fun _ => ProgM.bind0 ProgM.get fun _ =>
      ProgM.bind0 (ProgM.rd0 _) fun _ => ProgM.bind0 (ProgM.rd0 _) fun _ => ProgM.modP _
  case BRK =>
    exact ProgM.bind0 (ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩) fun _ =>
      ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.push0 _) fun _ =>
        ProgM.bind0 (ProgM.push0 _) fun _ => ProgM.bind0 ProgM.get fun _ =>
          ProgM.bind0 (ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩) fun _ =>
            ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.push0 _) fun _ =>
              ProgM.bind0 (ProgM.modP _) fun _ => ProgM.bind0 (ProgM.rd0 _) fun _ =>
                ProgM.bind0 (ProgM.rd0 _) fun _ => ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩

theorem interrupt_progM : ProgM 0 NesMario.interrupt := by
  unfold NesMario.interrupt
  refine ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.rd0 _) fun _ =>
    ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.rd0 _) fun _ =>
      ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.push0 _) fun _ =>
        ProgM.bind0 (ProgM.push0 _) fun _ => ProgM.bind0 ProgM.get fun g => ?_
  cases h : g.nmiShould
  · exact ProgM.bind0 (ProgM.fault _) fun _ =>
      ProgM.bind0 (ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩) fun _ =>
        ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.push0 _) fun _ =>
          ProgM.bind0 (ProgM.modP _) fun _ => ProgM.bind0 (ProgM.rd0 _) fun _ =>
            ProgM.bind0 (ProgM.rd0 _) fun _ => ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩
  · exact ProgM.bind0 (ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩) fun _ =>
      ProgM.bind0 ProgM.get fun _ => ProgM.bind0 (ProgM.push0 _) fun _ =>
        ProgM.bind0 (ProgM.modP _) fun _ => ProgM.bind0 (ProgM.rd0 _) fun _ =>
          ProgM.bind0 (ProgM.rd0 _) fun _ => ProgM.modify fun _ => ⟨rfl, rfl, rfl⟩

private def cpuTickBody : M Unit := do
  let opc ← fetch
  let (mn, md) := opTable[opc.toNat]!
  addr md
  exec mn
  if (← get).nmiDelay then interrupt

private theorem cpuTick_unfrozen_progM : ProgM 3 cpuTickBody := by
  unfold cpuTickBody
  change ProgM (3 + 0) _
  refine ProgM.bind ProgM.fetch fun opc => ?_
  rcases opTable[opc.toNat]! with ⟨mn, md⟩
  dsimp only
  refine ProgM.bind0 (addr_progM md) fun _ =>
    ProgM.bind0 (exec_progM mn) fun _ => ProgM.bind0 ProgM.get fun s => ?_
  split
  · exact interrupt_progM
  · exact ProgM.pure ()

private theorem cpuTick_run_of_not_frozen (n : Nes) (hf : n.frozen = false) :
    (cpuTick.run n).2 = (cpuTickBody.run n).2 := by
  change (StateT.run (get >>= fun g : Nes => if g.frozen then pure () else cpuTickBody) n).2 = _
  rw [StateT.run_bind, StateT.run_get]
  change (StateT.run (if n.frozen = true then pure () else cpuTickBody) n).2 = _
  rw [hf, ite_eq_right Bool.false_ne_true]

theorem cpuTick_ppuCoordsValid (n : Nes) (hc : PpuCoordsValid n) :
    PpuCoordsValid (cpuTick.run n).2 := by
  cases hf : n.frozen
  · rw [cpuTick_run_of_not_frozen n hf]; exact (cpuTick_unfrozen_progM n hc).1
  · have heq : (cpuTick.run n).2 = n := by
      change (StateT.run (get >>= fun g : Nes => if g.frozen then pure () else cpuTickBody) n).2 = n
      rw [StateT.run_bind, StateT.run_get]
      change (StateT.run (if n.frozen = true then pure () else cpuTickBody) n).2 = n
      rw [hf, ite_eq_left rfl]; rfl
    rw [heq]; exact hc

theorem cpuTick_progress (n : Nes) (hc : PpuCoordsValid n) (hfz : n.frozen = false) :
    PpuCoordsValid (cpuTick.run n).2 ∧
    (n.frameReady = true → (cpuTick.run n).2.frameReady = true) ∧
    ((cpuTick.run n).2.frameReady = false →
      ppuDotsTo241_1 (cpuTick.run n).2.dy.toNat (cpuTick.run n).2.dx.toNat + 3 ≤
        ppuDotsTo241_1 n.dy.toNat n.dx.toNat) := by
  rw [cpuTick_run_of_not_frozen n hfz]; exact cpuTick_unfrozen_progM n hc

private def FrMonoM {α : Type} (f : M α) : Prop :=
  ∀ n : Nes, n.frameReady = true → (f.run n).2.frameReady = true

private theorem FrMonoM.pure {α : Type} (a : α) : FrMonoM (Pure.pure a : M α) := fun _ h => h
private theorem FrMonoM.get : FrMonoM (MonadState.get : M Nes) := fun _ h => h
private theorem FrMonoM.bind {α β : Type} {f : M α} {g : α → M β}
    (hf : FrMonoM f) (hg : ∀ a, FrMonoM (g a)) : FrMonoM (f >>= g) := fun n h =>
  hg (f.run n).1 (f.run n).2 (hf n h)
private theorem FrMonoM.modify {f : Nes → Nes} (hf : ∀ n, (f n).frameReady = n.frameReady) :
    FrMonoM (modify f : M Unit) := fun n h => by
  show (f n).frameReady = true; rw [hf n]; exact h
private theorem FrMonoM.modifyGet {α : Type} {f : Nes → α × Nes}
    (hf : ∀ n, (f n).2.frameReady = n.frameReady) : FrMonoM (MonadStateOf.modifyGet f : M α) := fun n h => by
  show (f n).2.frameReady = true; rw [hf n]; exact h

private theorem rawRead_fr_mono (n : Nes) (a : UInt16) (h : n.frameReady = true) :
    (rawRead n a).1.frameReady = true := by
  dsimp [rawRead]
  cases hrc : readCpu (ppu3pre (apuTick n)) a with
  | mk n1 v =>
    have hm := (readCpu_coords_fr (ppu3pre (apuTick n)) a).2.2; rw [hrc] at hm
    change (Ppu.tick { n1 with openBus := v }).frameReady = true
    exact Ppu_tick_frameReady_mono _ (by
      change n1.frameReady = true; rw [hm]
      exact Ppu_tick_frameReady_mono _ (Ppu_tick_frameReady_mono _ h))

private theorem rawWrite_fr_mono (n : Nes) (a : UInt16) (v : UInt8) (h : n.frameReady = true) :
    (rawWrite n a v).frameReady = true := by
  dsimp [rawWrite]
  change (Ppu.tick (writeCpu (ppu3pre (apuTick n)) a v)).frameReady = true
  exact Ppu_tick_frameReady_mono _ (by
    rw [(writeCpu_coords_fr (ppu3pre (apuTick n)) a v).2.2]
    exact Ppu_tick_frameReady_mono _ (Ppu_tick_frameReady_mono _ h))

private theorem rawDummy_fr_mono (n : Nes) (h : n.frameReady = true) :
    (rawDummy n).frameReady = true :=
  Ppu_tick_frameReady_mono _ (Ppu_tick_frameReady_mono _ (Ppu_tick_frameReady_mono _ h))

private theorem dmaLoop_fr_mono (base : UInt16) (i fuel : Nat) (n : Nes) (h : n.frameReady = true) :
    (dmaLoop base i fuel n).frameReady = true := by
  induction fuel generalizing i n with
  | zero => exact h
  | succ fuel ih =>
    dsimp [dmaLoop]
    cases hr : rawRead n (base + i.toUInt16) with
    | mk n1 v =>
      have h1 := rawRead_fr_mono n (base + i.toUInt16) h; rw [hr] at h1
      exact ih (i + 1) _ (rawWrite_fr_mono n1 0x2004 v h1)

theorem busRead_fr_mono (n : Nes) (a : UInt16) (h : n.frameReady = true) :
    (busRead n a).1.frameReady = true := by
  dsimp [busRead]
  split
  · apply rawRead_fr_mono
    dsimp [dma]
    apply dmaLoop_fr_mono
    apply rawDummy_fr_mono
    split
    · exact rawDummy_fr_mono _ h
    · exact h
  · exact rawRead_fr_mono n a h

private theorem FrMonoM.rd (a : UInt16) : FrMonoM (NesMario.rd a) := fun n h => busRead_fr_mono n a h
private theorem FrMonoM.wr (a : UInt16) (v : UInt8) : FrMonoM (NesMario.wr a v) :=
  fun n h => rawWrite_fr_mono n a v h
private theorem FrMonoM.fetch : FrMonoM NesMario.fetch :=
  FrMonoM.bind (FrMonoM.modifyGet fun _ => rfl) fun pc => FrMonoM.rd pc
private theorem FrMonoM.rdM (a : UInt16) : FrMonoM (NesMario.rdM a) :=
  FrMonoM.bind (FrMonoM.rd a) fun _ => FrMonoM.modify fun _ => rfl
private theorem FrMonoM.push (v : UInt8) : FrMonoM (NesMario.push v) :=
  FrMonoM.bind (FrMonoM.modifyGet fun _ => rfl) fun s => FrMonoM.wr (0x100 ||| s.toUInt16) v
private theorem FrMonoM.pullS : FrMonoM NesMario.pullS := FrMonoM.modifyGet fun _ => rfl
private theorem FrMonoM.flag (f : UInt8) : FrMonoM (NesMario.flag f) :=
  FrMonoM.bind FrMonoM.get fun _ => FrMonoM.pure _
private theorem FrMonoM.setA (v : UInt8) : FrMonoM (NesMario.setA v) := FrMonoM.modify fun _ => rfl
private theorem FrMonoM.setX (v : UInt8) : FrMonoM (NesMario.setX v) := FrMonoM.modify fun _ => rfl
private theorem FrMonoM.setY (v : UInt8) : FrMonoM (NesMario.setY v) := FrMonoM.modify fun _ => rfl
private theorem FrMonoM.setTa (a : UInt16) : FrMonoM (NesMario.setTa a) := FrMonoM.modify fun _ => rfl
private theorem FrMonoM.setRm (v : UInt8) : FrMonoM (NesMario.setRm v) := FrMonoM.modify fun _ => rfl
private theorem FrMonoM.getTa : FrMonoM NesMario.getTa := FrMonoM.get
private theorem FrMonoM.modP (f : UInt8 → UInt8) : FrMonoM (NesMario.modP f) := FrMonoM.modify fun _ => rfl
private theorem FrMonoM.adc (v : UInt8) : FrMonoM (NesMario.adc v) := FrMonoM.modify fun _ => rfl
private theorem FrMonoM.cmp (r v : UInt8) : FrMonoM (NesMario.cmp r v) := FrMonoM.modP _
private theorem FrMonoM.fault (msg : String) : FrMonoM (NesMario.fault msg) := FrMonoM.modify fun _ => rfl
private theorem FrMonoM.accOp (f : UInt8 → Bool → UInt8 × Bool) : FrMonoM (NesMario.accOp f) := by
  unfold NesMario.accOp
  exact FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (FrMonoM.flag Flag.C) fun _ =>
    FrMonoM.modify fun _ => rfl
private theorem FrMonoM.rmw (f : UInt8 → Bool → UInt8 × Option Bool) : FrMonoM (NesMario.rmw f) := by
  unfold NesMario.rmw
  refine FrMonoM.bind FrMonoM.getTa fun ta => FrMonoM.bind FrMonoM.get fun s =>
    FrMonoM.bind (FrMonoM.wr ta s.rm) fun _ => FrMonoM.bind (FrMonoM.flag Flag.C) fun c => ?_
  cases f s.rm c with
  | mk r cf =>
    exact FrMonoM.bind (FrMonoM.modP _) fun _ =>
      FrMonoM.bind (FrMonoM.setRm r) fun _ => FrMonoM.wr ta r
private theorem FrMonoM.branch (c : Bool) : FrMonoM (NesMario.branch c) := by
  unfold NesMario.branch; cases c
  · exact FrMonoM.pure ()
  · refine FrMonoM.bind FrMonoM.get fun st => FrMonoM.bind (FrMonoM.rd st.pc) fun _ =>
      FrMonoM.bind FrMonoM.getTa fun ta => ?_
    by_cases h : ((ta + st.pc) &&& 0xFF00 != st.pc &&& 0xFF00) = true
    · rw [ite_eq_left h]
      exact FrMonoM.bind (FrMonoM.rd st.pc) fun _ => FrMonoM.modify fun _ => rfl
    · rw [ite_eq_right h]
      exact FrMonoM.modify fun _ => rfl

theorem addr_fr_mono (m : Mode) : FrMonoM (NesMario.addr m) := by
  have hmAbw : FrMonoM mAbw :=
    FrMonoM.bind FrMonoM.fetch fun _ => FrMonoM.bind FrMonoM.fetch fun _ => FrMonoM.setTa _
  have hmAbsIdx (i : UInt8) (fix : Bool) : FrMonoM (NesMario.mAbsIdx i fix) := by
    unfold NesMario.mAbsIdx
    refine FrMonoM.bind FrMonoM.fetch fun _ => FrMonoM.bind FrMonoM.fetch fun _ =>
      FrMonoM.bind (FrMonoM.rdM _) fun _ => ?_
    split
    · refine FrMonoM.bind (FrMonoM.setTa _) fun _ => ?_
      split
      · exact FrMonoM.rdM _
      · exact FrMonoM.pure ()
    · exact FrMonoM.setTa _
  have hmIxw : FrMonoM NesMario.mIxw :=
    FrMonoM.bind FrMonoM.fetch fun _ => FrMonoM.bind (FrMonoM.rdM _) fun _ =>
      FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (FrMonoM.rd _) fun _ =>
        FrMonoM.bind (FrMonoM.rd _) fun _ => FrMonoM.setTa _
  have hmIy (fix : Bool) : FrMonoM (NesMario.mIy fix) := by
    unfold NesMario.mIy
    refine FrMonoM.bind FrMonoM.fetch fun _ => FrMonoM.bind (FrMonoM.rd _) fun _ =>
      FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (FrMonoM.rd _) fun _ =>
        FrMonoM.bind (FrMonoM.rdM _) fun _ => ?_
    split
    · refine FrMonoM.bind (FrMonoM.setTa _) fun _ => ?_
      split
      · exact FrMonoM.rdM _
      · exact FrMonoM.pure ()
    · exact FrMonoM.setTa _
  have hmZi (i : UInt8) : FrMonoM (mZi i) :=
    FrMonoM.bind FrMonoM.fetch fun _ => FrMonoM.bind (FrMonoM.rdM _) fun _ => FrMonoM.setTa _
  cases m <;> simp only [NesMario.addr]
  · exact FrMonoM.bind hmAbw fun _ => FrMonoM.bind FrMonoM.get fun _ => FrMonoM.rdM _
  · exact hmAbw
  · exact FrMonoM.bind FrMonoM.get fun _ => FrMonoM.rdM _
  · exact FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (hmAbsIdx _ false) fun _ =>
      FrMonoM.bind FrMonoM.get fun _ => FrMonoM.rdM _
  · exact FrMonoM.bind FrMonoM.get fun _ => hmAbsIdx _ true
  · exact FrMonoM.bind FrMonoM.get fun _ => hmAbsIdx _ false
  · exact FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (hmAbsIdx _ false) fun _ =>
      FrMonoM.bind FrMonoM.get fun _ => FrMonoM.rdM _
  · exact FrMonoM.bind FrMonoM.get fun _ => hmAbsIdx _ true
  · exact FrMonoM.bind FrMonoM.get fun _ => hmAbsIdx _ false
  · exact FrMonoM.bind FrMonoM.fetch fun _ => FrMonoM.setRm _
  · exact FrMonoM.bind FrMonoM.get fun _ => FrMonoM.rdM _
  · exact FrMonoM.bind FrMonoM.fetch fun _ => FrMonoM.bind FrMonoM.fetch fun _ =>
      FrMonoM.bind (FrMonoM.rd _) fun _ => FrMonoM.bind (FrMonoM.rd _) fun _ => FrMonoM.setTa _
  · exact FrMonoM.bind hmIxw fun _ => FrMonoM.bind FrMonoM.get fun _ => FrMonoM.rdM _
  · exact hmIxw
  · exact FrMonoM.bind (hmIy false) fun _ => FrMonoM.bind FrMonoM.get fun _ => FrMonoM.rdM _
  · exact hmIy true
  · exact hmIy false
  · exact FrMonoM.bind FrMonoM.fetch fun _ => FrMonoM.setTa _
  · exact FrMonoM.bind FrMonoM.fetch fun _ => FrMonoM.bind (FrMonoM.setTa _) fun _ =>
      FrMonoM.bind FrMonoM.get fun _ => FrMonoM.rdM _
  · exact FrMonoM.bind FrMonoM.fetch fun _ => FrMonoM.setTa _
  · exact FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (hmZi _) fun _ =>
      FrMonoM.bind FrMonoM.get fun _ => FrMonoM.rdM _
  · exact FrMonoM.bind FrMonoM.get fun _ => hmZi _
  · exact FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (hmZi _) fun _ =>
      FrMonoM.bind FrMonoM.get fun _ => FrMonoM.rdM _
  · exact FrMonoM.bind FrMonoM.get fun _ => hmZi _

theorem exec_fr_mono (mn : Mn) : FrMonoM (NesMario.exec mn) := by
  unfold NesMario.exec
  refine FrMonoM.bind FrMonoM.get fun _ => ?_
  cases mn
  case LDA => exact FrMonoM.setA _
  case LDX => exact FrMonoM.setX _
  case LDY => exact FrMonoM.setY _
  case STA | STX | STY =>
    exact FrMonoM.bind FrMonoM.getTa fun ta => FrMonoM.bind FrMonoM.get fun _ => FrMonoM.wr ta _
  case ADC | SBC => exact FrMonoM.adc _
  case AND | ORA | EOR => exact FrMonoM.bind FrMonoM.get fun _ => FrMonoM.setA _
  case CMP | CPX | CPY => exact FrMonoM.bind FrMonoM.get fun _ => FrMonoM.cmp _ _
  case BIT => exact FrMonoM.modify fun _ => rfl
  case ASL | LSR | ROL | ROR | INC | DEC => exact FrMonoM.rmw _
  case SLO | SRE =>
    exact FrMonoM.bind FrMonoM.getTa fun ta => FrMonoM.bind FrMonoM.get fun t =>
      FrMonoM.bind (FrMonoM.wr ta t.rm) fun _ => FrMonoM.bind (FrMonoM.modP _) fun _ =>
        FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (FrMonoM.setA _) fun _ =>
          FrMonoM.bind (FrMonoM.wr ta _) fun _ => FrMonoM.setRm _
  case RLA =>
    exact FrMonoM.bind FrMonoM.getTa fun ta => FrMonoM.bind FrMonoM.get fun t =>
      FrMonoM.bind (FrMonoM.wr ta t.rm) fun _ => FrMonoM.bind (FrMonoM.flag Flag.C) fun _ =>
        FrMonoM.bind (FrMonoM.modP _) fun _ =>
          FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (FrMonoM.setA _) fun _ =>
            FrMonoM.bind (FrMonoM.wr ta _) fun _ => FrMonoM.setRm _
  case RRA =>
    exact FrMonoM.bind FrMonoM.getTa fun ta => FrMonoM.bind FrMonoM.get fun t =>
      FrMonoM.bind (FrMonoM.wr ta t.rm) fun _ => FrMonoM.bind (FrMonoM.flag Flag.C) fun _ =>
        FrMonoM.bind (FrMonoM.modP _) fun _ => FrMonoM.bind (FrMonoM.adc _) fun _ =>
          FrMonoM.bind (FrMonoM.wr ta _) fun _ => FrMonoM.setRm _
  case DCP =>
    exact FrMonoM.bind FrMonoM.getTa fun ta => FrMonoM.bind FrMonoM.get fun t =>
      FrMonoM.bind (FrMonoM.wr ta t.rm) fun _ => FrMonoM.bind FrMonoM.get fun _ =>
        FrMonoM.bind (FrMonoM.cmp _ _) fun _ => FrMonoM.bind (FrMonoM.wr ta _) fun _ => FrMonoM.setRm _
  case ISC =>
    exact FrMonoM.bind FrMonoM.getTa fun ta => FrMonoM.bind FrMonoM.get fun t =>
      FrMonoM.bind (FrMonoM.wr ta t.rm) fun _ => FrMonoM.bind (FrMonoM.adc _) fun _ =>
        FrMonoM.bind (FrMonoM.wr ta _) fun _ => FrMonoM.setRm _
  case SAX =>
    exact FrMonoM.bind FrMonoM.getTa fun ta => FrMonoM.bind FrMonoM.get fun _ =>
      FrMonoM.bind FrMonoM.get fun _ => FrMonoM.wr ta _
  case LAX | LXA => exact FrMonoM.bind (FrMonoM.setA _) fun _ => FrMonoM.setX _
  case LAS | ANE | JAM | TXS | JMP => exact FrMonoM.modify fun _ => rfl
  case ANC => exact FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (FrMonoM.setA _) fun _ => FrMonoM.modP _
  case ALR => exact FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (FrMonoM.modP _) fun _ => FrMonoM.setA _
  case ARR =>
    exact FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (FrMonoM.flag Flag.C) fun _ =>
      FrMonoM.bind FrMonoM.get fun _ => FrMonoM.modify fun _ => rfl
  case SBX => exact FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind FrMonoM.get fun _ => FrMonoM.modify fun _ => rfl
  case USB => exact FrMonoM.adc _
  case SHA =>
    exact FrMonoM.bind FrMonoM.getTa fun ta => FrMonoM.bind FrMonoM.get fun _ =>
      FrMonoM.bind FrMonoM.get fun _ => FrMonoM.wr ta _
  case SHX | SHY => exact FrMonoM.bind FrMonoM.getTa fun _ => FrMonoM.bind FrMonoM.get fun _ => FrMonoM.wr _ _
  case TAS =>
    exact FrMonoM.bind FrMonoM.getTa fun ta => FrMonoM.bind FrMonoM.get fun _ =>
      FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (FrMonoM.modify fun _ => rfl) fun _ => FrMonoM.wr ta _
  case AAL | LAR | RAL | RAR => exact FrMonoM.accOp _
  case INX | DEX | TAX | TSX => exact FrMonoM.bind FrMonoM.get fun _ => FrMonoM.setX _
  case INY | DEY | TAY => exact FrMonoM.bind FrMonoM.get fun _ => FrMonoM.setY _
  case TXA | TYA => exact FrMonoM.bind FrMonoM.get fun _ => FrMonoM.setA _
  case CLC | SEC | CLI | SEI | CLD | SED | CLV => exact FrMonoM.modP _
  case NOP => exact FrMonoM.pure ()
  case BCC | BCS | BNE | BEQ | BPL | BMI | BVC | BVS =>
    exact FrMonoM.bind (FrMonoM.flag _) fun _ => FrMonoM.branch _
  case JSR =>
    exact FrMonoM.bind FrMonoM.get fun t => FrMonoM.bind (FrMonoM.rd t.pc) fun _ =>
      FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (FrMonoM.push _) fun _ =>
        FrMonoM.bind (FrMonoM.push _) fun _ => FrMonoM.modify fun _ => rfl
  case RTS =>
    exact FrMonoM.bind FrMonoM.pullS fun _ => FrMonoM.bind FrMonoM.get fun _ =>
      FrMonoM.bind (FrMonoM.rd _) fun _ => FrMonoM.bind FrMonoM.get fun _ =>
        FrMonoM.bind (FrMonoM.rd _) fun _ => FrMonoM.bind (FrMonoM.rd _) fun _ =>
          FrMonoM.bind FrMonoM.pullS fun _ => FrMonoM.bind (FrMonoM.rd _) fun _ =>
            FrMonoM.modify fun _ => rfl
  case RTI =>
    exact FrMonoM.bind FrMonoM.pullS fun _ => FrMonoM.bind FrMonoM.get fun _ =>
      FrMonoM.bind (FrMonoM.rd _) fun _ => FrMonoM.bind (FrMonoM.rd _) fun _ =>
        FrMonoM.bind (FrMonoM.modP _) fun _ => FrMonoM.bind FrMonoM.pullS fun _ =>
          FrMonoM.bind (FrMonoM.rd _) fun _ => FrMonoM.bind FrMonoM.pullS fun _ =>
            FrMonoM.bind (FrMonoM.rd _) fun _ => FrMonoM.modify fun _ => rfl
  case PHA | PHP => exact FrMonoM.bind FrMonoM.get fun _ => FrMonoM.push _
  case PLA =>
    exact FrMonoM.bind FrMonoM.pullS fun _ => FrMonoM.bind FrMonoM.get fun _ =>
      FrMonoM.bind (FrMonoM.rd _) fun _ => FrMonoM.bind (FrMonoM.rd _) fun _ => FrMonoM.setA _
  case PLP =>
    exact FrMonoM.bind FrMonoM.pullS fun _ => FrMonoM.bind FrMonoM.get fun _ =>
      FrMonoM.bind (FrMonoM.rd _) fun _ => FrMonoM.bind (FrMonoM.rd _) fun _ => FrMonoM.modP _
  case BRK =>
    exact FrMonoM.bind (FrMonoM.modify fun _ => rfl) fun _ =>
      FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (FrMonoM.push _) fun _ =>
        FrMonoM.bind (FrMonoM.push _) fun _ => FrMonoM.bind FrMonoM.get fun _ =>
          FrMonoM.bind (FrMonoM.modify fun _ => rfl) fun _ =>
            FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (FrMonoM.push _) fun _ =>
              FrMonoM.bind (FrMonoM.modP _) fun _ => FrMonoM.bind (FrMonoM.rd _) fun _ =>
                FrMonoM.bind (FrMonoM.rd _) fun _ => FrMonoM.modify fun _ => rfl

theorem interrupt_fr_mono : FrMonoM NesMario.interrupt := by
  unfold NesMario.interrupt
  refine FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (FrMonoM.rd _) fun _ =>
    FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (FrMonoM.rd _) fun _ =>
      FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (FrMonoM.push _) fun _ =>
        FrMonoM.bind (FrMonoM.push _) fun _ => FrMonoM.bind FrMonoM.get fun g => ?_
  cases h : g.nmiShould
  · exact FrMonoM.bind (FrMonoM.fault _) fun _ =>
      FrMonoM.bind (FrMonoM.modify fun _ => rfl) fun _ =>
        FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (FrMonoM.push _) fun _ =>
          FrMonoM.bind (FrMonoM.modP _) fun _ => FrMonoM.bind (FrMonoM.rd _) fun _ =>
            FrMonoM.bind (FrMonoM.rd _) fun _ => FrMonoM.modify fun _ => rfl
  · exact FrMonoM.bind (FrMonoM.modify fun _ => rfl) fun _ =>
      FrMonoM.bind FrMonoM.get fun _ => FrMonoM.bind (FrMonoM.push _) fun _ =>
        FrMonoM.bind (FrMonoM.modP _) fun _ => FrMonoM.bind (FrMonoM.rd _) fun _ =>
          FrMonoM.bind (FrMonoM.rd _) fun _ => FrMonoM.modify fun _ => rfl

theorem cpuTick_frameReady_mono (n : Nes) (h : n.frameReady = true) :
    (cpuTick.run n).2.frameReady = true := by
  cases hf : n.frozen
  · rw [cpuTick_run_of_not_frozen n hf]
    have hm : FrMonoM cpuTickBody := by
      unfold cpuTickBody
      refine FrMonoM.bind FrMonoM.fetch fun opc => ?_
      rcases opTable[opc.toNat]! with ⟨mn, md⟩
      dsimp only
      refine FrMonoM.bind (addr_fr_mono md) fun _ =>
        FrMonoM.bind (exec_fr_mono mn) fun _ => FrMonoM.bind FrMonoM.get fun t => ?_
      split
      · exact interrupt_fr_mono
      · exact FrMonoM.pure ()
    exact hm n h
  · have heq : (cpuTick.run n).2 = n := by
      change (StateT.run (get >>= fun g : Nes => if g.frozen then pure () else cpuTickBody) n).2 = n
      rw [StateT.run_bind, StateT.run_get]
      change (StateT.run (if n.frozen = true then pure () else cpuTickBody) n).2 = n
      rw [hf, ite_eq_left rfl]; rfl
    rw [heq]; exact h

/-! ## 5. `NesMario.reset`, `smbBootState`, `stepAux`, and `NesMario.step` -/

private theorem tick_reset_coords (s : Nes) (hdx : s.dx = 0xFF00) (hdy : s.dy = 0xFF00) :
    PpuCoordsValid (Ppu.tick s) := by
  have hgt : s.dx > 339 := by rw [hdx]; decide
  rw [Ppu.tick, ite_eq_left hgt]
  refine ⟨?_, ?_⟩
  · rw [Ppu_tickWrap_dy_toNat, hdy]; decide
  · rw [Ppu_tickWrap_dx]; decide

private theorem rawWrite_of_reset_coords (s : Nes) (a : UInt16) (v : UInt8)
    (hdx : s.dx = 0xFF00) (hdy : s.dy = 0xFF00) :
    PpuCoordsValid (rawWrite s a v) := by
  have h1 : PpuCoordsValid (Ppu.tick (apuTick s)) := tick_reset_coords (apuTick s) hdx hdy
  have h2 : PpuCoordsValid (ppu3pre (apuTick s)) := Ppu_tick_coordsValid _ h1
  have hm := writeCpu_coords_fr (ppu3pre (apuTick s)) a v
  change PpuCoordsValid (Ppu.tick (writeCpu (ppu3pre (apuTick s)) a v))
  exact Ppu_tick_coordsValid _ ⟨by rw [hm.2.1]; exact h2.1, by rw [hm.1]; exact h2.2⟩

theorem reset_ppuCoordsValid (n : Nes) : PpuCoordsValid (NesMario.reset n) := by
  unfold NesMario.reset
  dsimp only
  have hw1 : PpuCoordsValid (rawWrite { n with
      frozen := false, nmiLine := false, s := n.s - 3, p := n.p ||| Flag.I,
      pc := vecAt n 0xFFFC,
      dx := 0xFF00, dy := 0xFF00, rend := false, rendDelayed := false,
      preventVbl := false, incMode := false, fgTable := false, bgTable := false,
      fgLarge := false, nmiEnable := false, gray := false, bgLeft := false,
      fgLeft := false, bgOn := false, fgOn := false, emph := 0, w := false,
      t := 0, v := 0, fineX := 0, wrDelay := 0, rdDelay := 0, buf := 0,
      oddLatch := false, apuLatch := false } 0x4015 0) :=
    rawWrite_of_reset_coords _ 0x4015 0 rfl rfl
  have hw2 := (rawWrite_progress _ 0x4017 0 hw1).1
  have hfold : ∀ (l : List Nat) (s : Nes), PpuCoordsValid s →
      PpuCoordsValid (l.foldl (fun acc _ => dummyRead acc) s) := by
    intro l
    induction l with
    | nil => intro s hs; exact hs
    | cons _ ls ih => intro s hs; exact ih (dummyRead s) (dummyRead_coordsValid s hs)
  exact hfold (List.range 8) _ hw2

theorem smbBootState_ppuCoordsValid : PpuCoordsValid smbBootState :=
  reset_ppuCoordsValid _

theorem stepAux_ppuCoordsValid (pad : UInt8) : ∀ (fuel : Nat) (s : Nes),
    PpuCoordsValid s → PpuCoordsValid (stepAux pad fuel s)
  | 0, s, hc => hc
  | fuel + 1, s, hc => by
    by_cases hfr : s.frameReady = true
    · rw [stepAux_succ_of_frameReady pad fuel s hfr]
      exact hc
    · rw [stepAux_succ_of_not_frameReady pad fuel s (Bool.eq_false_iff.mpr hfr)]
      dsimp only
      have hc' := cpuTick_ppuCoordsValid s hc
      split
      · exact hc'
      · exact stepAux_ppuCoordsValid pad fuel _ hc'

theorem step_ppuCoordsValid (pad : UInt8) (n : Nes) (fuel : Nat) (hc : PpuCoordsValid n) :
    PpuCoordsValid (NesMario.step pad n fuel) :=
  stepAux_ppuCoordsValid pad fuel { n with pad1 := pad } hc

/-! ## 6. Master Unconditional Termination Bridges (`HaltsReadyV2` & `TraceHaltsReadyV2`) -/

theorem haltsReadyV2_mono {f1 f2 : Nat} {s : Nes} (hle : f1 ≤ f2)
    (h : HaltsReadyV2 f1 s) : HaltsReadyV2 f2 s := by
  induction f1 generalizing f2 s with
  | zero => exact False.elim h
  | succ k ih =>
    cases f2 with
    | zero => omega
    | succ m =>
      rcases h with hfr | ⟨hres, hrest⟩
      · exact Or.inl hfr
      · exact Or.inr ⟨hres, ih (by omega) hrest⟩

/-- Pure per-tick residual predicate along a single frame (**zero fuel/termination bound**). -/
def FrameResidualsV2 (s : Nes) : Prop :=
  ∀ i : Nat, (∀ j ≤ i, (Bounds.tickN j s).frameReady = false) →
    GlobalResidualV2 (Bounds.tickN i s)

/-- Pad-driven multi-frame per-tick residual predicate (**zero fuel/termination bound**). -/
def TraceResidualsV2 : List UInt8 → Nes → Prop
  | [], _ => True
  | pad :: rest, n =>
      FrameResidualsV2 { n with pad1 := pad } ∧ TraceResidualsV2 rest (NesMario.step pad n)

private theorem tickN_succ_right_f (j : Nat) (s : Nes) :
    Bounds.tickN (j + 1) s = Bounds.tickN j (tickStep s) := by
  induction j generalizing s with
  | zero => rw [tickN_succ, tickN_zero, tickN_zero]; rfl
  | succ r ih => rw [tickN_succ]; exact ih (tickStep s)

private theorem frameResidualsV2_step {s : Nes} (hfr : s.frameReady = false)
    (h : FrameResidualsV2 s) : FrameResidualsV2 (tickStep s) := by
  intro i hi
  have hall : ∀ j ≤ i + 1, (Bounds.tickN j s).frameReady = false := by
    intro j hj
    cases j with
    | zero => rw [tickN_zero]; exact hfr
    | succ m =>
      rw [tickN_succ_right_f]
      exact hi m (by omega)
  have hr := h (i + 1) hall
  rw [tickN_succ_right_f] at hr
  exact hr

private theorem haltsReadyV2_aux_of_dots :
    ∀ (d : Nat) (s : Nes),
      ppuDotsTo241_1 s.dy.toNat s.dx.toNat ≤ d →
      GlobalSafeInv s →
      PpuCoordsValid s →
      FrameResidualsV2 s →
      HaltsReadyV2 (d / 3 + 2) s
  | d, s, hd, hg, hc, hres => by
    by_cases hfr : s.frameReady = true
    · exact Or.inl hfr
    · have hfr' : s.frameReady = false := Bool.eq_false_iff.mpr hfr
      have hr0 : GlobalResidualV2 s := by
        simpa [tickN_zero] using hres 0 (fun j hj => by
          have : j = 0 := by omega
          subst this; simpa [tickN_zero] using hfr')
      have hg' : GlobalSafeInv (tickStep s) := globalSafeInv_step_of_residualV2 s hg hr0
      have hp := cpuTick_progress s hc hg.1.1.2.2.1
      have hres' : FrameResidualsV2 (tickStep s) := frameResidualsV2_step hfr' hres
      by_cases hfr1 : (tickStep s).frameReady = true
      · exact Or.inr ⟨hr0, Or.inl hfr1⟩
      · have hfr1' : (tickStep s).frameReady = false := Bool.eq_false_iff.mpr hfr1
        have hdec : ppuDotsTo241_1 (tickStep s).dy.toNat (tickStep s).dx.toNat + 3 ≤ d := by
          have h3 := hp.2.2 hfr1'
          change ppuDotsTo241_1 (tickStep s).dy.toNat (tickStep s).dx.toNat + 3 ≤
            ppuDotsTo241_1 s.dy.toNat s.dx.toNat at h3
          omega
        have hrec := haltsReadyV2_aux_of_dots (d - 3) (tickStep s) (by omega) hg' hp.1 hres'
        have hfuel : (d - 3) / 3 + 2 ≤ d / 3 + 1 := by omega
        exact Or.inr ⟨hr0, haltsReadyV2_mono hfuel hrec⟩
termination_by d => d

/-- Exact `29,782`-tick termination bound from any `GlobalSafeInv` + `PpuCoordsValid` state. -/
theorem haltsReadyV2_29782_of_step_inv (s : Nes)
    (hg : GlobalSafeInv s) (hc : PpuCoordsValid s) (hres : FrameResidualsV2 s) :
    HaltsReadyV2 maxCpuTicksPerFrame s :=
  haltsReadyV2_mono (ppuDots_div3_add2_le_max s.dy.toNat s.dx.toNat)
    (haltsReadyV2_aux_of_dots (ppuDotsTo241_1 s.dy.toNat s.dx.toNat) s (Nat.le_refl _) hg hc hres)

/-- **Master single-frame unconditional termination theorem**: per-tick `GlobalResidualV2` implies
`HaltsReadyV2 200000 s` with **zero fuel or termination hypothesis**! -/
theorem haltsReadyV2_200000_of_step_inv (s : Nes)
    (hg : GlobalSafeInv s) (hc : PpuCoordsValid s) (hres : FrameResidualsV2 s) :
    HaltsReadyV2 200000 s :=
  haltsReadyV2_mono maxCpuTicksPerFrame_le_200000 (haltsReadyV2_29782_of_step_inv s hg hc hres)

/-- Predicate-invariant version of `haltsReadyV2_200000_of_step_inv`: if `Inv` holds at `s`,
implies `GlobalSafeInv` + `PpuCoordsValid`, and on every pre-boundary tick yields
`GlobalResidualV2` and preserves `Inv`, then `HaltsReadyV2 29782 s` and `HaltsReadyV2 200000 s`
hold automatically. -/
theorem haltsReadyV2_200000_of_global_pred (Inv : Nes → Prop) (s : Nes)
    (hs : Inv s)
    (hinv : ∀ n, Inv n → GlobalSafeInv n ∧ PpuCoordsValid n)
    (hstep : ∀ n, Inv n → n.frameReady = false → GlobalResidualV2 n ∧ Inv (tickStep n)) :
    HaltsReadyV2 maxCpuTicksPerFrame s ∧ HaltsReadyV2 200000 s := by
  have hres : FrameResidualsV2 s := by
    have hiter : ∀ k : Nat, (∀ j < k, (Bounds.tickN j s).frameReady = false) → Inv (Bounds.tickN k s) := by
      intro k
      induction k with
      | zero => intro _; simpa [tickN_zero] using hs
      | succ m ih =>
        intro hall
        have hm := ih (fun j hj => hall j (by omega))
        have hstep_m := (hstep _ hm (hall m (Nat.lt_succ_self m))).2
        have hsucc : Bounds.tickN (m + 1) s = tickStep (Bounds.tickN m s) := by
          have : ∀ (r : Nat) (x : Nes), Bounds.tickN (r + 1) x = tickStep (Bounds.tickN r x) := by
            intro r; induction r with
            | zero => intro x; rw [tickN_succ, tickN_zero, tickN_zero]; rfl
            | succ t iht => intro x; rw [tickN_succ, iht, ← tickN_succ]
          exact this m s
        rw [hsucc]; exact hstep_m
    intro i hi
    exact (hstep _ (hiter i (fun j hj => hi j (Nat.le_of_lt hj))) (hi i (Nat.le_refl i))).1
  have ⟨hg, hc⟩ := hinv s hs
  exact ⟨haltsReadyV2_29782_of_step_inv s hg hc hres, haltsReadyV2_200000_of_step_inv s hg hc hres⟩

/-- Multi-frame unconditional termination bridge: derives `TraceHaltsReadyV2 pads n` from pure
per-tick `TraceResidualsV2 pads n` (zero fuel or termination hypothesis!). -/
theorem traceHaltsReadyV2_of_globalResidual_inv_from :
    ∀ (pads : List UInt8) (n : Nes),
      GlobalSafeInv n → PpuCoordsValid n → TraceResidualsV2 pads n → TraceHaltsReadyV2 pads n
  | [], _, _, _, _ => trivial
  | pad :: rest, n, hg, hc, ⟨hres, hrest⟩ => by
    have hhalt : HaltsReadyV2 200000 { n with pad1 := pad } :=
      haltsReadyV2_200000_of_step_inv { n with pad1 := pad }
        (globalSafeInv_pad1 n pad hg) (ppuCoordsValid_pad1 n pad hc) hres
    have hg' : GlobalSafeInv (NesMario.step pad n) :=
      (stepAux_globalSafeInv_of_haltsReadyV2 pad 200000 { n with pad1 := pad }
        (globalSafeInv_pad1 n pad hg) hhalt).2.2.2.2
    have hc' : PpuCoordsValid (NesMario.step pad n) := step_ppuCoordsValid pad n 200000 hc
    exact ⟨hhalt, traceHaltsReadyV2_of_globalResidual_inv_from rest (NesMario.step pad n) hg' hc' hrest⟩

/-- **Master boot-rooted unconditional termination theorem**: from `smbBootState`, per-tick
`GlobalResidualV2` (`TraceResidualsV2`) automatically yields `TraceHaltsReadyV2` with **zero fuel
or termination hypothesis**! -/
theorem traceHaltsReadyV2_of_globalResidual_inv (pads : List UInt8)
    (hres : TraceResidualsV2 pads smbBootState) :
    TraceHaltsReadyV2 pads smbBootState :=
  traceHaltsReadyV2_of_globalResidual_inv_from pads smbBootState
    globalSafeInv_boot smbBootState_ppuCoordsValid hres

/-- End-to-end capstone link from pure per-tick `TraceResidualsV2` (zero fuel/termination
hypothesis!) to `GameState.next` exactness, `frameBoundary smbRom`, `StackClosureInv`, and
`GlobalSafeInv`. -/
theorem smb_runFrames_globalSafeInv_of_residual_inv (pads : List UInt8)
    (hres : TraceResidualsV2 pads smbBootState) :
    runAbs smbRom pads (abs smbBootState) =
      .ok (abs (Endgame.run NesMario.step smbBootState pads)) ∧
    frameBoundary smbRom (Endgame.run NesMario.step smbBootState pads) ∧
    StackClosureInv (Endgame.run NesMario.step smbBootState pads) ∧
    GlobalSafeInv (Endgame.run NesMario.step smbBootState pads) :=
  smb_runFrames_globalSafeInv_v2 pads (traceHaltsReadyV2_of_globalResidual_inv pads hres)

end NesMario.Proofs

#print axioms NesMario.Proofs.ppuDotsTo241_1_lt
#print axioms NesMario.Proofs.ppuDotsTo241_1_eq_zero_iff
#print axioms NesMario.Proofs.Ppu_tick_coordsValid
#print axioms NesMario.Proofs.Ppu_tick_frameReady_mono
#print axioms NesMario.Proofs.Ppu_tick_dots_step
#print axioms NesMario.Proofs.Ppu_tick_dots_lt
#print axioms NesMario.Proofs.rawRead_progress
#print axioms NesMario.Proofs.rawWrite_progress
#print axioms NesMario.Proofs.rawDummy_progress
#print axioms NesMario.Proofs.dma_progress
#print axioms NesMario.Proofs.busRead_progress
#print axioms NesMario.Proofs.addr_progM
#print axioms NesMario.Proofs.exec_progM
#print axioms NesMario.Proofs.interrupt_progM
#print axioms NesMario.Proofs.cpuTick_ppuCoordsValid
#print axioms NesMario.Proofs.cpuTick_frameReady_mono
#print axioms NesMario.Proofs.cpuTick_progress
#print axioms NesMario.Proofs.reset_ppuCoordsValid
#print axioms NesMario.Proofs.smbBootState_ppuCoordsValid
#print axioms NesMario.Proofs.step_ppuCoordsValid
#print axioms NesMario.Proofs.haltsReadyV2_29782_of_step_inv
#print axioms NesMario.Proofs.haltsReadyV2_200000_of_step_inv
#print axioms NesMario.Proofs.haltsReadyV2_200000_of_global_pred
#print axioms NesMario.Proofs.traceHaltsReadyV2_of_globalResidual_inv
#print axioms NesMario.Proofs.smb_runFrames_globalSafeInv_of_residual_inv
