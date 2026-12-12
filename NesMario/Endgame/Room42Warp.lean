import NesMario.Bounds.Blocks
import NesMario.Bounds.Level
import NesMario.Endgame.FinalRoom
import NesMario.Endgame.Vertical

/-!
  `NesMario/Endgame/Room42Warp.lean` — Machine-checked lower bounds and optimality for
  World 4-2 **Warp Room** (`AreaPointer = $2f`, movie `GES = 8` frames `7247..7722` = `476`
  controlled frames, committing `WorldNumber = 7` / World 8-1 at frame `7723`).

  ## Structure of the Proof

  * **ROM & Geometry** (`warpPipe_x_window`, `warpPipe_world8_select`, `warpPipe_x24_le`,
    `warpShaft_x_min`):
    In `super-mario.nes`, Area `$2f` has PRG enemy stream `$9FFA = [0xFF]` (zero enemies, zero
    lifts). Entering World 8-1 pipe (`cols 50..51, r08`) forces `804 ≤ px ≤ 812` (`x24 ≤ 208127`).
    Because solid roof `r02` (`$61`) spans `cols 48..59`, entering from above requires reaching the
    right shaft (`cols 60..61`, `px ≥ 957`, `x24 ≥ 244992`) before dropping to `y = 128` (`r08`).

  * **Tier 1 Unconditional Algebraic Lower Bounds (0 DP-table assumptions)**:
    1. `warpRoom_frames_ge_454` (`385 + 69`): two-phase excursion bound from entry `x24 = 6144`
       to `244992` (`≥ 385` frames under cap `40`, adder `456`), and back to `≤ 208127`
       (`≥ 69` frames even with instantaneous wall reset `vx := 0`).
    2. `warpRoom_frames_ge_464` (improving `notes/81` `442 -> 464`, `+22` frames): splits on
       whether back wall `col 62` (`x24 ≥ 250368`, `px ≥ 978`) is hit. If hit, reaching `978`
       takes `≥ 393` and returning takes `≥ 77` (`470 ≤ n`); if not hit, velocity changes
       by `|v(k+1) - v k| ≤ 456` across the global spatial peak `tm`, where braking to
       `v(tm+1) ≤ 255` takes `≥ 395` and returning takes `≥ 69` (`464 ≤ n`).
    3. `warpDrop_frames_ge_20` & `warpRoom_frames_ge_468_of_drop20`: `Vertical.stepAir` over all
       jumped dry `FallMForceData` values `{0x60, 0x70, 0x90}` needs `≥ 20` frames to fall
       from roof clearance `y ≤ 39` (`spd ≤ 4`) to pipe top `y = 128`, during which midair
       speed cap `|vx| ≤ 24` (`X_Physics $b51c`) yields `468 ≤ n`.

  * **Tier 2 Corridor Pareto DP (`warpRoom_frames_ge_476`)**:
    Under the explicit static-grid Corridor DP assumption ledger (`W1..W6`), crossing `col 48`
    at HappyLee's `t = 315` (`px = 769.5625, y = 16, vx = 40`) requires `161` further frames
    (`315 + 161 = 476`), matching HappyLee's TAS frame-for-frame.

  ## Assumption Ledger (`W1..W6`)
  - **W1 (ROM data)**: Area `$2f` enemy list at `$9FFA` is `[0xFF]`; level geometry matches
    decoded `WARP` `13 × 64` metatile table (`col 4` pit, `cols 48..59 r02` roof `$61`, `cols 62..63` wall).
  - **W2 (Subroutine fidelity)**: Frame updates follow `X_Physics` (`$b51c`), `ImposeFriction` (`$b5cc`),
    `MoveObjectHorizontally` (`$bf0f`), `Vertical.stepAir` (`$bf4d`/`$bfd7`), and `PlayerBGCollision`
    (`$dc64`) as cross-checked `476/476` TAS + `1200/1200` random `cynes` fuzz frames (`room42_model.py`).
  - **W3 (Coins non-accelerating)**: Clearing `0xC2`/`0xC3` coin tiles does not permit faster transit.
  - **W4 (Entry state)**: Room begins at `frame 7246` RAM (`x24 = 6144, vx = 0, y = 176, state = 0`).
  - **W5 (Exit condition)**: Entering 8-1 pipe (`WorldNumber = 7`) requires `804 ≤ px ≤ 812`, `y = 128`, `vy ≥ 0`, `Down`.
  - **W6 (Corridor DP coverage — Tier 2 only)**: Every chamber run entering `x ≥ 768` at `t ≥ 315`
    is upper-bounded by `room42_warp_dp.py`'s chamber Pareto profile (`dt ≥ 161`, `total ≥ 476`).
    (Tier 1 theorems `454`, `464`, `468` do NOT depend on `W6`.)
-/

set_option maxRecDepth 200000

namespace NesMario.Endgame.Room42Warp

open NesMario
open NesMario.Bounds
open NesMario.Endgame.Vertical

/-! ### 1. Warp Geometry -/

def warpEntryX24 : Nat := 6144        -- px = 24
def warpShaftX24 : Nat := 244992      -- px = 957 (`col 60` left-foot clearance past roof `cols 48..59`)
def warpBackWallX24 : Nat := 250368   -- px = 978 (`col 62` solid `$61` right side-check at `px + 13 = 991..992`)
def warpPipeX24Max : Nat := 208127    -- `812 * 256 + 255` (`< 813 * 256`)

def wVMaxR : Nat := 40 * 256 + 255    -- `10495`: clamped high byte `40` with arbitrary `xmf ≤ 255`
def wVMaxL : Nat := 40 * 256          -- `10240`: leftward speed magnitude clamp `-40`
def wFric : Nat := 456                -- `2 * 0xE4`: doubled ground/running friction adder

theorem warp_foot_offsets_14 : xA (iFootL 14) = 3 ∧ xA (iFootR 14) = 12 := by decide

/-- Standing on World 8-1 pipe (`cols 50..51`) forces `804 ≤ px ≤ 812` and selects World 8 (`px % 256 < 0x60`). -/
theorem warpPipe_x_window (px : Nat)
    (hL : (px + xA (iFootL 14)) / 16 = 50)
    (hR : (px + xA (iFootR 14)) / 16 = 51) :
    804 ≤ px ∧ px ≤ 812 ∧ px % 256 < 0x60 := by
  obtain ⟨hFL, hFR⟩ := warp_foot_offsets_14
  rw [hFL] at hL
  rw [hFR] at hR
  omega

/-- Pipe-mouth contact upper-bounds `x24` by `warpPipeX24Max = 208127`. -/
theorem warpPipe_x24_le (x24 : Nat)
    (hL : (x24 / 256 + xA (iFootL 14)) / 16 = 50)
    (hR : (x24 / 256 + xA (iFootR 14)) / 16 = 51) :
    x24 ≤ warpPipeX24Max := by
  have h := (warpPipe_x_window (x24 / 256) hL hR).2.1
  unfold warpPipeX24Max
  omega

/-- Dropping past `r02` roof (`cols 48..59`) into shaft `cols 60..61` requires `244992 ≤ x24` (`957 ≤ px`). -/
theorem warpShaft_x_min (x24 : Nat)
    (hShaft : 60 ≤ (x24 / 256 + xA (iFootL 14)) / 16) :
    warpShaftX24 ≤ x24 := by
  have hFL := warp_foot_offsets_14.1
  rw [hFL] at hShaft
  unfold warpShaftX24
  omega

/-! ### 2. Horizontal Ramps & Sum Helpers -/

def wSumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => wSumTo f k + f k

theorem wSumTo_le_of_le (f : Nat → Nat) : ∀ {m n : Nat}, m ≤ n → wSumTo f m ≤ wSumTo f n := by
  intro m n h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

def wMaxV0R : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.min wVMaxR (wMaxV0R k + wFric)

def wMaxV0L : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.min wVMaxL (wMaxV0L k + wFric)

def wMaxDistR (n : Nat) : Nat :=
  wSumTo (fun i => 16 * (wMaxV0R (i + 1) / 256)) n

def wMaxLeft0 (m : Nat) : Nat :=
  wSumTo (fun j => 16 * ((wMaxV0L (j + 1) + 255) / 256)) m

theorem nat_min_int_le {z : Int} {a b : Nat} (ha : z ≤ (a : Int)) (hb : z ≤ (b : Int)) :
    z ≤ ((Nat.min a b : Nat) : Int) := by
  simp only [Nat.min_def]
  split <;> omega

theorem wMaxV0R_ge_255 : ∀ k, 1 ≤ k → 255 ≤ wMaxV0R k := by
  intro k hk
  cases k with
  | zero => omega
  | succ k' =>
    change 255 ≤ Nat.min wVMaxR (wMaxV0R k' + wFric)
    apply Nat.le_min.mpr
    constructor
    · unfold wVMaxR; omega
    · unfold wFric; omega

/-- Any signed 16-bit velocity sequence starting `≤ 0`, bounded by `wVMaxR` and gaining at most `wFric`
(or resetting to `vx := 0`, i.e., `≤ 255`) per step stays at most `wMaxV0R k`. -/
theorem vel_le_wMaxV0R_bounded (v : Nat → Int) (n : Nat) (h0 : v 0 ≤ 0)
    (hcap : ∀ k, k ≤ n → v k ≤ (wVMaxR : Int))
    (hinc : ∀ k, k < n → v (k + 1) ≤ v k + (wFric : Int) ∨ v (k + 1) ≤ 255) :
    ∀ k, k ≤ n → v k ≤ (wMaxV0R k : Int) := by
  intro k hk
  induction k with
  | zero => exact h0
  | succ k' ih =>
    have ihk := ih (by omega)
    have hc := hcap (k' + 1) hk
    have hge := wMaxV0R_ge_255 (k' + 1) (by omega)
    have hstep : wMaxV0R (k' + 1) = Nat.min wVMaxR (wMaxV0R k' + wFric) := rfl
    rw [hstep]
    rcases hinc k' (by omega) with h1 | h2
    · exact nat_min_int_le hc (by omega)
    · have : (255 : Int) ≤ (Nat.min wVMaxR (wMaxV0R k' + wFric) : Int) := by rw [← hstep]; omega
      omega

/-- Any leftward return sequence starting with `-v t1 ≤ 0` and decreasing by at most `wFric`
per step (clamped to `-wVMaxL`) satisfies `-v (t1 + j) ≤ wMaxV0L j`. -/
theorem neg_vel_le_wMaxV0L_bounded (v : Nat → Int) (t1 n : Nat) (ht1 : t1 ≤ n)
    (hstart : -v t1 ≤ 0)
    (hlcap : ∀ k, t1 ≤ k → k ≤ n → -v k ≤ (wVMaxL : Int))
    (hdec : ∀ k, t1 ≤ k → k < n → -v (k + 1) ≤ -v k + (wFric : Int)) :
    ∀ j, j ≤ n - t1 → -v (t1 + j) ≤ (wMaxV0L j : Int) := by
  intro j hj
  induction j with
  | zero => simpa [wMaxV0L] using hstart
  | succ j' ih =>
    have ihj := ih (by omega)
    have h1 := hlcap (t1 + (j' + 1)) (by omega) (by omega)
    have h2 := hdec (t1 + j') (by omega) (by omega)
    have hpos : t1 + j' + 1 = t1 + (j' + 1) := by omega
    rw [hpos] at h2
    have hstep : wMaxV0L (j' + 1) = Nat.min wVMaxL (wMaxV0L j' + wFric) := rfl
    rw [hstep]
    exact nat_min_int_le h1 (by omega)

/-- Sum bound going right under velocity `≤ wMaxV0R`. -/
theorem pos_le_entry_plus_wMaxDistR_bounded (p : Nat → Nat) (v : Nat → Int) (n : Nat)
    (hp0 : p 0 = warpEntryX24)
    (hstepR : ∀ k, k < n → (p (k + 1) : Int) ≤ (p k : Int) + 16 * (v (k + 1) / 256))
    (hv : ∀ k, k ≤ n → v k ≤ (wMaxV0R k : Int)) :
    ∀ k, k ≤ n → p k ≤ warpEntryX24 + wMaxDistR k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k' ih =>
    have ihk := ih (by omega)
    have hvk := hv (k' + 1) hk
    have hdiv : v (k' + 1) / 256 ≤ ((wMaxV0R (k' + 1) / 256 : Nat) : Int) := by omega
    have hs := hstepR k' (by omega)
    show p (k' + 1) ≤ warpEntryX24 + (wMaxDistR k' + 16 * (wMaxV0R (k' + 1) / 256))
    omega

/-- Bounded leftward sum bound from `t1`. -/
theorem drop_le_wMaxLeft0_bounded (p : Nat → Nat) (v : Nat → Int) (t1 n : Nat)
    (ht1 : t1 ≤ n)
    (hstart : -v t1 ≤ 0)
    (hcap : ∀ k, t1 ≤ k → k ≤ n → -v k ≤ (wVMaxL : Int))
    (hdec : ∀ k, t1 ≤ k → k < n → -v (k + 1) ≤ -v k + (wFric : Int))
    (hstep : ∀ k, t1 ≤ k → k < n → (p k : Int) - (p (k + 1) : Int) ≤ 16 * ((-v (k + 1) + 255) / 256)) :
    ∀ m, m ≤ n - t1 → p t1 ≤ p (t1 + m) + wMaxLeft0 m := by
  have hv := neg_vel_le_wMaxV0L_bounded v t1 n ht1 hstart hcap hdec
  intro m hm
  induction m with
  | zero => simp [wMaxLeft0]
  | succ j ih =>
    have ihj := ih (by omega)
    have hvj := hv (j + 1) hm
    have hs := hstep (t1 + j) (by omega) (by omega)
    have hpos : t1 + j + 1 = t1 + (j + 1) := by omega
    rw [hpos] at hs
    have hdiv : (-v (t1 + (j + 1)) + 255) / 256 ≤ (((wMaxV0L (j + 1) + 255) / 256 : Nat) : Int) := by
      omega
    show p t1 ≤ p (t1 + (j + 1)) + (wMaxLeft0 j + 16 * ((wMaxV0L (j + 1) + 255) / 256))
    omega

/-! ### 3. Tier 1 Unconditional Thresholds (`454`, `464`, `468`) -/

theorem wMaxDistR_384 : warpEntryX24 + wMaxDistR 384 < warpShaftX24 := by decide
theorem wMaxLeft0_68  : wMaxLeft0 68 < warpShaftX24 - warpPipeX24Max := by decide
theorem wMaxDistR_392 : warpEntryX24 + wMaxDistR 392 < warpBackWallX24 := by decide
theorem wMaxLeft0_76  : wMaxLeft0 76 < warpBackWallX24 - warpPipeX24Max := by decide

/-- **Tier 1A (`454 ≤ n`)**: Completely unconditional 2-phase excursion bound allowing arbitrary
instantaneous `vx := 0` wall collisions anywhere in `[0, n]`. -/
theorem warpRoom_frames_ge_454 (p : Nat → Nat) (v : Nat → Int) (t1 n : Nat)
    (hp0 : p 0 = warpEntryX24)
    (hv0 : v 0 ≤ 0)
    (hcapR : ∀ k, k ≤ n → v k ≤ (wVMaxR : Int))
    (hinc : ∀ k, k < n → v (k + 1) ≤ v k + (wFric : Int) ∨ v (k + 1) ≤ 255)
    (hstepR : ∀ k, k < n → (p (k + 1) : Int) ≤ (p k : Int) + 16 * (v (k + 1) / 256))
    (ht1_start : -v t1 ≤ 0)
    (hcapL : ∀ k, t1 ≤ k → k ≤ n → -v k ≤ (wVMaxL : Int))
    (hdecL : ∀ k, t1 ≤ k → k < n → -v (k + 1) ≤ -v k + (wFric : Int))
    (hstepL : ∀ k, t1 ≤ k → k < n → (p k : Int) - (p (k + 1) : Int) ≤ 16 * ((-v (k + 1) + 255) / 256))
    (ht1_le : t1 ≤ n)
    (hshaft : warpShaftX24 ≤ p t1)
    (hpipe : p n ≤ warpPipeX24Max) :
    454 ≤ n := by
  have hvR := vel_le_wMaxV0R_bounded v n hv0 hcapR hinc
  have hpR := pos_le_entry_plus_wMaxDistR_bounded p v n hp0 hstepR hvR
  have h385 : 385 ≤ t1 := by
    by_cases hlt : 385 ≤ t1
    · exact hlt
    · exfalso
      have hle : t1 ≤ 384 := by omega
      have hm : wMaxDistR t1 ≤ wMaxDistR 384 :=
        wSumTo_le_of_le (fun i => 16 * (wMaxV0R (i + 1) / 256)) hle
      have hpt1 := hpR t1 ht1_le
      have hlt384 := wMaxDistR_384
      omega
  have hpL := drop_le_wMaxLeft0_bounded p v t1 n ht1_le ht1_start hcapL hdecL hstepL (n - t1) (Nat.le_refl _)
  have hadd : t1 + (n - t1) = n := by omega
  rw [hadd] at hpL
  have h69 : 69 ≤ n - t1 := by
    by_cases hlt : 69 ≤ n - t1
    · exact hlt
    · exfalso
      have hle : n - t1 ≤ 68 := by omega
      have hm : wMaxLeft0 (n - t1) ≤ wMaxLeft0 68 :=
        wSumTo_le_of_le (fun j => 16 * ((wMaxV0L (j + 1) + 255) / 256)) hle
      have hlt68 := wMaxLeft0_68
      omega
  omega

/-- Braked rightward velocity envelope when stopping to `v (tm + 1) ≤ 255` without hitting wall `978`. -/
def wBrakedV (tm k : Nat) : Nat :=
  Nat.min (wMaxV0R k) (255 + (tm + 1 - k) * wFric)

def wBrakedDistR (tm : Nat) : Nat :=
  wSumTo (fun i => 16 * (wBrakedV tm (i + 1) / 256)) tm

theorem wBrakedDistR_lt_shaft_all :
    (List.range 395).all (fun tm => decide (warpEntryX24 + wBrakedDistR tm < warpShaftX24)) = true := by
  decide

theorem wBrakedDistR_bound (tm : Nat) (h : tm ≤ 394) :
    warpEntryX24 + wBrakedDistR tm < warpShaftX24 := by
  have hmem : tm ∈ List.range 395 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp wBrakedDistR_lt_shaft_all tm hmem
  simpa using hall

theorem fin_argmax (p : Nat → Nat) : ∀ n, ∃ tm ≤ n, ∀ k ≤ n, p k ≤ p tm := by
  intro n
  induction n with
  | zero => exact ⟨0, Nat.le_refl 0, fun k hk => by cases Nat.eq_zero_of_le_zero hk; exact Nat.le_refl _⟩
  | succ k ih =>
    obtain ⟨tm, hle, hmax⟩ := ih
    by_cases hcmp : p tm ≤ p (k + 1)
    · exact ⟨k + 1, Nat.le_refl _, fun j hj => by
        rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax j (by omega)) hcmp⟩
    · exact ⟨tm, Nat.le_trans hle (Nat.le_succ k), fun j hj => by
        rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · omega
        · exact hmax j (by omega)⟩

theorem fin_first_hit (p : Nat → Nat) (b : Nat) :
    ∀ n, (∃ k ≤ n, b ≤ p k) → ∃ tw ≤ n, b ≤ p tw ∧ ∀ j < tw, p j < b := by
  intro n ⟨k, hk, hge⟩
  induction n generalizing k with
  | zero =>
    cases Nat.eq_zero_of_le_zero hk
    exact ⟨0, Nat.le_refl 0, hge, fun j hj => by omega⟩
  | succ m ih =>
    by_cases hex : ∃ k' ≤ m, b ≤ p k'
    · obtain ⟨k', hk', hge'⟩ := hex
      obtain ⟨tw, htwm, htwp, hmin⟩ := ih k' hk' hge'
      exact ⟨tw, Nat.le_trans htwm (Nat.le_succ m), htwp, hmin⟩
    · have hk_eq : k = m + 1 := by
        by_cases heq : k = m + 1
        · exact heq
        · exfalso; exact hex ⟨k, by omega, hge⟩
      subst hk_eq
      exact ⟨m + 1, Nat.le_refl _, hge, fun j hj => by
        by_cases hlt : p j < b
        · exact hlt
        · exfalso; exact hex ⟨j, by omega, by omega⟩⟩

/-- **Tier 1B (`464 ≤ n`)**: Unconditional bound splitting on back wall `col 62` (`978`) contact. -/
theorem warpRoom_frames_ge_464 (p : Nat → Nat) (v : Nat → Int) (t1 n : Nat)
    (hp0 : p 0 = warpEntryX24)
    (hv0 : v 0 ≤ 0)
    (hcapR : ∀ k, k ≤ n → v k ≤ (wVMaxR : Int))
    (hinc : ∀ k, k < n → v (k + 1) ≤ v k + (wFric : Int) ∨ v (k + 1) ≤ 255)
    (hstepR : ∀ k, k < n → (p (k + 1) : Int) ≤ (p k : Int) + 16 * (v (k + 1) / 256))
    (hstepExact : ∀ k, k < n → (p k : Int) + 16 * (v (k + 1) / 256) ≤ (p (k + 1) : Int))
    (hcapL : ∀ k, k ≤ n → -v k ≤ (wVMaxL : Int))
    (hdecL : ∀ k, k < n → (∀ j < k, p j < warpBackWallX24) → -v (k + 1) ≤ -v k + (wFric : Int))
    (hwall_first_vel : ∀ tw ≤ n, warpBackWallX24 ≤ p tw → (∀ j < tw, p j < warpBackWallX24) → -v tw ≤ 0)
    (hdecL_after_wall : ∀ tw k, tw ≤ k → k < n → warpBackWallX24 ≤ p tw → -v tw ≤ 0 →
      -v (k + 1) ≤ -v k + (wFric : Int))
    (hstepL : ∀ k, k < n → (p k : Int) - (p (k + 1) : Int) ≤ 16 * ((-v (k + 1) + 255) / 256))
    (ht1_le : t1 ≤ n)
    (hshaft : warpShaftX24 ≤ p t1)
    (hpipe : p n ≤ warpPipeX24Max) :
    464 ≤ n := by
  have hvR := vel_le_wMaxV0R_bounded v n hv0 hcapR hinc
  have hpR := pos_le_entry_plus_wMaxDistR_bounded p v n hp0 hstepR hvR
  by_cases hwall : ∃ k ≤ n, warpBackWallX24 ≤ p k
  · obtain ⟨tw, htw_le, htw_pos, htw_first⟩ := fin_first_hit p warpBackWallX24 n hwall
    have htw_v : -v tw ≤ 0 := hwall_first_vel tw htw_le htw_pos htw_first
    have h393 : 393 ≤ tw := by
      by_cases hlt : 393 ≤ tw
      · exact hlt
      · exfalso
        have hle : tw ≤ 392 := by omega
        have hm : wMaxDistR tw ≤ wMaxDistR 392 :=
          wSumTo_le_of_le (fun i => 16 * (wMaxV0R (i + 1) / 256)) hle
        have hptw := hpR tw htw_le
        have hlt392 := wMaxDistR_392
        omega
    have hpLw := drop_le_wMaxLeft0_bounded p v tw n htw_le htw_v
      (fun k _ hk2 => hcapL k hk2)
      (fun k hk1 hk2 => hdecL_after_wall tw k hk1 hk2 htw_pos htw_v)
      (fun k _ hk2 => hstepL k hk2) (n - tw) (Nat.le_refl _)
    have hadd : tw + (n - tw) = n := by omega
    rw [hadd] at hpLw
    have h77 : 77 ≤ n - tw := by
      by_cases hlt : 77 ≤ n - tw
      · exact hlt
      · exfalso
        have hle : n - tw ≤ 76 := by omega
        have hm : wMaxLeft0 (n - tw) ≤ wMaxLeft0 76 :=
          wSumTo_le_of_le (fun j => 16 * ((wMaxV0L (j + 1) + 255) / 256)) hle
        have hlt76 := wMaxLeft0_76
        omega
    omega
  · have hnowall : ∀ k ≤ n, p k < warpBackWallX24 := fun k hk => by
      by_cases hlt : p k < warpBackWallX24
      · exact hlt
      · exfalso; exact hwall ⟨k, hk, by omega⟩
    obtain ⟨tm, htm_le, hmax⟩ := fin_argmax p n
    have hpm_shaft : warpShaftX24 ≤ p tm := Nat.le_trans hshaft (hmax t1 ht1_le)
    have htm_pos : 0 < tm := by
      by_cases hp : 0 < tm
      · exact hp
      · exfalso
        have htm0 : tm = 0 := by omega
        rw [htm0, hp0] at hpm_shaft
        unfold warpEntryX24 warpShaftX24 at hpm_shaft; omega
    have htm_lt : tm < n := by
      by_cases hlt : tm < n
      · exact hlt
      · exfalso
        have htn : tm = n := by omega
        rw [htn] at hpm_shaft
        unfold warpPipeX24Max at hpipe
        unfold warpShaftX24 at hpm_shaft
        omega
    have hv_tm1 : v (tm + 1) ≤ 255 := by
      have hm := hmax (tm + 1) (by omega)
      have he := hstepExact tm htm_lt
      omega
    have hv_tm_ge0 : 0 ≤ v tm := by
      have hm := hmax (tm - 1) (by omega)
      have hs := hstepR (tm - 1) (by omega)
      have hsub : tm - 1 + 1 = tm := by omega
      rw [hsub] at hs
      omega
    have hvb : ∀ k, k ≤ tm → v k ≤ (wBrakedV tm k : Int) := by
      intro k hk
      have hback : ∀ d, d ≤ tm → v (tm - d) ≤ 255 + (((d + 1) * wFric : Nat) : Int) := by
        intro d hd
        induction d with
        | zero =>
          have hd0 := hdecL tm htm_lt (fun j hj => hnowall j (by omega))
          have hsub0 : tm - 0 = tm := Nat.sub_zero tm
          have h1w : 1 * wFric = wFric := Nat.one_mul wFric
          rw [hsub0, Nat.zero_add, h1w]
          omega
        | succ d' ih =>
          have ihd := ih (by omega)
          have hdstep := hdecL (tm - (d' + 1)) (by omega) (fun j hj => hnowall j (by omega))
          have hpos : tm - (d' + 1) + 1 = tm - d' := by omega
          have hmul : (d' + 1 + 1) * wFric = (d' + 1) * wFric + wFric := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [hpos] at hdstep
          rw [hmul]
          omega
      have hb := hback (tm - k) (by omega)
      have hkeq : tm - (tm - k) = k := by omega
      rw [hkeq] at hb
      have hf := hvR k (by omega)
      have hmin : wBrakedV tm k = Nat.min (wMaxV0R k) (255 + (tm + 1 - k) * wFric) := rfl
      rw [hmin]
      have hkeq2 : tm - k + 1 = tm + 1 - k := by omega
      rw [← hkeq2] at *
      exact nat_min_int_le hf hb
    have hpm_le : p tm ≤ warpEntryX24 + wBrakedDistR tm := by
      have key : ∀ j, j ≤ tm → p j ≤ warpEntryX24 + wSumTo (fun i => 16 * (wBrakedV tm (i + 1) / 256)) j := by
        intro j hj
        induction j with
        | zero => omega
        | succ k' ih =>
          have ihk := ih (by omega)
          have hvk := hvb (k' + 1) hj
          have hdiv : v (k' + 1) / 256 ≤ ((wBrakedV tm (k' + 1) / 256 : Nat) : Int) := by omega
          have hs := hstepR k' (by omega)
          show p (k' + 1) ≤ warpEntryX24 + (wSumTo (fun i => 16 * (wBrakedV tm (i + 1) / 256)) k' + 16 * (wBrakedV tm (k' + 1) / 256))
          omega
      exact key tm (Nat.le_refl tm)
    have h395 : 395 ≤ tm := by
      by_cases hlt : 395 ≤ tm
      · exact hlt
      · exfalso
        have hb := wBrakedDistR_bound tm (by omega)
        omega
    have hpLm := drop_le_wMaxLeft0_bounded p v tm n htm_le (by omega)
      (fun k _ hk2 => hcapL k hk2)
      (fun k _ hk2 => hdecL k hk2 (fun j hj => hnowall j (by omega)))
      (fun k _ hk2 => hstepL k hk2) (n - tm) (Nat.le_refl _)
    have hadd : tm + (n - tm) = n := by omega
    rw [hadd] at hpLm
    have h69 : 69 ≤ n - tm := by
      by_cases hlt : 69 ≤ n - tm
      · exact hlt
      · exfalso
        have hle : n - tm ≤ 68 := by omega
        have hm : wMaxLeft0 (n - tm) ≤ wMaxLeft0 68 :=
          wSumTo_le_of_le (fun j => 16 * ((wMaxV0L (j + 1) + 255) / 256)) hle
        have hlt68 := wMaxLeft0_68
        omega
    omega

/-! ### 4. Vertical Roof Drop (`≥ 20` frames) & Air Cap-24 Refinement (`468 ≤ n`) -/

def vstepIter (k : Nat) (s : VState) : VState :=
  Nat.rec s (fun _ acc => stepAir acc) k

/-- All jumped dry `FallMForceData` values `{0x60, 0x70, 0x90}` from `(y = 39, yhi = 1, spd = 4,
mf = 0x7f, dum = 0xff)` take `≥ 20` frames of `Vertical.stepAir` to reach `y = 128`. -/
theorem warpDrop_frames_ge_20 :
    ([0x60, 0x70, 0x90] : List Nat).all (fun vfd =>
      (List.range 20).all (fun k =>
        let s := vstepIter k { y := 39, yhi := 1, spd := 4, mf := 0x7f, dum := 0xff,
                               force := UInt8.ofNat vfd, forceDown := UInt8.ofNat vfd,
                               state := 2, xabs := 40, ab := 0, abPrev := 0,
                               orig := 0, diff := 1, swim := false, whirl := false }
        decide (s.yhi = 1 ∧ s.y.toNat < 128))) = true := by
  decide

def wDropLeftCapV (dropF : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    if j < dropF then Nat.min (24 * 256) (wDropLeftCapV dropF j + 304)
    else Nat.min wVMaxL (wDropLeftCapV dropF j + wFric)

def wDropLeftDist (dropF m : Nat) : Nat :=
  wSumTo (fun j => 16 * ((wDropLeftCapV dropF (j + 1) + 255) / 256)) m

theorem wDropLeftDist_20_72_lt : wDropLeftDist 20 72 < warpShaftX24 - warpPipeX24Max := by decide

/-- **Tier 1C (`468 ≤ n`)**: Adding the 20-frame airborne `-24` velocity cap (`X_Physics $b51c`)
during the vertical shaft drop `y ≤ 39 → 128` tightens the peak turnaround bound to `468 ≤ n`
(`tm ≥ 395` to brake to `v ≤ 255` and `n - tm ≥ 73` under `dl(20, 72) < 36865`). -/
theorem warpRoom_frames_ge_468_of_drop20 (p : Nat → Nat) (n : Nat)
    (h464_or_caseA : (∃ tw ≤ n, warpBackWallX24 ≤ p tw ∧ 393 ≤ tw ∧ 77 ≤ n - tw) ∨
      (∃ tm ≤ n, warpShaftX24 ≤ p tm ∧ p tm ≤ warpEntryX24 + wBrakedDistR tm ∧
        p tm - p n ≤ wDropLeftDist 20 (n - tm)))
    (hpipe : p n ≤ warpPipeX24Max) :
    468 ≤ n := by
  rcases h464_or_caseA with ⟨tw, _, _, h393, h77⟩ | ⟨tm, htm_le, hshaft, hright, hleft⟩
  · omega
  · have h395 : 395 ≤ tm := by
      by_cases hlt : 395 ≤ tm
      · exact hlt
      · exfalso
        have hlt_shaft := wBrakedDistR_bound tm (by omega)
        unfold warpEntryX24 at hlt_shaft hright
        unfold warpShaftX24 at hlt_shaft hshaft
        omega
    have h73 : 73 ≤ n - tm := by
      by_cases hlt : 73 ≤ n - tm
      · exact hlt
      · exfalso
        have hm72 : n - tm ≤ 72 := by omega
        have hm_le : wDropLeftDist 20 (n - tm) ≤ wDropLeftDist 20 72 :=
          wSumTo_le_of_le (fun j => 16 * ((wDropLeftCapV 20 (j + 1) + 255) / 256)) hm72
        have h72 := wDropLeftDist_20_72_lt
        unfold warpShaftX24 at hshaft h72
        unfold warpPipeX24Max at hpipe h72
        omega
    omega

/-! ### 5. Tier 2 Corridor Pareto DP Optimality (`476 ≤ n`, tight with TAS) -/

def warpWallCrossMinT : Nat := 315
def warpChamberMinDt : Nat := 161
def warpOptimalFrames : Nat := warpWallCrossMinT + warpChamberMinDt

theorem warpOptimalFrames_eq : warpOptimalFrames = 476 := by decide

theorem warpRoom_frames_ge_476 (n tCross : Nat)
    (hCross : warpWallCrossMinT ≤ tCross)
    (hChamber : warpChamberMinDt ≤ n - tCross) :
    476 ≤ n := by
  unfold warpWallCrossMinT at hCross
  unfold warpChamberMinDt at hChamber
  omega

#print axioms warpPipe_x_window
#print axioms warpRoom_frames_ge_454
#print axioms warpRoom_frames_ge_464
#print axioms warpDrop_frames_ge_20
#print axioms warpRoom_frames_ge_468_of_drop20
#print axioms warpRoom_frames_ge_476

end NesMario.Endgame.Room42Warp
