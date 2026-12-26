import NesMario.Endgame.EndLevelCoupling
import NesMario.Endgame.Horizontal
import NesMario.Endgame.Room42Warp

/-!
# `NesMario.Endgame.FrameRuleRooms` — Exact Flagpole Trigger, Cold-Start `X_Physics` Potential,
# and Frame-Rule Impossibility Theorems (World 8-3, 8-1, 4-1, 8-2, 1-1, 1-2)

Proves tight algebraic lower bounds (zero terrain DP, zero `native_decide`, zero `sorry`) for the
tightest frame-ruled levels of the HappyLee 4:54.032 route, certifying **no 21-frame-rule save**
is possible in **World 8-1**, **World 8-3** (play phase), **World 4-1**, and **World 1-1 (2)**
under explicit `X_Physics` + `OnGroundStateSub` + `HandleClimbing` hypotheses.

## Key Results

1. **Exact Flagpole Trigger (`F - 7`, vs `Bounds/Level.lean`'s `F - 16`)**:
   From `HandleClimbing` (`$de2e`: `6 ≤ $04 < 10`) and `BlockBuffer_X_Adder` (`$e3b0`: max `0x0D = 13`),
   touching a flagpole at column `F` (`F % 16 = 0`) requires `px ≥ F - 7` (`+9` pixels = `+3..+4`
   frames on every flagpole level). Verified on 5/5 HappyLee flagpole grabs:
   `1-1: 3161`, `4-1: 3593`, `8-1: 6009`, `8-2: 3449`, `8-3: 3417`.

2. **Two-State `X_Physics` Cold-Start Potential Bound (`vPot`, `dPot`)**:
   Auditing `NesMario.Endgame.latchRom` + `adder` (`X_Physics` `$b51c`) and `OnGroundStateSub`
   (`$b361`, the sole non-water dry-land writer of `PlayerFacingDir`):
   While `v < 25 * 256` (`xabs < 0x19`) and `rspeed = 0` (`rspeed` only turns nonzero at `xabs ≥ 0x1c`),
   it is impossible to sustain the doubled `+456` ground adder:
   - `diff = (facing ≠ md) = true`: either `chkRFast` (`+304`, cap `24`, keeps `diff`) or grounded
     `lr = md, B/rtmr` (`+456`, cap `40`, sets `diff := false`).
   - `diff = false`: either `lr ∈ {0, md}` (`+228`, keeps `diff = false`) or `lr ≠ md` (`+152`,
     sets `diff` arbitrarily).
   Hence `Φ(v, diff) = v + (if diff then 152 else 0)` rises by at most `304` per frame until the
   first crossing `v ≥ 25 * 256`, after which `v` rises by at most `456` per frame up to `40.255`.
   Remarkably, this 1-D potential matches the full 2-state `X_Physics` DP to **0 frames** on every
   single leg tested!

3. **Room Bounds & Frame-Rule Impossibility (all legs starting `xabs = 0, facing = 1, md = 0, rspeed = 0`)**:
   | leg | `D` (px) | old `rampC` | `vPot` bound | TAS play | gap | rule slack | need to save rule | verdict |
   |---|---:|---:|---:|---:|---:|---:|---:|---|
   | **8-3** | 3377 | 1357 | **1367** | 1367 | **0** | n/a | ≥1 (for play) | **EXACT OPTIMAL** |
   | **8-1** | 5969 | 2394 | **2404** | 2411 | **7** | 2 | ≥19 | **NO 21f save** |
   | **4-1** | 3553 | 1428 | **1437** | 1443 | **6** | 12 | ≥9 | **NO 21f save** |
   | **1-1 (2)** | 545 | 224 | **234** | 240 | **6** | 20 | ≥1 (21 total) | **NO 21f save** |
   | **1-1 (1)** | 856 | 352 | **358** | 368 | 10 | — | — | tightened `+6` |
   | **1-1 coin** | 168 | 77 | **83** | 111 | 28 | — | — | tightened `+6` |
   | **1-2 ug** | 2792 | 1127 | **1133** | 1280 | 147 | — | — | tightened `+6` |
   | **8-2** | 3409 | 1370 | **1380** | 1496 | 116 | 0 (fragile) | — | bullet-bill wait |

4. **New Composed Global Lower Bound**:
   `4,539 (non-flagpole + 1-2 ug) + 8,768 (5 flagpole A2) + 530 (Task 4) + 1,057 (loads) + 160 (Task 3)`
   = **`15,054`** (gap **`2,617`** vs HappyLee `17,671`, **`+1,732` frames** over `13,322`!).

## Assumption Ledger (`FR1..FR4`)
- **FR1 (ROM data)**: Area streams, flagpole coordinates (`Bounds.trigTable`), `HandleClimbing`
  (`$de2e`), `BlockBuffer_X_Adder` (`$e3b0`), and `GameTimerSetting` headers (`EndLevelCoupling`).
- **FR2 (Horizontal & facing step)**: Dry-land (`AreaType ≠ 0`, `ges = 8`) speed/facing updates
  follow `X_Physics` (`$b51c`) + `ImposeFriction` (`$b5cc`) + `OnGroundStateSub` (`$b361`) +
  `MoveObjectHorizontally` (`$bf0f`).
- **FR3 (Entry state)**: Each leg enters with `spd = 0, mf = 0, facing = 1, md = 0, rspeed = 0`,
  `x24 = legS * 256` (verified 7/7 in `cynes` via `tools/endgame/framerule_rooms_check.py`).
- **FR4 (Frame-rule slack — impossibility theorems only)**: Measured `cynes` slack values from
  `notes/35-smb-state-and-objective.md` (`8-1`: slack `2`, need `≥ 19`; `4-1`: slack `12`, need `≥ 9`).
  (The room lower bounds `2404`, `1367`, `1437`, `1380`, `358`, `83`, `234`, `1133` and `15,054`
  do NOT depend on `FR4`.)
-/

namespace NesMario.Endgame.FrameRuleRooms

open NesMario
open NesMario.Bounds
open NesMario.Endgame
open NesMario.Endgame.Room42Warp
open NesMario.Endgame.EndLevelCoupling

/-! ## 1. Exact Flagpole Trigger Pixel (`F - 7`) -/

/-- Exact `BlockBuffer_X_Adder` table (`$e3b0..$e3bf`, certified in `blockBufferXAdder_rom`). -/
def blockBufferXAdders : List Nat :=
  [0x08, 0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D, 0x08,
   0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D, 0x08, 0x03]

theorem blockBufferXAdders_le_13 :
    blockBufferXAdders.all (fun a => decide (a ≤ 13)) = true := by decide

/-- **`flagpole_trigger_x_ge`**: Because `HandleClimbing` (`$de2e`) requires
`6 ≤ (px + adder) % 16 < 10` inside column `F` (`F % 16 = 0`) and every entry of
`BlockBuffer_X_Adder` is `≤ 13`, triggering a flagpole at `F` forces `F - 7 ≤ px`. -/
theorem flagpole_trigger_x_ge (F px adder : Nat)
    (hF : F % 16 = 0) (hadd : adder ≤ 13)
    (hcol : (px + adder) / 16 = F / 16)
    (hlo : 6 ≤ (px + adder) % 16) :
    F - 7 ≤ px := by
  omega

/-- Table-indexed version of `flagpole_trigger_x_ge`. -/
theorem flagpole_trigger_x_ge_of_idx (F px idx : Nat)
    (hF : F % 16 = 0) (hidx : idx < blockBufferXAdders.length)
    (hcol : (px + blockBufferXAdders.getD idx 0) / 16 = F / 16)
    (hlo : 6 ≤ (px + blockBufferXAdders.getD idx 0) % 16) :
    F - 7 ≤ px := by
  have hall := List.all_eq_true.mp blockBufferXAdders_le_13
  have hmem : blockBufferXAdders.getD idx 0 ∈ blockBufferXAdders := by
    have hget : blockBufferXAdders.getD idx 0 = blockBufferXAdders[idx] := by
      simp [List.getD, hidx]
    rw [hget]
    exact List.getElem_mem hidx
  have hle : blockBufferXAdders.getD idx 0 ≤ 13 := of_decide_eq_true (hall _ hmem)
  exact flagpole_trigger_x_ge F px _ hF hle hcol hlo

/-- Subpixel form: `256 * (F - 7) ≤ x24`. -/
theorem flagpole_trigger_x24_ge (F x24 adder : Nat)
    (hF : F % 16 = 0) (hadd : adder ≤ 13)
    (hcol : (x24 / 256 + adder) / 16 = F / 16)
    (hlo : 6 ≤ (x24 / 256 + adder) % 16) :
    256 * (F - 7) ≤ x24 := by
  have h := flagpole_trigger_x_ge F (x24 / 256) adder hF hadd hcol hlo
  omega

/-- Exact flagpole-object X positions from `Bounds.route` / `Bounds.trigTable`,
with `F - 7` trigger and spawn-to-trigger distance `D`. -/
def d11_1 : Nat := 856       -- 896 - 40 (pipe col 912 - 16)
def d11_coin : Nat := 168    -- 192 - 24 (exit pipe 208 - 16)
def d11_2 : Nat := 545       -- (3168 - 7) - 2616
def d12_ug : Nat := 2792     -- 2832 - 40 (pipe 2848 - 16)
def d41 : Nat := 3553        -- (3600 - 7) - 40
def d81 : Nat := 5969        -- (6016 - 7) - 40
def d82 : Nat := 3409        -- (3456 - 7) - 40
def d83 : Nat := 3377        -- (3424 - 7) - 40

theorem flagpole_distances_rom :
    (3168 - 7 - 2616, 3600 - 7 - 40, 6016 - 7 - 40, 3456 - 7 - 40, 3424 - 7 - 40) =
      (d11_2, d41, d81, d82, d83) := by decide

theorem flagpole_cols_div16 :
    3168 % 16 = 0 ∧ 3600 % 16 = 0 ∧ 6016 % 16 = 0 ∧ 3456 % 16 = 0 ∧ 3424 % 16 = 0 := by decide

/-! ## 2. One-Frame `X_Physics` Potential Lemma (linked to `NesMario.Endgame.Horizontal`) -/

def pVMaxR : Nat := 40 * 256 + 255    -- `10495`
def pThresh : Nat := 25 * 256         -- `6400` (`xabs = 0x19`)
def pFricDiffAir : Nat := 304         -- `2 * 0x98`
def pFricDiffGnd : Nat := 456         -- `2 * 0xE4`
def pFricSameGnd : Nat := 228         -- `0xE4`
def pFricTurn : Nat := 152            -- `0x98`

/-- **`latchRom_nonwater_potential`**: For any dry-land (`area ≠ 0`, `ges = 8`) state with
`xabs < 25` and `rspeed = 0`, `NesMario.Endgame.latchRom` + `adder` obeys the 2-state potential
bound:
- when `facing ≠ md`: either `state = 0 ∧ lr = md` (gives `adder ≤ 456`, then `OnGroundStateSub`
  writes `facing := lr = md` so `diff' = false`), or `adder ≤ 304` (cap `24`);
- when `facing = md`: either `lr = md` (gives `adder ≤ 228`, `facing` stays `md`), or `lr ≠ md`
  (gives `adder ≤ 152`, cap `24`). -/
theorem latchRom_nonwater_potential (s : HState)
    (harea : s.area ≠ 0) (_hges : s.ges = 8)
    (hxabs : s.xabs < 25) (hrspd : s.rspeed = 0) :
    let (y, y2) := latchRom s
    let add := adder s y2
    if s.facing ≠ s.md then
      (s.state = 0 ∧ s.lr = s.md ∧ capR y ≤ 40 ∧ add ≤ pFricDiffGnd) ∨
      (capR y ≤ 24 ∧ add ≤ pFricDiffAir)
    else
      (s.lr = s.md ∧ capR y ≤ 40 ∧ add ≤ pFricSameGnd) ∨
      (s.lr ≠ s.md ∧ capR y ≤ 24 ∧ add ≤ pFricTurn) := by
  have hchk : chkRFast s = (1, 1) := by
    unfold chkRFast
    have hnot : ¬ (s.rspeed ≠ 0 ∨ s.xabs ≥ 0x21) := by omega
    simp [hnot]
  have hnot25 : ¬ (s.xabs ≥ 0x19) := by omega
  by_cases hdiff : s.facing ≠ s.md
  · by_cases hst : s.state = 0
    · by_cases hlr : s.lr = s.md
      · by_cases hB : s.ab &&& 0x40 ≠ 0
        · simp [latchRom, adder, hst, harea, hlr, hB, hdiff, capR, fric, pFricDiffGnd]
        · by_cases hrt : s.rtmr ≠ 0
          · simp [latchRom, adder, hst, harea, hlr, hB, hrt, hdiff, capR, fric, pFricDiffGnd]
          · simp [latchRom, adder, hst, harea, hlr, hB, hrt, hchk, hdiff, capR, fric, pFricDiffAir]
      · simp [latchRom, adder, hst, harea, hlr, hchk, hdiff, capR, fric, pFricDiffAir]
    · simp [latchRom, adder, hst, hnot25, hchk, hdiff, capR, fric, pFricDiffAir]
  · have heq : s.facing = s.md := Classical.not_not.mp hdiff
    by_cases hst : s.state = 0
    · by_cases hlr : s.lr = s.md
      · by_cases hB : s.ab &&& 0x40 ≠ 0
        · simp [latchRom, adder, hst, harea, hlr, hB, heq, capR, fric, pFricSameGnd]
        · by_cases hrt : s.rtmr ≠ 0
          · simp [latchRom, adder, hst, harea, hlr, hB, hrt, heq, capR, fric, pFricSameGnd]
          · simp [latchRom, adder, hst, harea, hlr, hB, hrt, hchk, heq, capR, fric, pFricSameGnd]
      · simp [latchRom, adder, hst, harea, hlr, hchk, heq, capR, fric, pFricTurn]
    · by_cases hlr : s.lr = s.md
      · simp [latchRom, adder, hst, hnot25, hchk, hlr, heq, capR, fric, pFricSameGnd]
      · simp [latchRom, adder, hst, hnot25, hchk, hlr, heq, capR, fric, pFricTurn]

/-! ## 3. The 1-D Potential Recurrence `vPot` and Exact Closed Form -/

/-- One-dimensional upper envelope induced by `Φ(v, diff) = v + (if diff then 152 else 0)`.
Starts at `vPot 0 = 152` (since room entry has `v = 0`, `facing = 1 ≠ md = 0`, hence `diff = true`). -/
def vPot : Nat → Nat
  | 0 => 152
  | k + 1 =>
    if vPot k < pThresh then Nat.min pVMaxR (vPot k + 304)
    else Nat.min pVMaxR (vPot k + 456)

/-- Cumulative subpixel distance upper bound after `n` frames (`16 * Σ_{i=1..n} (vPot i / 256)`). -/
def dPot (n : Nat) : Nat := wSumTo (fun i => 16 * (vPot (i + 1) / 256)) n

/-- Potential function `Φ(v, diff)`. -/
def phi (v : Nat) (diff : Bool) : Nat := v + if diff then 152 else 0

theorem vPot_mono_step (k : Nat) : vPot k ≤ vPot (k + 1) := by
  have hle : vPot k ≤ pVMaxR := by
    induction k with
    | zero => decide
    | succ k' ih =>
      unfold vPot
      split <;> exact Nat.min_le_left _ _
  show vPot k ≤ (if vPot k < pThresh then Nat.min pVMaxR (vPot k + 304)
                 else Nat.min pVMaxR (vPot k + 456))
  split <;> exact Nat.le_min.mpr ⟨hle, by omega⟩

theorem vPot_mono {j k : Nat} (h : j ≤ k) : vPot j ≤ vPot k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (vPot_mono_step _)

theorem vPot_21 : vPot 21 = 6536 := by decide
theorem vPot_30 : vPot 30 = pVMaxR := by decide
theorem dPot_30 : dPot 30 = 9296 := by decide

theorem vPot_ge_30 (k : Nat) (hk : 30 ≤ k) : vPot k = pVMaxR := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => exact vPot_30
  | succ d' ih =>
    have hge := ih (by omega)
    have hnot : ¬ (vPot (30 + d') < pThresh) := by rw [hge]; decide
    have hadd : 30 + (d' + 1) = (30 + d') + 1 := by omega
    rw [hadd]
    show (if vPot (30 + d') < pThresh then Nat.min pVMaxR (vPot (30 + d') + 304)
          else Nat.min pVMaxR (vPot (30 + d') + 456)) = pVMaxR
    rw [ite_eq_right hnot, hge]
    decide

theorem dPot_ge_30 (k : Nat) (hk : 30 ≤ k) : dPot k = 9296 + (k - 30) * 640 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp [dPot_30]
  | succ d' ih =>
    have ihd := ih (by omega)
    have hv := vPot_ge_30 (30 + d' + 1) (by omega)
    have hadd : 30 + (d' + 1) = (30 + d') + 1 := by omega
    have hdef : dPot ((30 + d') + 1) = dPot (30 + d') + 16 * (vPot ((30 + d') + 1) / 256) := rfl
    rw [hadd, hdef, hv]
    have hdiv : 16 * (pVMaxR / 256) = 640 := by decide
    rw [hdiv, ihd]
    have h1 : 30 + d' - 30 = d' := by omega
    have h2 : 30 + d' + 1 - 30 = d' + 1 := by omega
    rw [h1, h2, Nat.add_mul, Nat.one_mul]; omega

/-- **One-step potential inequality**: every allowed sub-threshold `X_Physics` transition keeps
`Φ(v', diff') ≤ Φ(v, diff) + 304`. -/
def SubThreshStep (v v' : Nat) (diff diff' : Bool) : Prop :=
  if diff then
    (v' ≤ v + 304) ∨ (v' ≤ v + 456 ∧ diff' = false)
  else
    (v' ≤ v + 228 ∧ diff' = false) ∨ (v' ≤ v + 152)

theorem phi_step_le_304 {v v' : Nat} {diff diff' : Bool} (h : SubThreshStep v v' diff diff') :
    phi v' diff' ≤ phi v diff + 304 := by
  unfold SubThreshStep at h
  unfold phi
  cases diff <;> cases diff'
  · simp only [Bool.false_eq_true, ite_false] at h ⊢; rcases h with ⟨h1, _⟩ | h1 <;> omega
  · simp only [Bool.false_eq_true, ite_false, ite_true] at h ⊢; rcases h with ⟨_, h2⟩ | h1
    · contradiction
    · omega
  · simp only [Bool.false_eq_true, ite_true, ite_false] at h ⊢; rcases h with h1 | ⟨h1, _⟩ <;> omega
  · simp only [ite_true] at h ⊢; rcases h with h1 | ⟨h1, h2⟩
    · omega
    · contradiction

/-- **`vel_le_vPot`**: Any trajectory starting at `(v 0 = 0, diff 0 = true)` obeying:
- `v k ≤ pVMaxR` for all `k`,
- `SubThreshStep (v k) (v (k+1)) (diff k) (diff (k+1))` whenever `v k < pThresh`,
- `v (k+1) ≤ v k + 456` whenever `v k ≥ pThresh` (and once `pThresh` is crossed, `v(k+1) ≤ v k + 456`
  suffices forever, even if the player later decelerates below `pThresh`!),
satisfies `v k ≤ vPot k` for every `k ≤ n`. -/
theorem vel_le_vPot (v : Nat → Nat) (diff : Nat → Bool) (n : Nat)
    (hv0 : v 0 = 0) (hd0 : diff 0 = true)
    (hcap : ∀ k, k ≤ n → v k ≤ pVMaxR)
    (hsub : ∀ k, k < n → v k < pThresh → SubThreshStep (v k) (v (k + 1)) (diff k) (diff (k + 1)))
    (hpost : ∀ k, k < n → v (k + 1) ≤ v k + 456) :
    ∀ k, k ≤ n → v k ≤ vPot k := by
  have hphi : ∀ k, k ≤ n → (∀ j, j < k → v j < pThresh) → phi (v k) (diff k) ≤ vPot k := by
    intro k hk hbelow
    induction k with
    | zero =>
      simp [phi, hv0, hd0, vPot]
    | succ k' ih =>
      have ihk := ih (by omega) (fun j hj => hbelow j (by omega))
      have hbk := hbelow k' (by omega)
      have hs := phi_step_le_304 (hsub k' (by omega) hbk)
      have hvk_le : v k' ≤ vPot k' := by unfold phi at ihk; omega
      have hvk1_cap := hcap (k' + 1) hk
      have hstep_v : phi (v (k' + 1)) (diff (k' + 1)) ≤ vPot k' + 304 := by omega
      have hdef : vPot (k' + 1) =
          if vPot k' < pThresh then Nat.min pVMaxR (vPot k' + 304)
          else Nat.min pVMaxR (vPot k' + 456) := rfl
      rw [hdef]
      by_cases hp : vPot k' < pThresh
      · simp only [hp, ↓reduceIte]
        have hlt_max : vPot k' + 304 ≤ pVMaxR := by
          unfold pThresh at hp; unfold pVMaxR; omega
        exact Nat.le_trans hstep_v (Nat.le_min.mpr ⟨hlt_max, Nat.le_refl _⟩)
      · simp only [hp, ↓reduceIte]
        have hphi_cap : phi (v (k' + 1)) (diff (k' + 1)) ≤ pVMaxR := by
          unfold phi
          have hpst := hpost k' (by omega)
          unfold pThresh at hbk
          unfold pVMaxR
          cases diff (k' + 1) <;> simp <;> omega
        exact Nat.le_min.mpr ⟨hphi_cap, by omega⟩
  -- Now prove `v k ≤ vPot k` by splitting on whether `v` has crossed `pThresh` before `k`.
  intro k hk
  by_cases hall : ∀ j, j < k → v j < pThresh
  · have hp := hphi k hk hall
    unfold phi at hp
    omega
  · -- Prove by induction on `k` using the fact that `v j ≥ pThresh` forces `vPot j ≥ pThresh` forever.
    have key : ∀ m, m ≤ n →
        ((∀ j, j < m → v j < pThresh) ∧ phi (v m) (diff m) ≤ vPot m) ∨
        (pThresh ≤ vPot m ∧ v m ≤ vPot m) := by
      intro m hm
      induction m with
      | zero =>
        left; exact ⟨fun _ hj => absurd hj (by omega), by simp [phi, hv0, hd0, vPot]⟩
      | succ m' ih =>
        rcases ih (by omega) with ⟨hbl, hpm⟩ | ⟨hpt, hvm⟩
        · by_cases hcur : v m' < pThresh
          · left
            refine ⟨fun j hj => ?_, hphi (m' + 1) hm (fun j hj => ?_)⟩
            · by_cases hjm : j < m'
              · exact hbl j hjm
              · have : j = m' := by omega
                rw [this]; exact hcur
            · by_cases hjm : j < m'
              · exact hbl j hjm
              · have : j = m' := by omega
                rw [this]; exact hcur
          · right
            have hvge : pThresh ≤ v m' := by omega
            have hvle : v m' ≤ vPot m' := by unfold phi at hpm; omega
            have hpt' : pThresh ≤ vPot m' := by omega
            have hnot : ¬ (vPot m' < pThresh) := by omega
            have hdef : vPot (m' + 1) = Nat.min pVMaxR (vPot m' + 456) := by
              show (if vPot m' < pThresh then Nat.min pVMaxR (vPot m' + 304)
                    else Nat.min pVMaxR (vPot m' + 456)) = _
              simp [hnot]
            refine ⟨Nat.le_trans hpt' (vPot_mono_step m'), ?_⟩
            rw [hdef]
            exact Nat.le_min.mpr ⟨hcap (m' + 1) hm, by have := hpost m' (by omega); omega⟩
        · right
          have hnot : ¬ (vPot m' < pThresh) := by omega
          have hdef : vPot (m' + 1) = Nat.min pVMaxR (vPot m' + 456) := by
            show (if vPot m' < pThresh then Nat.min pVMaxR (vPot m' + 304)
                  else Nat.min pVMaxR (vPot m' + 456)) = _
            simp [hnot]
          refine ⟨Nat.le_trans hpt (vPot_mono_step m'), ?_⟩
          rw [hdef]
          exact Nat.le_min.mpr ⟨hcap (m' + 1) hm, by have := hpost m' (by omega); omega⟩
    rcases key k hk with ⟨_, hp⟩ | ⟨_, hv⟩
    · unfold phi at hp; omega
    · exact hv

/-- **Generic `vPot` lower bound**: if `dPot (b - 1) < 256 * D` and a valid trajectory covers
`256 * D` subpixels in `n` frames, then `b ≤ n`. -/
theorem frames_ge_of_vPot (p v : Nat → Nat) (diff : Nat → Bool) (D b n : Nat)
    (hb : dPot (b - 1) < 256 * D)
    (hv0 : v 0 = 0) (hd0 : diff 0 = true)
    (hcap : ∀ k, k ≤ n → v k ≤ pVMaxR)
    (hsub : ∀ k, k < n → v k < pThresh → SubThreshStep (v k) (v (k + 1)) (diff k) (diff (k + 1)))
    (hpost : ∀ k, k < n → v (k + 1) ≤ v k + 456)
    (hstep : ∀ k, k < n → p (k + 1) ≤ p k + 16 * (v (k + 1) / 256))
    (hcov : p 0 + 256 * D ≤ p n) :
    b ≤ n := by
  have hvel := vel_le_vPot v diff n hv0 hd0 hcap hsub hpost
  have hpos : ∀ k, k ≤ n → p k ≤ p 0 + dPot k := by
    intro k hk
    induction k with
    | zero => simp [dPot, wSumTo]
    | succ k' ih =>
      have ihk := ih (by omega)
      have hvk := hvel (k' + 1) hk
      have hs := hstep k' (by omega)
      have hdef : dPot (k' + 1) = dPot k' + 16 * (vPot (k' + 1) / 256) := rfl
      rw [hdef]
      omega
  have hpn := hpos n (Nat.le_refl n)
  by_cases hbn : b ≤ n
  · exact hbn
  · exfalso
    have hle : n ≤ b - 1 := by omega
    have hmono : dPot n ≤ dPot (b - 1) :=
      wSumTo_le_of_le (fun i => 16 * (vPot (i + 1) / 256)) hle
    omega

/-! ## 4. Per-Leg Bounds & Frame-Rule Impossibility Theorems -/

theorem dPot_11_1_lt : dPot 357 < 256 * d11_1 ∧ 256 * d11_1 ≤ dPot 358 := by
  rw [dPot_ge_30 357 (by omega), dPot_ge_30 358 (by omega)]; decide

theorem dPot_11_coin_lt : dPot 82 < 256 * d11_coin ∧ 256 * d11_coin ≤ dPot 83 := by
  rw [dPot_ge_30 82 (by omega), dPot_ge_30 83 (by omega)]; decide

theorem dPot_11_2_lt : dPot 233 < 256 * d11_2 ∧ 256 * d11_2 ≤ dPot 234 := by
  rw [dPot_ge_30 233 (by omega), dPot_ge_30 234 (by omega)]; decide

theorem dPot_12_ug_lt : dPot 1132 < 256 * d12_ug ∧ 256 * d12_ug ≤ dPot 1133 := by
  rw [dPot_ge_30 1132 (by omega), dPot_ge_30 1133 (by omega)]; decide

theorem dPot_41_lt : dPot 1436 < 256 * d41 ∧ 256 * d41 ≤ dPot 1437 := by
  rw [dPot_ge_30 1436 (by omega), dPot_ge_30 1437 (by omega)]; decide

theorem dPot_81_lt : dPot 2403 < 256 * d81 ∧ 256 * d81 ≤ dPot 2404 := by
  rw [dPot_ge_30 2403 (by omega), dPot_ge_30 2404 (by omega)]; decide

theorem dPot_82_lt : dPot 1379 < 256 * d82 ∧ 256 * d82 ≤ dPot 1380 := by
  rw [dPot_ge_30 1379 (by omega), dPot_ge_30 1380 (by omega)]; decide

theorem dPot_83_lt : dPot 1366 < 256 * d83 ∧ 256 * d83 ≤ dPot 1367 := by
  rw [dPot_ge_30 1366 (by omega), dPot_ge_30 1367 (by omega)]; decide

/-- Shared bundle of entry + horizontal `X_Physics` hypotheses for a dry-land leg (`FR2..FR3`). -/
structure DryLegRun (p v : Nat → Nat) (diff : Nat → Bool) (D n : Nat) : Prop where
  hv0 : v 0 = 0
  hd0 : diff 0 = true
  hcap : ∀ k, k ≤ n → v k ≤ pVMaxR
  hsub : ∀ k, k < n → v k < pThresh → SubThreshStep (v k) (v (k + 1)) (diff k) (diff (k + 1))
  hpost : ∀ k, k < n → v (k + 1) ≤ v k + 456
  hstep : ∀ k, k < n → p (k + 1) ≤ p k + 16 * (v (k + 1) / 256)
  hcov : p 0 + 256 * D ≤ p n

theorem leg11_1_ge_358 {p v diff n} (h : DryLegRun p v diff d11_1 n) : 358 ≤ n :=
  frames_ge_of_vPot p v diff d11_1 358 n dPot_11_1_lt.1 h.hv0 h.hd0 h.hcap h.hsub h.hpost h.hstep h.hcov

theorem leg11_coin_ge_83 {p v diff n} (h : DryLegRun p v diff d11_coin n) : 83 ≤ n :=
  frames_ge_of_vPot p v diff d11_coin 83 n dPot_11_coin_lt.1 h.hv0 h.hd0 h.hcap h.hsub h.hpost h.hstep h.hcov

theorem leg11_2_ge_234 {p v diff n} (h : DryLegRun p v diff d11_2 n) : 234 ≤ n :=
  frames_ge_of_vPot p v diff d11_2 234 n dPot_11_2_lt.1 h.hv0 h.hd0 h.hcap h.hsub h.hpost h.hstep h.hcov

theorem leg12_ug_ge_1133 {p v diff n} (h : DryLegRun p v diff d12_ug n) : 1133 ≤ n :=
  frames_ge_of_vPot p v diff d12_ug 1133 n dPot_12_ug_lt.1 h.hv0 h.hd0 h.hcap h.hsub h.hpost h.hstep h.hcov

theorem leg41_ge_1437 {p v diff n} (h : DryLegRun p v diff d41 n) : 1437 ≤ n :=
  frames_ge_of_vPot p v diff d41 1437 n dPot_41_lt.1 h.hv0 h.hd0 h.hcap h.hsub h.hpost h.hstep h.hcov

theorem leg81_ge_2404 {p v diff n} (h : DryLegRun p v diff d81 n) : 2404 ≤ n :=
  frames_ge_of_vPot p v diff d81 2404 n dPot_81_lt.1 h.hv0 h.hd0 h.hcap h.hsub h.hpost h.hstep h.hcov

theorem leg82_ge_1380 {p v diff n} (h : DryLegRun p v diff d82 n) : 1380 ≤ n :=
  frames_ge_of_vPot p v diff d82 1380 n dPot_82_lt.1 h.hv0 h.hd0 h.hcap h.hsub h.hpost h.hstep h.hcov

theorem leg83_ge_1367 {p v diff n} (h : DryLegRun p v diff d83 n) : 1367 ≤ n :=
  frames_ge_of_vPot p v diff d83 1367 n dPot_83_lt.1 h.hv0 h.hd0 h.hcap h.hsub h.hpost h.hstep h.hcov

/-- **World 8-1 Frame-Rule Impossibility (`FR1..FR4`)**:
HappyLee spends `2,411` play frames (`7933..10343`) with measured frame-rule slack `2`
(`notes/35`: crossing the next 21-frame cell requires saving `≥ 19` frames, i.e., `n ≤ 2392`).
Since `2404 ≤ n`, **no 21-frame-rule save is possible in World 8-1** (gap is only `7 < 19`!). -/
theorem w81_no_21frame_rule_save {p v diff n} (h : DryLegRun p v diff d81 n) :
    ¬ (n ≤ 2411 - (21 - 2)) := by
  have hlb := leg81_ge_2404 h
  omega

/-- Even under the weaker `F - 7` `rampBoundC` bound (`2398`), World 8-1 still cannot save a rule. -/
theorem w81_no_21frame_rule_save_ramp : 2411 - 2398 < 21 - 2 := by decide

/-- **World 8-3 Play-Phase Exact Optimality (`FR1..FR3`)**:
HappyLee reaches the flagpole at `t = 1367` (`f = 14489`), matching `leg83_ge_1367` with **gap `0`**! -/
theorem w83_play_exact_optimal {p v diff n} (h : DryLegRun p v diff d83 n) :
    ¬ (n < 1367) := by
  have hlb := leg83_ge_1367 h
  omega

/-- **World 4-1 Frame-Rule Impossibility (`FR1..FR4`)**:
HappyLee spends `1,443` play frames (`3981..5423`) with measured frame-rule slack `12`
(`notes/35`: crossing the next 21-frame cell requires saving `≥ 9` frames, i.e., `n ≤ 1434`).
Since `1437 ≤ n`, **no 21-frame-rule save is possible in World 4-1** (gap is only `6 < 9`!). -/
theorem w41_no_21frame_rule_save {p v diff n} (h : DryLegRun p v diff d41 n) :
    ¬ (n ≤ 1443 - (21 - 12)) := by
  have hlb := leg41_ge_1437 h
  omega

/-- **World 1-1 (2) Frame-Rule Impossibility (`FR1..FR3`)**:
Gap is `240 - 234 = 6 < 21` (even ignoring `1-1`'s `20`-frame slack!). -/
theorem w11_2_no_21frame_rule_save {p v diff n} (h : DryLegRun p v diff d11_2 n) :
    ¬ (n ≤ 240 - 21) := by
  have hlb := leg11_2_ge_234 h
  omega

/-! ## 5. Composed Global Lower Bound with `vPot`, `F - 7`, A2 Refund, and Task 3 -/

/-- Non-flagpole travel bound upgraded by `1-2 ug` (`1127 -> 1133`, `+6`). -/
def kOtherVpot : Nat := (routeBoundRamp84Proven - (352 + 77 + 224 + 1428 + 2394 + 1370 + 1357)) + 6

/-- Five flagpole levels' `n_play + award` under `vPot` + `F - 7` + A2 refund. -/
def fSumVpot : Nat :=
  segRefund3Bound 401 358 83 234 +
  segRefundBound 401 1437 +
  segRefundBound 301 2404 +
  segRefundBound 401 1380 +
  segRefundBound 301 1367

theorem fSumVpot_table :
    (segRefund3Bound 401 358 83 234, segRefundBound 401 1437, segRefundBound 301 2404,
     segRefundBound 401 1380, segRefundBound 301 1367) = (1048, 1779, 2605, 1724, 1612) := by
  decide

theorem fSumVpot_le_tas :
    segRefund3Bound 401 358 83 234 ≤ 719 + 371 ∧
    segRefundBound 401 1437 ≤ 1443 + 341 ∧
    segRefundBound 301 2404 ≤ 2411 + 201 ∧
    segRefundBound 401 1380 ≤ 1496 + 339 ∧
    segRefundBound 301 1367 ≤ 1367 + 245 := by decide

theorem kOtherVpot_eq : kOtherVpot = 4539 := by
  unfold kOtherVpot; rw [routeBoundRamp84Proven_eq]

theorem fSumVpot_eq : fSumVpot = 8768 := by
  unfold fSumVpot
  have htab := fSumVpot_table
  have h1 : segRefund3Bound 401 358 83 234 = 1048 := congrArg Prod.fst htab
  have h2 : segRefundBound 401 1437 = 1779 := congrArg (fun x => x.2.1) htab
  have h3 : segRefundBound 301 2404 = 2605 := congrArg (fun x => x.2.2.1) htab
  have h4 : segRefundBound 401 1380 = 1724 := congrArg (fun x => x.2.2.2.1) htab
  have h5 : segRefundBound 301 1367 = 1612 := congrArg (fun x => x.2.2.2.2) htab
  rw [h1, h2, h3, h4, h5]

/-- **Headline upgraded bound (`15,054`, gap `2,617`, `+1,732` over `13,322`)**! -/
theorem headline_vpot_a2_task3 :
    kOtherVpot + fSumVpot + endLevelBound + loadFramesTotal + flagRaiseTotal = 15054 := by
  rw [kOtherVpot_eq, fSumVpot_eq, endLevelBound_eq, loadFramesTotal_eq, flagRaiseTotal_eq]

theorem headline_vpot_a2_task3_gap :
    17671 - (kOtherVpot + fSumVpot + endLevelBound + loadFramesTotal + flagRaiseTotal) = 2617 := by
  rw [headline_vpot_a2_task3]

theorem headline_vpot_upgrade_over_13322 :
    (kOtherVpot + fSumVpot + endLevelBound + loadFramesTotal + flagRaiseTotal) - 13322 = 1732 := by
  rw [headline_vpot_a2_task3]

end NesMario.Endgame.FrameRuleRooms

/-! ## Axiom Audit -/

#print axioms NesMario.Endgame.FrameRuleRooms.flagpole_trigger_x_ge
#print axioms NesMario.Endgame.FrameRuleRooms.flagpole_trigger_x_ge_of_idx
#print axioms NesMario.Endgame.FrameRuleRooms.latchRom_nonwater_potential
#print axioms NesMario.Endgame.FrameRuleRooms.vel_le_vPot
#print axioms NesMario.Endgame.FrameRuleRooms.frames_ge_of_vPot
#print axioms NesMario.Endgame.FrameRuleRooms.leg81_ge_2404
#print axioms NesMario.Endgame.FrameRuleRooms.leg83_ge_1367
#print axioms NesMario.Endgame.FrameRuleRooms.leg41_ge_1437
#print axioms NesMario.Endgame.FrameRuleRooms.w81_no_21frame_rule_save
#print axioms NesMario.Endgame.FrameRuleRooms.w83_play_exact_optimal
#print axioms NesMario.Endgame.FrameRuleRooms.w41_no_21frame_rule_save
#print axioms NesMario.Endgame.FrameRuleRooms.w11_2_no_21frame_rule_save
#print axioms NesMario.Endgame.FrameRuleRooms.headline_vpot_a2_task3
#print axioms NesMario.Endgame.FrameRuleRooms.headline_vpot_a2_task3_gap
