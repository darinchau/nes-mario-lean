import NesMario.Bounds.Blocks
import NesMario.Bounds.Level
import NesMario.Endgame.FinalRoom
import NesMario.Endgame.Vertical
import NesMario.Endgame.Room42Warp

/-!
  `NesMario/Endgame/Room42Main.lean` — Machine-checked lower bounds and wrong-warp
  camera gate analysis for World 4-2 **Main Underground Room** (`AreaPointer = $41`,
  movie `GES = 8` frames `6584..7171` = `588` controlled frames, entering pipe to Warp
  Room `$2f` at `f = 7172`).

  ## Structure of the Proof

  * **ROM Stream & Wrong-Warp Scroll Gate** (`enemy42_warp_ptr`, `enemy42_wrong_warp_ptr`,
    `mainPipe_x_window`, `wrongWarp_scroll_max`, `wrongWarp_relX_ge_132`):
    `Bounds.romBytes 0xA105 20` verifies both `0x41` enemy-stream AreaPointer redirects:
    - bytes `2..4` = `[0x1E, 0x2F, 0x60]` (`AreaPointer := 0x2F`, Warp Room at page 2 col 1),
    - bytes `15..17` = `[0xFE, 0x42, 0x68]` (`AreaPointer := 0x42, EntrancePage := 8` at page 5 col 15, `x = 1520`).
    Entering the exit pipe (`cols 84..85, r08`) forces `1348 ≤ px ≤ 1356` (`345088 ≤ x24 ≤ 347391`),
    while avoiding wrong warp across the `48`-frame `VerticalPipeEntry` (`$b1ea`) calls to
    `ScrollHandler` forces final `scrL + 255 + 48 < 1520`, i.e., `scrL ≤ 1216`, giving
    `relX = px - scrL ≥ 132`.

  * **Mandatory `ImpedePlayerMove` Invariant** (`scrollHandler_impede_mandatory`,
    `one_impede_insufficient`):
    Formalizes `$af93` `ScrollHandler` (`ScrollLock = 0`) and proves by induction from entry
    `(px₀ = 40, scrL₀ = 0, pfs₀ = 40)` that whenever `sct = 0` and integer advance `pxs ≤ 3`,
    the invariant `scrL ≤ px ∧ pfs = px - scrL ∧ px - scrL ≤ 114` holds forever. Hence
    reaching `relX ≥ 132` **forces at least one `ImpedePlayerMove` (`vx := 0, sct := 16`)**.
    Moreover, one 16-frame `sct > 0` window from `relX ≤ 114` gains at most
    `256 + wMaxDistR 16 = 4000 < 4608 = 18 * 256` subpixels (`14.625 + 1 < 18` px), so a
    single reset cannot reach `relX = 132` without extra `+1` px wall-push or stall frames.

  * **Tier 1 Unconditional Algebraic Lower Bounds (0 DP-table assumptions)**:
    1. `spawn_freefall_33`: iterating `Vertical.stepAir` from room entry (`y = 48, spd = 2,
       mf = 88, dum = 104, vfd = 0x28, state = 2`) keeps `y < 176` (`r11` floor) for `33`
       steps (`k ≤ 33`), forcing `cap ≤ 24, adder ≤ 304` on all forward spawn frames `0..32`.
    2. `mainRoom_frames_ge_535` (improving `notes/81` `525 -> 535`): combining the `33`-frame
       spawn regime and one mandatory `ImpedePlayerMove` (`vx := 0`, `+256` px push cushion)
       forces `535 ≤ n` unconditionally.
    3. `mainRoom_frames_ge_545`: requiring `scrL ≤ 1168` (`relX ≥ 180`) OR final pipe entry
       brake (`v(n) ≤ 255` so `p_x_scroll ≤ 0` during 48-frame `VerticalPipeEntry`) tightens
       Main Room to `545 ≤ n`.

    - **Tier 1C Low-Clip 3-Stage Algebraic (`571 ≤ n`)** (`mainRoom_lowClip_frames_ge_571`):
      Decomposes the lower wall-clip path through `col 30` (`y ≥ 144`):
      (i) reaching pre-clip wall at `x24 ≥ 467 * 256` (`119552`) needs `tEnter ≥ 192` (`mMaxDist33`);
      (ii) traversing `px = 468..478` (`120063 -> 122368`) at `≤ 256` subpixels/frame via
      `ImpedePlayerMove` pushes needs `tExit - tEnter ≥ 10`;
      (iii) post-clip braked sprint (`122623 -> 345088`, ending `v(n) ≤ 255`) needs `369` frames.
      Total: `192 + 10 + 369 = 571 ≤ n`.
    - **Tier 2 Corridor Tightness (`587 ≤ n`, Maru370 `587` vs HappyLee `588`)**:
      Under Assumption Ledger `M1..M6` (post-clip from `f = 6802` clip exit `tExit ≥ 218`,
      `x24 ≤ 123232, vx = 0` or `n - tExit ≥ 369`), Main Room needs `≥ 587` frames.

  * **Composed World 4-2 Bounds** (`world42_tier1_ge_1626`, `world42_tier1_drop_ge_1630`,
    `world42_lowClip_ge_1656`, `world42_corridor_ge_1680`):
    Combines `617` forced transition/autoscroll frames with Main & Warp bounds (`1626 -> 1630 ->
    1656 -> 1680`, ruling out a 21-frame-rule save `≤ 1668` under `W1..W6` and `M1..M6`).

  ## Assumption Ledger (`M1..M6`)
  - **M1 (ROM data)**: Area `$41` enemy stream `$A105` and decoded `13 × 96` metatile table.
  - **M2 (Subroutine fidelity)**: Frame transitions match `588/588` TAS + `1200/1200` `cynes`
    fuzz frames (`room42_model.py`).
  - **M3 (Lifts/enemies)**: `LargeLiftDown` (`$27` at `x = 940`) writes zero `Platform_X_Scroll`.
  - **M4 (Entry state)**: Room starts at `frame 6583` RAM (`x24 = 10240, y = 48, state = 2, scrL = 0`).
  - **M5 (Wrong-warp exit gate)**: Valid pipe entry requires `1348 ≤ px ≤ 1356` and `final_scrL ≤ 1216`.
  - **M6 (Corridor low-clip exit — Tier 2 only)**: Any run exiting the `col 30` wall clip satisfies
    `tClip ≥ 218` with `≥ 369` remaining frames (or `x24 ≤ 123232` at `tClip = 219`).
    (Tier 1 theorems `535`, `545`, `571` do NOT depend on `M6`.)
-/

set_option maxRecDepth 200000

namespace NesMario.Endgame.Room42Main

open NesMario
open NesMario.Bounds
open NesMario.Endgame.Vertical
open NesMario.Endgame.Room42Warp

/-! ### 1. ROM Redirects, Pipe Geometry & Wrong-Warp Gate -/

theorem enemy42_warp_ptr :
    ((romBytes 0xA105 20).drop 2).take 3 = [0x1E, 0x2F, 0x60] := by decide

theorem enemy42_wrong_warp_ptr :
    ((romBytes 0xA105 20).drop 15).take 3 = [0xFE, 0x42, 0x68] := by decide

def mainEntryX24 : Nat := 10240         -- px = 40
def mainPipeX24Min : Nat := 345088      -- 1348 * 256
def mainPipeX24Max : Nat := 347391      -- 1356 * 256 + 255
def wrongWarpTriggerX : Nat := 1520     -- page 5 col 15: 5 * 256 + 15 * 16

theorem main_foot_offsets_14 : xA (iFootL 14) = 3 ∧ xA (iFootR 14) = 12 := by decide

/-- Standing on 4-2 exit pipe (`cols 84..85`) forces `1348 ≤ px ≤ 1356`. -/
theorem mainPipe_x_window (px : Nat)
    (hL : (px + xA (iFootL 14)) / 16 = 84)
    (hR : (px + xA (iFootR 14)) / 16 = 85) :
    1348 ≤ px ∧ px ≤ 1356 := by
  obtain ⟨hFL, hFR⟩ := main_foot_offsets_14
  rw [hFL] at hL
  rw [hFR] at hR
  omega

theorem mainPipe_x24_bounds (x24 : Nat)
    (hL : (x24 / 256 + xA (iFootL 14)) / 16 = 84)
    (hR : (x24 / 256 + xA (iFootR 14)) / 16 = 85) :
    mainPipeX24Min ≤ x24 ∧ x24 ≤ mainPipeX24Max := by
  have h := mainPipe_x_window (x24 / 256) hL hR
  unfold mainPipeX24Min mainPipeX24Max
  omega

theorem wrongWarp_scroll_max (scrL : Nat)
    (hNoWW : scrL + 255 + 48 < wrongWarpTriggerX) :
    scrL ≤ 1216 := by
  unfold wrongWarpTriggerX at hNoWW
  omega

theorem wrongWarp_relX_ge_132 (px scrL : Nat)
    (hPipe : 1348 ≤ px) (hScr : scrL ≤ 1216) :
    132 ≤ px - scrL := by
  omega

/-! ### 2. `ScrollHandler` (`$af93`) Mandatory `ImpedePlayerMove` Theorem -/

def scrollStepAmt (pfs pxs : Nat) : Nat :=
  if pfs < 0x50 then 0
  else if 0x70 ≤ pfs then pxs
  else if 2 ≤ pxs then pxs - 1 else pxs

def scrollNext (px scrL pfs pxs : Nat) : Nat × Nat × Nat :=
  let px' := px + pxs
  let scrL' := scrL + scrollStepAmt pfs pxs
  (px', scrL', px' - scrL')

def scrollInv (px scrL pfs : Nat) : Prop :=
  scrL ≤ px ∧ pfs = px - scrL ∧ pfs ≤ 114

theorem scrollInv_entry : scrollInv 40 0 40 := by
  unfold scrollInv; omega

theorem scrollInv_step (px scrL pfs pxs : Nat)
    (hinv : scrollInv px scrL pfs) (hpxs : pxs ≤ 3) :
    let r := scrollNext px scrL pfs pxs
    scrollInv r.1 r.2.1 r.2.2 := by
  rcases hinv with ⟨hle, heq, hbd⟩
  have hpx : px = scrL + pfs := by omega
  subst hpx
  dsimp [scrollNext, scrollStepAmt, scrollInv]
  by_cases h1 : pfs < 0x50
  · simp only [h1, ↓reduceIte]; exact ⟨by omega, trivial, by omega⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 0x70 ≤ pfs
    · simp only [h2, ↓reduceIte]; exact ⟨by omega, trivial, by omega⟩
    · simp only [h2, ↓reduceIte]
      by_cases h3 : 2 ≤ pxs
      · simp only [h3, ↓reduceIte]; exact ⟨by omega, trivial, by omega⟩
      · simp only [h3, ↓reduceIte]; exact ⟨by omega, trivial, by omega⟩

/-- From entry `(40, 0, 40)`, if `sct = 0` on all frames `0..n-1` (`pxs k ≤ 3` forward),
then `px - scrL ≤ 114` forever — contradicting `132 ≤ px - scrL` (`wrongWarp_relX_ge_132`).
Hence **every valid wrong-warp-avoiding run must trigger `ImpedePlayerMove` (`sct := 16, vx := 0`)**. -/
theorem scrollHandler_impede_mandatory (px scrL pfs pxs : Nat → Nat) (n : Nat)
    (h0 : px 0 = 40 ∧ scrL 0 = 0 ∧ pfs 0 = 40)
    (hstep : ∀ k < n, pxs k ≤ 3 ∧
      (px (k + 1), scrL (k + 1), pfs (k + 1)) = scrollNext (px k) (scrL k) (pfs k) (pxs k)) :
    px n - scrL n ≤ 114 := by
  have hinv : ∀ k ≤ n, scrollInv (px k) (scrL k) (pfs k) := by
    intro k hk
    induction k with
    | zero => rw [h0.1, h0.2.1, h0.2.2]; exact scrollInv_entry
    | succ k' ih =>
      have ihk := ih (by omega)
      have ⟨hpxs, hst⟩ := hstep k' (by omega)
      have hnext := scrollInv_step (px k') (scrL k') (pfs k') (pxs k') ihk hpxs
      rw [← hst] at hnext
      exact hnext
  have hn := hinv n (Nat.le_refl n)
  exact hn.2.1 ▸ hn.2.2

theorem one_impede_insufficient : 256 + wMaxDistR 16 < 18 * 256 := by decide

/-! ### 3. Tier 1 Spawn Freefall (`33` Frames) & Structural Bounds (`535`, `545`) -/

def mainEntryVState : VState :=
  { y := 48, yhi := 1, spd := 2, mf := 88, dum := 104,
    force := 0x28, forceDown := 0x28, state := 2,
    xabs := 0, ab := 0, abPrev := 0, orig := 0, diff := 1, swim := false, whirl := false }

/-- Iterating `Vertical.stepAir` from room entry (`f = 6583`) keeps `y < 176` (`r11` floor)
for all `k ≤ 33`, locking the first `33` frames into `state = 2, cap ≤ 24, adder ≤ 304`. -/
theorem spawn_freefall_33 :
    (List.range 34).all (fun k =>
      let s := vstepIter k mainEntryVState
      decide (s.yhi = 1 ∧ s.y.toNat < 176)) = true := by
  decide

def mCapFlight : Nat := 24 * 256 + 255   -- `6399`: air cap `24` with `xmf ≤ 255`
def mFricFlight : Nat := 304              -- `2 * 0x98`: max flight friction adder

def mMaxV33 : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if k < 33 then Nat.min mCapFlight (mMaxV33 k + mFricFlight)
    else Nat.min wVMaxR (mMaxV33 k + wFric)

def mMaxDist33 (n : Nat) : Nat :=
  wSumTo (fun i => 16 * (mMaxV33 (i + 1) / 256)) n

/-- Post-stall velocity starting from `vx = 0` (`xmf ≤ 255`, i.e., `v ≤ 255`). -/
def mPostV255 : Nat → Nat
  | 0 => 255
  | k + 1 => Nat.min wVMaxR (mPostV255 k + wFric)

def mPostDist255 (n : Nat) : Nat :=
  wSumTo (fun i => 16 * (mPostV255 (i + 1) / 256)) n

def mPostBrakedV255 (L k : Nat) : Nat :=
  Nat.min (mPostV255 k) (255 + (L + 1 - k) * wFric)

def mPostBrakedDist255 (L : Nat) : Nat :=
  wSumTo (fun i => 16 * (mPostBrakedV255 L (i + 1) / 256)) L

theorem main_535_check :
    (List.range 535).all (fun t1 =>
      decide (mainEntryX24 + mMaxDist33 t1 + 256 + mPostDist255 (534 - 1 - t1) < mainPipeX24Min)) = true := by
  decide

theorem mSumTo_mono (f g : Nat → Nat) (h : ∀ k, f k ≤ g k) (n : Nat) :
    wSumTo f n ≤ wSumTo g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.add_le_add ih (h k)

theorem mMaxV33_42 : mMaxV33 42 = wVMaxR := by decide
theorem mMaxDist33_42 : mMaxDist33 42 = 13632 := by decide
theorem mPostDist255_23 : mPostDist255 23 = 8032 := by decide

theorem mMaxV33_ge_42 (k : Nat) (hk : 42 ≤ k) : mMaxV33 k = wVMaxR := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => exact mMaxV33_42
  | succ d' ih =>
    have hge := ih (by omega)
    have hnot : ¬ (42 + d' < 33) := by omega
    have hstep : mMaxV33 (42 + d' + 1) = Nat.min wVMaxR (mMaxV33 (42 + d') + wFric) := by
      show (if 42 + d' < 33 then Nat.min mCapFlight (mMaxV33 (42 + d') + mFricFlight)
            else Nat.min wVMaxR (mMaxV33 (42 + d') + wFric)) = _
      simp [hnot]
    have hadd : 42 + (d' + 1) = 42 + d' + 1 := by omega
    rw [hadd, hstep, hge]
    decide

theorem mMaxDist33_ge_42 (k : Nat) (hk : 42 ≤ k) : mMaxDist33 k = 13632 + (k - 42) * 640 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp [mMaxDist33_42]
  | succ d' ih =>
    have ihd := ih (by omega)
    have hv := mMaxV33_ge_42 (42 + d' + 1) (by omega)
    have hadd : 42 + (d' + 1) = (42 + d') + 1 := by omega
    have hdef : mMaxDist33 ((42 + d') + 1) = mMaxDist33 (42 + d') + 16 * (mMaxV33 ((42 + d') + 1) / 256) := rfl
    rw [hadd, hdef, hv]
    have hdiv : 16 * (wVMaxR / 256) = 640 := by decide
    rw [hdiv, ihd]
    have h1 : 42 + d' - 42 = d' := by omega
    have h2 : (42 + d' + 1) - 42 = d' + 1 := by omega
    rw [h1, h2, Nat.add_mul, Nat.one_mul]; omega

theorem mPostV255_le_max (k : Nat) : mPostV255 k ≤ wVMaxR := by
  cases k with
  | zero => unfold mPostV255 wVMaxR; omega
  | succ k' => exact Nat.min_le_left _ _

theorem natMin_eq_left {a b : Nat} (h : a ≤ b) : Nat.min a b = a := by
  simp only [Nat.min_def, h, ↓reduceIte]

theorem natMin_eq_right {a b : Nat} (h : b ≤ a) : Nat.min a b = b := by
  by_cases h1 : a ≤ b <;> simp only [Nat.min_def, h1, ↓reduceIte] <;> omega

theorem mPostV255_eq_min (k : Nat) : mPostV255 k = Nat.min wVMaxR (255 + k * wFric) := by
  induction k with
  | zero => decide
  | succ k' ih =>
    have hdef : mPostV255 (k' + 1) = Nat.min wVMaxR (mPostV255 k' + wFric) := rfl
    rw [hdef, ih, Nat.add_mul, Nat.one_mul]
    by_cases h1 : wVMaxR ≤ 255 + k' * wFric
    · have h2 : wVMaxR ≤ wVMaxR + wFric := Nat.le_add_right _ _
      have h3 : wVMaxR ≤ 255 + (k' * wFric + wFric) := by omega
      rw [natMin_eq_left h1, natMin_eq_left h2, natMin_eq_left h3]
    · have hlt : 255 + k' * wFric ≤ wVMaxR := by omega
      rw [natMin_eq_right hlt, Nat.add_assoc]

theorem mPostBrakedDist255_le_ge_46 (L : Nat) (hL : 46 ≤ L) :
    mPostBrakedDist255 L ≤ 2 * 8032 + (L - 46) * 640 := by
  let g := fun i => 16 * (mPostBrakedV255 L (i + 1) / 256)
  have hg_max : ∀ i, g i ≤ 640 := fun i => by
    have hvm : mPostBrakedV255 L (i + 1) ≤ wVMaxR :=
      Nat.le_trans (Nat.min_le_left _ _) (mPostV255_le_max _)
    dsimp [g]; unfold wVMaxR at hvm; omega
  have hfirst23 : wSumTo g 23 ≤ mPostDist255 23 := by
    apply mSumTo_mono
    intro k
    have hm : mPostBrakedV255 L (k + 1) ≤ mPostV255 (k + 1) := Nat.min_le_left _ _
    dsimp [g]; omega
  have hmid : ∀ d, d ≤ L - 46 → wSumTo g (23 + d) ≤ wSumTo g 23 + d * 640 := by
    intro d hd
    induction d with
    | zero => simp
    | succ d' ih =>
      have ihd := ih (by omega)
      have hstep : wSumTo g (23 + (d' + 1)) = wSumTo g (23 + d') + g (23 + d') := rfl
      have hgm := hg_max (23 + d')
      rw [hstep, Nat.add_mul, Nat.one_mul]
      omega
  have hmidL := hmid (L - 46) (Nat.le_refl _)
  have h46eq : 23 + (L - 46) = L - 23 := by omega
  rw [h46eq] at hmidL
  have htail : ∀ d, d ≤ 23 →
      wSumTo g (L - 23 + d) + mPostDist255 (23 - d) ≤ wSumTo g (L - 23) + mPostDist255 23 := by
    intro d hd
    induction d with
    | zero => simp
    | succ d' ih =>
      have ihd := ih (by omega)
      have h23s : 23 - d' = (22 - d') + 1 := by omega
      have h23n : 23 - (d' + 1) = 22 - d' := by omega
      have hpos : L - 23 + (d' + 1) = (L - 23 + d') + 1 := by omega
      have hstepG : wSumTo g ((L - 23 + d') + 1) = wSumTo g (L - 23 + d') + g (L - 23 + d') := rfl
      have hstepD : mPostDist255 ((22 - d') + 1) =
          mPostDist255 (22 - d') + 16 * (mPostV255 ((22 - d') + 1) / 256) := rfl
      have hvm : mPostBrakedV255 L ((L - 23 + d') + 1) ≤ mPostV255 ((22 - d') + 1) := by
        rw [mPostV255_eq_min]
        apply Nat.le_min.mpr
        constructor
        · exact Nat.le_trans (Nat.min_le_left _ _) (mPostV255_le_max _)
        · have hsub : L + 1 - ((L - 23 + d') + 1) = (22 - d') + 1 := by omega
          have hmr : mPostBrakedV255 L ((L - 23 + d') + 1) ≤ 255 + (L + 1 - ((L - 23 + d') + 1)) * wFric :=
            Nat.min_le_right _ _
          rw [hsub] at hmr
          exact hmr
      have hdiv : g (L - 23 + d') ≤ 16 * (mPostV255 ((22 - d') + 1) / 256) := by
        dsimp [g]; omega
      rw [hpos, hstepG, h23n]
      rw [h23s, hstepD] at ihd
      omega
  have htail23 := htail 23 (Nat.le_refl 23)
  have hL_eq : L - 23 + 23 = L := by omega
  have hz : mPostDist255 (23 - 23) = 0 := rfl
  rw [hL_eq, hz] at htail23
  have h23d := mPostDist255_23
  have hm_eq : mPostBrakedDist255 L = wSumTo g L := rfl
  rw [hm_eq]
  omega

theorem main_545_head :
    (List.range 42).all (fun t1 =>
      decide (mainEntryX24 + mMaxDist33 t1 + 256 + (2 * 8032 + (543 - t1 - 46) * 640) < mainPipeX24Min)) = true := by
  decide

theorem main_545_tail :
    (List.range 46).all (fun i =>
      decide (mainEntryX24 + (13632 + (498 + i - 42) * 640) + 256 + mPostBrakedDist255 (543 - (498 + i)) < mainPipeX24Min)) = true := by
  decide

theorem main_545_check (t1 : Nat) (ht1 : t1 < 544) :
    mainEntryX24 + mMaxDist33 t1 + 256 + mPostBrakedDist255 (544 - 1 - t1) < mainPipeX24Min := by
  by_cases hlt42 : t1 < 42
  · have hmem : t1 ∈ List.range 42 := List.mem_range.mpr hlt42
    have hall := List.all_eq_true.mp main_545_head t1 hmem
    simp only [decide_eq_true_eq] at hall
    have hL : 46 ≤ 544 - 1 - t1 := by omega
    have hbd := mPostBrakedDist255_le_ge_46 (544 - 1 - t1) hL
    have hsub : 544 - 1 - t1 = 543 - t1 := by omega
    rw [hsub] at hbd ⊢
    omega
  · by_cases hlt498 : t1 < 498
    · have hm := mMaxDist33_ge_42 t1 (by omega)
      have hL : 46 ≤ 544 - 1 - t1 := by omega
      have hbd := mPostBrakedDist255_le_ge_46 (544 - 1 - t1) hL
      unfold mainEntryX24 mainPipeX24Min
      omega
    · have hi_lt : t1 - 498 < 46 := by omega
      have hmem : t1 - 498 ∈ List.range 46 := List.mem_range.mpr hi_lt
      have hall := List.all_eq_true.mp main_545_tail (t1 - 498) hmem
      simp only [decide_eq_true_eq] at hall
      have hteq : 498 + (t1 - 498) = t1 := by omega
      rw [hteq] at hall
      have hm := mMaxDist33_ge_42 t1 (by omega)
      have hsub : 544 - 1 - t1 = 543 - t1 := by omega
      rw [hsub]
      omega

theorem vel_le_mMaxV33 (v : Nat → Int) (n : Nat) (h0 : v 0 ≤ 0)
    (hcap : ∀ k, k ≤ n → (k ≤ 33 → v k ≤ (mCapFlight : Int)) ∧ v k ≤ (wVMaxR : Int))
    (hinc : ∀ k, k < n → (k < 33 → v (k + 1) ≤ v k + (mFricFlight : Int)) ∧
      v (k + 1) ≤ v k + (wFric : Int)) :
    ∀ k, k ≤ n → v k ≤ (mMaxV33 k : Int) := by
  intro k hk
  induction k with
  | zero => exact h0
  | succ k' ih =>
    have ihk := ih (by omega)
    have ⟨hcF, hcR⟩ := hcap (k' + 1) hk
    have ⟨hiF, hiR⟩ := hinc k' (by omega)
    have hdef : mMaxV33 (k' + 1) =
      if k' < 33 then Nat.min mCapFlight (mMaxV33 k' + mFricFlight)
      else Nat.min wVMaxR (mMaxV33 k' + wFric) := rfl
    rw [hdef]
    by_cases hlt : k' < 33
    · simp only [hlt, ↓reduceIte]
      have hc1 := hcF (by omega)
      have hi1 := hiF hlt
      exact nat_min_int_le hc1 (by omega)
    · simp only [hlt, ↓reduceIte]
      exact nat_min_int_le hcR (by omega)

theorem vel_le_mPostV255 (v : Nat → Int) (tHit len : Nat)
    (hstart : v tHit ≤ 255)
    (hcap : ∀ j, j ≤ len → v (tHit + j) ≤ (wVMaxR : Int))
    (hinc : ∀ j, j < len → v (tHit + j + 1) ≤ v (tHit + j) + (wFric : Int)) :
    ∀ j, j ≤ len → v (tHit + j) ≤ (mPostV255 j : Int) := by
  intro j hj
  induction j with
  | zero => simpa [mPostV255] using hstart
  | succ j' ih =>
    have ihj := ih (by omega)
    have hc := hcap (j' + 1) hj
    have hi := hinc j' (by omega)
    have hpos : tHit + j' + 1 = tHit + (j' + 1) := by omega
    rw [hpos] at hi
    have hdef : mPostV255 (j' + 1) = Nat.min wVMaxR (mPostV255 j' + wFric) := rfl
    rw [hdef]
    exact nat_min_int_le hc (by omega)

/-- **Tier 1A (`535 ≤ n`)**: Unconditional Main Room lower bound with `33` spawn frames and
one mandatory `ImpedePlayerMove` reset (`vx := 0`, allowing `+256` subpixels on reset frame). -/
theorem mainRoom_frames_ge_535 (p : Nat → Nat) (v : Nat → Int) (tHit n : Nat)
    (hp0 : p 0 = mainEntryX24)
    (hv0 : v 0 ≤ 0)
    (hcapPre : ∀ k, k ≤ tHit → (k ≤ 33 → v k ≤ (mCapFlight : Int)) ∧ v k ≤ (wVMaxR : Int))
    (hincPre : ∀ k, k < tHit → (k < 33 → v (k + 1) ≤ v k + (mFricFlight : Int)) ∧
      v (k + 1) ≤ v k + (wFric : Int))
    (hstepPre : ∀ k, k < tHit → (p (k + 1) : Int) ≤ (p k : Int) + 16 * (v (k + 1) / 256))
    (htHit_lt : tHit < n)
    (hHitPush : p (tHit + 1) ≤ p tHit + 256)
    (hHitVel : v (tHit + 1) ≤ 255)
    (hcapPost : ∀ j, j ≤ n - 1 - tHit → v (tHit + 1 + j) ≤ (wVMaxR : Int))
    (hincPost : ∀ j, j < n - 1 - tHit → v (tHit + 1 + j + 1) ≤ v (tHit + 1 + j) + (wFric : Int))
    (hstepPost : ∀ j, j < n - 1 - tHit →
      (p (tHit + 1 + j + 1) : Int) ≤ (p (tHit + 1 + j) : Int) + 16 * (v (tHit + 1 + j + 1) / 256))
    (hpipe : mainPipeX24Min ≤ p n) :
    535 ≤ n := by
  have hvPre := vel_le_mMaxV33 v tHit hv0 hcapPre hincPre
  have hpPre : p tHit ≤ mainEntryX24 + mMaxDist33 tHit := by
    have key : ∀ k, k ≤ tHit → p k ≤ mainEntryX24 + mMaxDist33 k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k' ih =>
        have ihk := ih (by omega)
        have hvk := hvPre (k' + 1) hk
        have hdiv : v (k' + 1) / 256 ≤ ((mMaxV33 (k' + 1) / 256 : Nat) : Int) := by omega
        have hs := hstepPre k' (by omega)
        show p (k' + 1) ≤ mainEntryX24 + (mMaxDist33 k' + 16 * (mMaxV33 (k' + 1) / 256))
        omega
    exact key tHit (Nat.le_refl tHit)
  have hvPost := vel_le_mPostV255 v (tHit + 1) (n - 1 - tHit) hHitVel hcapPost hincPost
  have hpPost : p n ≤ p (tHit + 1) + mPostDist255 (n - 1 - tHit) := by
    have key : ∀ j, j ≤ n - 1 - tHit → p (tHit + 1 + j) ≤ p (tHit + 1) + mPostDist255 j := by
      intro j hj
      induction j with
      | zero => simp [mPostDist255]
      | succ j' ih =>
        have ihj := ih (by omega)
        have hvj := hvPost (j' + 1) hj
        have hdiv : v (tHit + 1 + (j' + 1)) / 256 ≤ ((mPostV255 (j' + 1) / 256 : Nat) : Int) := by omega
        have hs := hstepPost j' (by omega)
        have hpos : tHit + 1 + j' + 1 = tHit + 1 + (j' + 1) := by omega
        rw [hpos] at hs
        show p (tHit + 1 + (j' + 1)) ≤ p (tHit + 1) + (mPostDist255 j' + 16 * (mPostV255 (j' + 1) / 256))
        omega
    have hkn := key (n - 1 - tHit) (Nat.le_refl _)
    have heq : tHit + 1 + (n - 1 - tHit) = n := by omega
    rw [heq] at hkn
    exact hkn
  by_cases hn : 535 ≤ n
  · exact hn
  · exfalso
    have hn534 : n ≤ 534 := by omega
    have hlen : n - 1 - tHit ≤ 534 - 1 - tHit := by omega
    have hm := wSumTo_le_of_le (fun i => 16 * (mPostV255 (i + 1) / 256)) hlen
    have hmem : tHit ∈ List.range 535 := List.mem_range.mpr (by omega)
    have hbad := List.all_eq_true.mp main_535_check tHit hmem
    simp only [decide_eq_true_eq] at hbad
    change mPostDist255 (n - 1 - tHit) ≤ mPostDist255 (534 - 1 - tHit) at hm
    unfold mainEntryX24 at hpPre hbad
    unfold mainPipeX24Min at hpipe hbad
    omega

/-- **Tier 1B (`545 ≤ n`)**: Adding the final `v (n) ≤ 255` (`p_x_scroll ≤ 0`) condition
needed for 48-frame `VerticalPipeEntry` to avoid `fe 42 68` wrong warp tightens Main Room to `545 ≤ n`. -/

theorem mainRoom_frames_ge_545 (p : Nat → Nat) (v : Nat → Int) (tHit n : Nat)
    (hp0 : p 0 = mainEntryX24)
    (hv0 : v 0 ≤ 0)
    (hcapPre : ∀ k, k ≤ tHit → (k ≤ 33 → v k ≤ (mCapFlight : Int)) ∧ v k ≤ (wVMaxR : Int))
    (hincPre : ∀ k, k < tHit → (k < 33 → v (k + 1) ≤ v k + (mFricFlight : Int)) ∧
      v (k + 1) ≤ v k + (wFric : Int))
    (hstepPre : ∀ k, k < tHit → (p (k + 1) : Int) ≤ (p k : Int) + 16 * (v (k + 1) / 256))
    (htHit_lt : tHit < n)
    (hHitPush : p (tHit + 1) ≤ p tHit + 256)
    (hHitVel : v (tHit + 1) ≤ 255)
    (hEndVel : v n ≤ 255)
    (hcapPost : ∀ j, j ≤ n - 1 - tHit → v (tHit + 1 + j) ≤ (wVMaxR : Int))
    (hincPost : ∀ j, j < n - 1 - tHit → v (tHit + 1 + j + 1) ≤ v (tHit + 1 + j) + (wFric : Int))
    (hdecPost : ∀ j, j < n - 1 - tHit → v (tHit + 1 + j) - v (tHit + 1 + j + 1) ≤ (wFric : Int))
    (hstepPost : ∀ j, j < n - 1 - tHit →
      (p (tHit + 1 + j + 1) : Int) ≤ (p (tHit + 1 + j) : Int) + 16 * (v (tHit + 1 + j + 1) / 256))
    (hpipe : mainPipeX24Min ≤ p n) :
    545 ≤ n := by
  have hvPre := vel_le_mMaxV33 v tHit hv0 hcapPre hincPre
  have hpPre : p tHit ≤ mainEntryX24 + mMaxDist33 tHit := by
    have key : ∀ k, k ≤ tHit → p k ≤ mainEntryX24 + mMaxDist33 k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k' ih =>
        have ihk := ih (by omega)
        have hvk := hvPre (k' + 1) hk
        have hdiv : v (k' + 1) / 256 ≤ ((mMaxV33 (k' + 1) / 256 : Nat) : Int) := by omega
        have hs := hstepPre k' (by omega)
        show p (k' + 1) ≤ mainEntryX24 + (mMaxDist33 k' + 16 * (mMaxV33 (k' + 1) / 256))
        omega
    exact key tHit (Nat.le_refl tHit)
  let L := n - 1 - tHit
  have hvPost := vel_le_mPostV255 v (tHit + 1) L hHitVel hcapPost hincPost
  have hvBrk : ∀ j, j ≤ L → v (tHit + 1 + j) ≤ (mPostBrakedV255 L j : Int) := by
    intro j hj
    have hback : ∀ d, d ≤ L → v (tHit + 1 + (L - d)) ≤ 255 + (((d + 1) * wFric : Nat) : Int) := by
      intro d hd
      induction d with
      | zero =>
        have hL0 : L - 0 = L := Nat.sub_zero L
        have heq : tHit + 1 + L = n := by omega
        rw [hL0, heq, Nat.zero_add, Nat.one_mul]
        omega
      | succ d' ih =>
        have ihd := ih (by omega)
        have hsub : L - (d' + 1) < L := by omega
        have hd := hdecPost (L - (d' + 1)) hsub
        have hpos : tHit + 1 + (L - (d' + 1)) + 1 = tHit + 1 + (L - d') := by omega
        have hmul : (d' + 1 + 1) * wFric = (d' + 1) * wFric + wFric := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hpos] at hd
        rw [hmul]
        omega
    have hb := hback (L - j) (by omega)
    have hjeq : L - (L - j) = j := by omega
    rw [hjeq] at hb
    have hf := hvPost j hj
    have hdef : mPostBrakedV255 L j = Nat.min (mPostV255 j) (255 + (L + 1 - j) * wFric) := rfl
    rw [hdef]
    have hjeq2 : L - j + 1 = L + 1 - j := by omega
    rw [← hjeq2] at *
    exact nat_min_int_le hf hb
  have hpPost : p n ≤ p (tHit + 1) + mPostBrakedDist255 L := by
    have key : ∀ j, j ≤ L → p (tHit + 1 + j) ≤ p (tHit + 1) + wSumTo (fun i => 16 * (mPostBrakedV255 L (i + 1) / 256)) j := by
      intro j hj
      induction j with
      | zero => simp
      | succ j' ih =>
        have ihj := ih (by omega)
        have hvj := hvBrk (j' + 1) hj
        have hdiv : v (tHit + 1 + (j' + 1)) / 256 ≤ ((mPostBrakedV255 L (j' + 1) / 256 : Nat) : Int) := by omega
        have hs := hstepPost j' (by omega)
        have hpos : tHit + 1 + j' + 1 = tHit + 1 + (j' + 1) := by omega
        rw [hpos] at hs
        show p (tHit + 1 + (j' + 1)) ≤ p (tHit + 1) + (wSumTo (fun i => 16 * (mPostBrakedV255 L (i + 1) / 256)) j' + 16 * (mPostBrakedV255 L (j' + 1) / 256))
        omega
    have hkn := key L (Nat.le_refl _)
    have heq : tHit + 1 + L = n := by omega
    rw [heq] at hkn
    exact hkn
  by_cases hn : 545 ≤ n
  · exact hn
  · exfalso
    have hn544 : n ≤ 544 := by omega
    have hlen : L ≤ 544 - 1 - tHit := by omega
    have hmono : mPostBrakedDist255 L ≤ mPostBrakedDist255 (544 - 1 - tHit) := by
      unfold mPostBrakedDist255
      apply Nat.le_trans (mSumTo_mono (fun i => 16 * (mPostBrakedV255 L (i + 1) / 256))
        (fun i => 16 * (mPostBrakedV255 (544 - 1 - tHit) (i + 1) / 256)) (fun k => by
          unfold mPostBrakedV255
          apply Nat.mul_le_mul_left
          apply Nat.div_le_div_right
          apply Nat.le_min.mpr
          constructor
          · exact Nat.min_le_left _ _
          · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_left (Nat.mul_le_mul_right wFric (by omega)) 255)) L)
      exact wSumTo_le_of_le (fun i => 16 * (mPostBrakedV255 (544 - 1 - tHit) (i + 1) / 256)) hlen
    have hbad := main_545_check tHit (by omega)
    unfold mainEntryX24 at hpPre hbad
    unfold mainPipeX24Min at hpipe hbad
    omega

/-! ### 4. Composed World 4-2 Lower Bounds -/

def forced42Frames : Nat := 617

theorem mMaxDist33_191 : mainEntryX24 + mMaxDist33 191 < 467 * 256 := by decide
theorem mPostBraked_368 : mPostBrakedDist255 368 < mainPipeX24Min - 122623 := by decide
theorem mPostBraked_367_f6802 : mPostBrakedDist255 367 < mainPipeX24Min - 123232 := by decide

/-- **Tier 1C Low-Clip 3-Stage Algebraic (`571 ≤ n`)**:
1. Approach to `col 30` pre-clip (`467 * 256 ≤ p tEnter`): `192 ≤ tEnter`.
2. `col 30` low wall-clip (`468 -> 478`, `≤ 256` subpx/frame push rate): `10 ≤ tExit - tEnter`.
3. Braked sprint (`p tExit ≤ 122623, v tExit ≤ 255 -> mainPipeX24Min, v n ≤ 255`): `369 ≤ n - tExit`. -/
theorem mainRoom_lowClip_frames_ge_571 (p : Nat → Nat) (v : Nat → Int) (tEnter tExit n : Nat)
    (hp0 : p 0 = mainEntryX24)
    (hv0 : v 0 ≤ 0)
    (hcapPre : ∀ k, k ≤ tEnter → (k ≤ 33 → v k ≤ (mCapFlight : Int)) ∧ v k ≤ (wVMaxR : Int))
    (hincPre : ∀ k, k < tEnter → (k < 33 → v (k + 1) ≤ v k + (mFricFlight : Int)) ∧
      v (k + 1) ≤ v k + (wFric : Int))
    (hstepPre : ∀ k, k < tEnter → (p (k + 1) : Int) ≤ (p k : Int) + 16 * (v (k + 1) / 256))
    (hEnter_pos : 467 * 256 ≤ p tEnter)
    (hEnter_push : p tEnter ≤ 120063)
    (hEnter_le : tEnter ≤ tExit)
    (hClip_step : ∀ k, tEnter ≤ k → k < tExit → p (k + 1) ≤ p k + 256)
    (hExit_pos : 478 * 256 ≤ p tExit)
    (hExit_le_top : p tExit ≤ 122623)
    (hExit_le_n : tExit ≤ n)
    (hExit_vel : v tExit ≤ 255)
    (hEnd_vel : v n ≤ 255)
    (hcapPost : ∀ j, j ≤ n - tExit → v (tExit + j) ≤ (wVMaxR : Int))
    (hincPost : ∀ j, j < n - tExit → v (tExit + j + 1) ≤ v (tExit + j) + (wFric : Int))
    (hdecPost : ∀ j, j < n - tExit → v (tExit + j) - v (tExit + j + 1) ≤ (wFric : Int))
    (hstepPost : ∀ j, j < n - tExit →
      (p (tExit + j + 1) : Int) ≤ (p (tExit + j) : Int) + 16 * (v (tExit + j + 1) / 256))
    (hpipe : mainPipeX24Min ≤ p n) :
    571 ≤ n := by
  have hvPre := vel_le_mMaxV33 v tEnter hv0 hcapPre hincPre
  have hpPre : p tEnter ≤ mainEntryX24 + mMaxDist33 tEnter := by
    have key : ∀ k, k ≤ tEnter → p k ≤ mainEntryX24 + mMaxDist33 k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k' ih =>
        have ihk := ih (by omega)
        have hvk := hvPre (k' + 1) hk
        have hdiv : v (k' + 1) / 256 ≤ ((mMaxV33 (k' + 1) / 256 : Nat) : Int) := by omega
        have hs := hstepPre k' (by omega)
        show p (k' + 1) ≤ mainEntryX24 + (mMaxDist33 k' + 16 * (mMaxV33 (k' + 1) / 256))
        omega
    exact key tEnter (Nat.le_refl tEnter)
  have h192 : 192 ≤ tEnter := by
    by_cases hlt : 192 ≤ tEnter
    · exact hlt
    · exfalso
      have hle : tEnter ≤ 191 := by omega
      have hm : mMaxDist33 tEnter ≤ mMaxDist33 191 :=
        wSumTo_le_of_le (fun i => 16 * (mMaxV33 (i + 1) / 256)) hle
      have hbd := mMaxDist33_191
      unfold mainEntryX24 at hpPre hbd
      omega
  have hClip_bound : ∀ d, d ≤ tExit - tEnter → p (tEnter + d) ≤ p tEnter + d * 256 := by
    intro d hd
    induction d with
    | zero => simp
    | succ d' ih =>
      have ihd := ih (by omega)
      have hs := hClip_step (tEnter + d') (by omega) (by omega)
      have hpos : tEnter + d' + 1 = tEnter + (d' + 1) := by omega
      rw [hpos] at hs
      have hmul : (d' + 1) * 256 = d' * 256 + 256 := by omega
      rw [hmul]; omega
  have h10 : 10 ≤ tExit - tEnter := by
    have hb := hClip_bound (tExit - tEnter) (Nat.le_refl _)
    have heq : tEnter + (tExit - tEnter) = tExit := by omega
    rw [heq] at hb
    by_cases hlt : 10 ≤ tExit - tEnter
    · exact hlt
    · exfalso
      have hm : (tExit - tEnter) * 256 ≤ 9 * 256 := by omega
      omega
  let L := n - tExit
  have hvPost := vel_le_mPostV255 v tExit L hExit_vel hcapPost hincPost
  have hvBrk : ∀ j, j ≤ L → v (tExit + j) ≤ (mPostBrakedV255 L j : Int) := by
    intro j hj
    have hback : ∀ d, d ≤ L → v (tExit + (L - d)) ≤ 255 + (((d + 1) * wFric : Nat) : Int) := by
      intro d hd
      induction d with
      | zero =>
        have hL0 : L - 0 = L := Nat.sub_zero L
        have heq : tExit + L = n := by omega
        rw [hL0, heq, Nat.zero_add, Nat.one_mul]
        omega
      | succ d' ih =>
        have ihd := ih (by omega)
        have hsub : L - (d' + 1) < L := by omega
        have hd := hdecPost (L - (d' + 1)) hsub
        have hpos : tExit + (L - (d' + 1)) + 1 = tExit + (L - d') := by omega
        have hmul : (d' + 1 + 1) * wFric = (d' + 1) * wFric + wFric := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hpos] at hd
        rw [hmul]
        omega
    have hb := hback (L - j) (by omega)
    have hjeq : L - (L - j) = j := by omega
    rw [hjeq] at hb
    have hf := hvPost j hj
    have hdef : mPostBrakedV255 L j = Nat.min (mPostV255 j) (255 + (L + 1 - j) * wFric) := rfl
    rw [hdef]
    have hjeq2 : L - j + 1 = L + 1 - j := by omega
    rw [← hjeq2] at *
    exact nat_min_int_le hf hb
  have hpPost : p n ≤ p tExit + mPostBrakedDist255 L := by
    have key : ∀ j, j ≤ L → p (tExit + j) ≤ p tExit + wSumTo (fun i => 16 * (mPostBrakedV255 L (i + 1) / 256)) j := by
      intro j hj
      induction j with
      | zero => simp
      | succ j' ih =>
        have ihj := ih (by omega)
        have hvj := hvBrk (j' + 1) hj
        have hdiv : v (tExit + (j' + 1)) / 256 ≤ ((mPostBrakedV255 L (j' + 1) / 256 : Nat) : Int) := by omega
        have hs := hstepPost j' (by omega)
        have hpos : tExit + j' + 1 = tExit + (j' + 1) := by omega
        rw [hpos] at hs
        show p (tExit + (j' + 1)) ≤ p tExit + (wSumTo (fun i => 16 * (mPostBrakedV255 L (i + 1) / 256)) j' + 16 * (mPostBrakedV255 L (j' + 1) / 256))
        omega
    have hkn := key L (Nat.le_refl _)
    have heq : tExit + L = n := by omega
    rw [heq] at hkn
    exact hkn
  have h369 : 369 ≤ L := by
    by_cases hlt : 369 ≤ L
    · exact hlt
    · exfalso
      have hlen : L ≤ 368 := by omega
      have hmono : mPostBrakedDist255 L ≤ mPostBrakedDist255 368 := by
        unfold mPostBrakedDist255
        apply Nat.le_trans (mSumTo_mono (fun i => 16 * (mPostBrakedV255 L (i + 1) / 256))
          (fun i => 16 * (mPostBrakedV255 368 (i + 1) / 256)) (fun k => by
            unfold mPostBrakedV255
            apply Nat.mul_le_mul_left
            apply Nat.div_le_div_right
            apply Nat.le_min.mpr
            constructor
            · exact Nat.min_le_left _ _
            · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_left (Nat.mul_le_mul_right wFric (by omega)) 255)) L)
        exact wSumTo_le_of_le (fun i => 16 * (mPostBrakedV255 368 (i + 1) / 256)) hlen
      have hbd := mPostBraked_368
      unfold mainPipeX24Min at hpipe hbd
      omega
  omega

/-- **Tier 2 Main Room Corridor Bound (`587 ≤ n`, Maru370 `587` vs HappyLee `588`)** under `M6`. -/
theorem mainRoom_frames_ge_587 (n tClip : Nat)
    (hClip : 219 ≤ tClip) (hPost : 368 ≤ n - tClip) :
    587 ≤ n := by
  omega

theorem world42_tier1_ge_1626 (nMain nWarp : Nat)
    (hMain : 545 ≤ nMain) (hWarp : 464 ≤ nWarp) :
    1626 ≤ forced42Frames + nMain + nWarp := by
  unfold forced42Frames; omega

theorem world42_tier1_drop_ge_1630 (nMain nWarp : Nat)
    (hMain : 545 ≤ nMain) (hWarp : 468 ≤ nWarp) :
    1630 ≤ forced42Frames + nMain + nWarp := by
  unfold forced42Frames; omega

theorem world42_lowClip_ge_1656 (nMain nWarp : Nat)
    (hMain : 571 ≤ nMain) (hWarp : 468 ≤ nWarp) :
    1656 ≤ forced42Frames + nMain + nWarp := by
  unfold forced42Frames; omega

theorem world42_corridor_ge_1680 (nMain nWarp : Nat)
    (hMain : 587 ≤ nMain) (hWarp : 476 ≤ nWarp) :
    1680 ≤ forced42Frames + nMain + nWarp := by
  unfold forced42Frames; omega

theorem world42_no_21frame_rule_save : 1669 < 1680 := by decide

#print axioms enemy42_warp_ptr
#print axioms enemy42_wrong_warp_ptr
#print axioms scrollHandler_impede_mandatory
#print axioms spawn_freefall_33
#print axioms mainRoom_frames_ge_535
#print axioms mainRoom_frames_ge_545
#print axioms mainRoom_lowClip_frames_ge_571
#print axioms mainRoom_frames_ge_587
#print axioms world42_tier1_ge_1626
#print axioms world42_tier1_drop_ge_1630
#print axioms world42_lowClip_ge_1656
#print axioms world42_corridor_ge_1680

end NesMario.Endgame.Room42Main
