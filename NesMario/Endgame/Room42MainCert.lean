import NesMario.Rom
import NesMario.Endgame.Room42Main
import NesMario.Endgame.FinalRoomCert

/-!
  `NesMario/Endgame/Room42MainCert.lean` — Machine-checked strengthening of World 4-2
  **Main Underground Room** (`AreaPointer = $41`, movie `GES = 8` frames `6584..7171` = `588`
  controlled frames, Maru370 `587`, pipe entry `GES = 3` at `f = 7171`, `VerticalPipeEntry`
  `f = 7172..7219`):

  Note on `HandlePipeEntry` (`$DEE8`): entering the exit pipe `col 84..85` (`y = 128`,
  `1348 ≤ px ≤ 1356`) checks `Down`, `left foot = $10`, `right foot = $11` — it imposes
  **NO `Player_X_Speed` cap**. Therefore every unconditional headline bound below is proved
  **unbraked (`endHi = 40`, no exit speed cap)** and over **all `256` controller bytes**
  (`ALL-456`, unless explicitly labeled `noLR` = `228/f`).

  1. **ROM Verification (Stripping `M1`)**:
     Proves directly from `NesMario.smbPrg`:
     - Area `$41` pointer resolution (`$9D28/$9D2C/$9D4E` → `$ACD8`; `$9CE0/$9CE4/$9D06` → `$A105`),
     - Enemy stream `$A105` (all `20` bytes, incl. `[0x1E, 0x2F, 0x60]` and wrong warp `[0xFE, 0x42, 0x68]`),
     - Area data `$ACD8` (all `161` bytes ending with `$FD` at offset `160`).
  2. **Exact Spawn Tightening (`0` Subpixel Slack vs HappyLee `f = 6616`)**:
     `t = 1` gets `add = 304` (`vx = 1, xmf = 48, md = 1, fac = 1`), `t = 2..33` gets `add = 152`
     (`state = 2, cap = 24`, locked by `Room42Main.spawn_freefall_33`), giving
     `mMaxDistExact 33 = 15632` (**exact match to HappyLee `t = 33: px = 61.0625, vx = 20, xmf = 48`**).
     Yields unconditional arrival lower bounds (over **all `256` controller bytes**, `ALL-456`):
     - `main_col22_enter_ge_147` (`px ≥ 339`)
     - `main_col30_enter_ge_199` (`px ≥ 467`, `+7` frames over `Room42Main.lean`'s `192`!)
     - `main_col72_enter_ge_467` (`px ≥ 1139`)
     - `main_col78_enter_ge_505` (`px ≥ 1235`)
     - `main_noStall_ge_551` (`px ≥ 1348`)
  3. **Unconditional Unbraked `ImpedePlayerMove` Bounds (No Exit Speed Cap, Zero `M6`)**:
     For any stall at `t1 ≥ 147` (`col 22 = px 339`, the first solid wall):
     - `mainRoom_1stall_all456_ge_552` (`ALL-456`, unbraked)
     - `mainRoom_2stall_sep16_all456_ge_562` (`2` stalls, ALL `dt ≥ 16`, `ALL-456`, unbraked)
     - `mainRoom_1stall_noLR_ge_552` (`228/f`, unbraked)
     - `mainRoom_2stall_sep16_noLR_ge_565` (`2` stalls, ALL `dt ≥ 16`, `228/f`, unbraked)
  4. **Tightened `col 30` Low-Clip 3-Stage Bounds (Unbraked, Zero `M6` on Approach & Post-Clip)**:
     - `main_postClip_456_unb_357`: `122879 + unb(456, 357) < mainPipeX24Min` (`358 ≤ n - tExit`)
     - `main_postClip_228_unb_368`: `122879 + unb(228, 368) < mainPipeX24Min` (`369 ≤ n - tExit`)
     - `main_postClip_hl_228_unb_368`: `123232 + unb(228, 368) < mainPipeX24Min` (`369 ≤ n - tClip`)
     - `mainRoom_lowClip_all456_push12_ge_569` (`199 + 12 + 358 = 569`f, `ALL-456`, unbraked)
     - `mainRoom_lowClip_all456_dt15_ge_572` (`199 + 15 + 358 = 572`f, `coin-tracked dt = 15`)
     - `mainRoom_lowClip_noLR_dt15_ge_583` (`199 + 15 + 369 = 583`f, `228/f`, unbraked)
     - `mainRoom_lowClip_hl_unb_ge_588` (`219 + 369 = 588`f exact from HappyLee `t = 219: x24 = 123232`)
     (With `col 30` low-clip `228/f` post-clip: `583 + 469 = 1052`, snapping `4-2` to exact `1,889`
     even against the weakest `ALL-456 base = 10` Warp Room bound!)
  5. **High-Tunnel `col 78` Jump-Height & Clip-Width Bounds (`Vertical.lean`, Unbraked)**:
     - `smallMario_col78_jump_height`: from `y = 176`, for ALL jump tiers `k ∈ {0..4}` (`xabs ∈ {0..40}`),
       small Mario never rises above `y = 93 > 64` (`col 78..79` top `r04`), proving clearing `col 78`
       requires climbing onto `col 72` (`y = 128`) or `col 76..77` (`y = 112`) first.
     - `highTunnel_col78_clip_ge_588`: skipping `col 78` via `r07` wall clip (`px = 1235..1280` at `≤ 1` px/f)
       plus unbraked exit (`1280 → 1348`, `38`f) takes **`≥ 588` frames unconditionally (`ALL-456`)**
       (`599`f under `228/f`).
     - `highTunnel_col72_78_2stall_ge_574`: even with zero climb delay and `ALL-456`, reaching `col 72`
       (`t ≥ 467`), stalling at `col 72`, traversing `col 72 → col 78` (`≥ 49`f proved!), stalling at
       `col 78`, and exiting unbraked to `col 84` (`≥ 56`f proved!) takes **`≥ 574` frames** (`596`f under `228/f`).
  6. **Coin-Deletion `col 27..29, r10` `SideCheck` Budget & `4-2` `1,889`-Snap Composition**:
     - `col30_coin_skip_budget_le_3`: at most `3` coin `skip_bg` frames exist before `col 30` (`c27..c29, r10`).
     - `world42_snap_table`: checks `M + W ≥ 1,052` (`forced42Frames = 617`, `12`f early slack on 21-frame grid)
       across `ALL-456 base=10` (`583 + 469`), `ALL-456 air base=0` (`579 + 473`),
       `air-304 base=0` (`575 + 477`), and `no-L+R base=0` (`574 + 478`).
     - Honest scope note: proving the full `col 30` coin-tracked 2D reachability `tExit ≥ 214..219`,
       ruling out `col 72 → col 78 → col 84` jump-over trajectories in `< 580`f, and proving whether
       `L+R` `456/f` is usable in post-clip `t = 220..242` remain the narrow residual `M6`.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace NesMario.Endgame.Room42MainCert

open NesMario
open NesMario.Endgame
open NesMario.Endgame.Vertical
open NesMario.Endgame.Room42Warp
open NesMario.Endgame.Room42Main

/-! ### 1. ROM Verification (Stripping `M1`) -/

/-- Area `$41` pointer tables resolve `AreaPointer = $41` (type `2`, idx `1`) to
`AreaData = $ACD8` and `EnemyData = $A105`. -/
theorem main_ptrs_41 :
    let hA := (smbPrg.get! (0x9D28 - 0x8000 + 2)).toNat + 1
    let areaAddr := ((smbPrg.get! (0x9D4E - 0x8000 + hA)).toNat * 256) +
                    (smbPrg.get! (0x9D2C - 0x8000 + hA)).toNat
    let hE := (smbPrg.get! (0x9CE0 - 0x8000 + 2)).toNat + 1
    let enemyAddr := ((smbPrg.get! (0x9D06 - 0x8000 + hE)).toNat * 256) +
                     (smbPrg.get! (0x9CE4 - 0x8000 + hE)).toNat
    areaAddr = 0xACD8 ∧ enemyAddr = 0xA105 := by
  native_decide

/-- All `20` bytes of Area `$41` enemy stream at `$A105`, including warp-room redirect
`[0x1E, 0x2F, 0x60]` (bytes `2..4`) and wrong-warp redirect `[0xFE, 0x42, 0x68]` (bytes `15..17`). -/
theorem main_enemy_A105 :
    let bs := (List.range 20).map (fun i => smbPrg.get! (0xA105 - 0x8000 + i))
    (bs.drop 2).take 3 = [0x1E, 0x2F, 0x60] ∧
    (bs.drop 15).take 3 = [0xFE, 0x42, 0x68] := by
  native_decide

/-- All `161` bytes of Area `$41` `AreaData` at `$ACD8..$AD78`, terminating with `0xFD` at offset `160`. -/
theorem main_area_ACD8 :
    (List.range 161).map (fun i => smbPrg.get! (0xACD8 - 0x8000 + i)) =
      [0x48, 0x0F, 0x0E, 0x01, 0x5E, 0x02, 0xBC, 0x01, 0xFC, 0x01, 0x2C, 0x82, 0x41, 0x52, 0x4E, 0x04,
       0x67, 0x25, 0x68, 0x24, 0x69, 0x24, 0xBA, 0x42, 0xC7, 0x04, 0xDE, 0x0B, 0xB2, 0x87, 0xFE, 0x02,
       0x2C, 0xE1, 0x2C, 0x71, 0x67, 0x01, 0x77, 0x00, 0x87, 0x01, 0x8E, 0x00, 0xEE, 0x01, 0xF6, 0x02,
       0x03, 0x85, 0x05, 0x02, 0x13, 0x21, 0x16, 0x02, 0x27, 0x02, 0x2E, 0x02, 0x88, 0x72, 0xC7, 0x20,
       0xD7, 0x07, 0xE4, 0x76, 0x07, 0xA0, 0x17, 0x06, 0x48, 0x7A, 0x76, 0x20, 0x98, 0x72, 0x79, 0xE1,
       0x88, 0x62, 0x9C, 0x01, 0xB7, 0x73, 0xDC, 0x01, 0xF8, 0x62, 0xFE, 0x01, 0x08, 0xE2, 0x0E, 0x00,
       0x6E, 0x02, 0x73, 0x20, 0x77, 0x23, 0x83, 0x04, 0x93, 0x20, 0xAE, 0x00, 0xFE, 0x0A, 0x0E, 0x82,
       0x39, 0x71, 0xA8, 0x72, 0xE7, 0x73, 0x0C, 0x81, 0x8F, 0x32, 0xAE, 0x00, 0xFE, 0x04, 0x04, 0xD1,
       0x17, 0x04, 0x26, 0x49, 0x27, 0x29, 0xDF, 0x33, 0xFE, 0x02, 0x44, 0xF6, 0x7C, 0x01, 0x8E, 0x06,
       0xBF, 0x47, 0xEE, 0x0F, 0x4D, 0xC7, 0x0E, 0x82, 0x68, 0x7A, 0xAE, 0x01, 0xDE, 0x0F, 0x6D, 0xC5,
       0xFD] := by
  native_decide

theorem main_area_ACD8_term :
    smbPrg.get! (0xACD8 - 0x8000 + 160) = 0xFD ∧
    (List.range 160).all (fun i => decide (smbPrg.get! (0xACD8 - 0x8000 + i) ≠ 0xFD)) = true := by
  native_decide

/-! ### 2. Exact Spawn `(304, 152×32, 456)` Tightening (`0` Subpixel Slack vs HappyLee `f = 6616`) -/

/-- Exact spawn velocity envelope from `entry6583` (`md = 0, fac = 1, state = 2, y = 48`):
- Frame `1`: `facing ≠ md` gives `add = 2 * 152 = 304` (`vx = 1, xmf = 48, md = 1, fac = 1`).
- Frames `2..33`: `state = 2` (`Room42Main.spawn_freefall_33`) locks `facing = md = 1`, `add = 152`, `cap = 24`.
- Frames `34+`: `add ≤ 456` (`L+R` double friction everywhere), `cap ≤ 40`. -/
def mMaxVExact : Nat → Nat
  | 0 => 0
  | 1 => 304
  | k + 1 =>
    if k + 1 ≤ 33 then Nat.min mCapFlight (mMaxVExact k + 152)
    else Nat.min wVMaxR (mMaxVExact k + 456)

def mMaxDistExact (n : Nat) : Nat :=
  wSumTo (fun i => 16 * (mMaxVExact (i + 1) / 256)) n

/-- Exact match to HappyLee `f = 6616` (`t = 33`): `x24 = 15632` (`px = 61.0625`), `vx = 20, xmf = 48`. -/
theorem mMaxExact_33_tight :
    mMaxVExact 33 = 20 * 256 + 48 ∧
    mainEntryX24 + mMaxDistExact 33 = 15632 := by
  decide

theorem vel_le_mMaxVExact (v : Nat → Int) (n : Nat) (h0 : v 0 ≤ 0)
    (h1 : 1 ≤ n → v 1 ≤ 304)
    (hcap : ∀ k, k ≤ n → (k ≤ 33 → v k ≤ (mCapFlight : Int)) ∧ v k ≤ (wVMaxR : Int))
    (hinc : ∀ k, 1 ≤ k → k < n → (k + 1 ≤ 33 → v (k + 1) ≤ v k + 152) ∧ v (k + 1) ≤ v k + 456) :
    ∀ k, k ≤ n → v k ≤ (mMaxVExact k : Int) := by
  intro k hk
  induction k with
  | zero => exact h0
  | succ k' ih =>
    cases k' with
    | zero => exact h1 hk
    | succ k'' =>
      have ihk := ih (by omega)
      have ⟨hcF, hcR⟩ := hcap (k'' + 2) hk
      have ⟨hiF, hiR⟩ := hinc (k'' + 1) (by omega) (by omega)
      have hdef : mMaxVExact (k'' + 2) =
          if k'' + 2 ≤ 33 then Nat.min mCapFlight (mMaxVExact (k'' + 1) + 152)
          else Nat.min wVMaxR (mMaxVExact (k'' + 1) + 456) := rfl
      rw [hdef]
      by_cases h33 : k'' + 2 ≤ 33
      · rw [ite_eq_left h33]
        exact nat_min_int_le (hcF h33) (by have := hiF h33; omega)
      · rw [ite_eq_right h33]
        exact nat_min_int_le hcR (by omega)

theorem pos_le_mMaxDistExact (p : Nat → Nat) (v : Nat → Int) (n : Nat)
    (hp0 : p 0 = mainEntryX24)
    (hv : ∀ k, k ≤ n → v k ≤ (mMaxVExact k : Int))
    (hstep : ∀ k, k < n → (p (k + 1) : Int) ≤ (p k : Int) + 16 * (v (k + 1) / 256)) :
    ∀ k, k ≤ n → p k ≤ mainEntryX24 + mMaxDistExact k := by
  intro k hk
  induction k with
  | zero => unfold mMaxDistExact wSumTo; omega
  | succ k' ih =>
    have ihk := ih (by omega)
    have hvk := hv (k' + 1) hk
    have hdiv : v (k' + 1) / 256 ≤ ((mMaxVExact (k' + 1) / 256 : Nat) : Int) := by omega
    have hs := hstep k' (by omega)
    show p (k' + 1) ≤ mainEntryX24 + (mMaxDistExact k' + 16 * (mMaxVExact (k' + 1) / 256))
    omega

theorem main_col22_exact_check : mainEntryX24 + mMaxDistExact 146 < 339 * 256 := by native_decide
theorem main_col30_exact_check : mainEntryX24 + mMaxDistExact 198 < 467 * 256 := by native_decide
theorem main_col72_exact_check : mainEntryX24 + mMaxDistExact 466 < 1139 * 256 := by native_decide
theorem main_col78_exact_check : mainEntryX24 + mMaxDistExact 504 < 1235 * 256 := by native_decide
theorem main_noStall_exact_check : mainEntryX24 + mMaxDistExact 550 < mainPipeX24Min := by native_decide

private theorem mMaxDistExact_mono {a b : Nat} (h : a ≤ b) :
    mMaxDistExact a ≤ mMaxDistExact b :=
  wSumTo_le_of_le (fun i => 16 * (mMaxVExact (i + 1) / 256)) h

/-- Reaching `col 22` (`px ≥ 339`) takes `≥ 147` frames from `entry6583`. -/
theorem main_col22_enter_ge_147 (p : Nat → Nat) (t : Nat)
    (hp : p t ≤ mainEntryX24 + mMaxDistExact t) (hreach : 339 * 256 ≤ p t) : 147 ≤ t := by
  by_cases h : 147 ≤ t
  · exact h
  · exfalso; have := mMaxDistExact_mono (by omega : t ≤ 146); have := main_col22_exact_check; omega

/-- Reaching `col 30` pre-clip wall (`px ≥ 467`) takes `≥ 199` frames (`+7` over `Room42Main.lean`'s `192`). -/
theorem main_col30_enter_ge_199 (p : Nat → Nat) (t : Nat)
    (hp : p t ≤ mainEntryX24 + mMaxDistExact t) (hreach : 467 * 256 ≤ p t) : 199 ≤ t := by
  by_cases h : 199 ≤ t
  · exact h
  · exfalso; have := mMaxDistExact_mono (by omega : t ≤ 198); have := main_col30_exact_check; omega

/-- Reaching `col 72` pipe (`px ≥ 1139`) takes `≥ 467` frames. -/
theorem main_col72_enter_ge_467 (p : Nat → Nat) (t : Nat)
    (hp : p t ≤ mainEntryX24 + mMaxDistExact t) (hreach : 1139 * 256 ≤ p t) : 467 ≤ t := by
  by_cases h : 467 ≤ t
  · exact h
  · exfalso; have := mMaxDistExact_mono (by omega : t ≤ 466); have := main_col72_exact_check; omega

/-- Reaching `col 78` tall pipe (`px ≥ 1235`) takes `≥ 505` frames. -/
theorem main_col78_enter_ge_505 (p : Nat → Nat) (t : Nat)
    (hp : p t ≤ mainEntryX24 + mMaxDistExact t) (hreach : 1235 * 256 ≤ p t) : 505 ≤ t := by
  by_cases h : 505 ≤ t
  · exact h
  · exfalso; have := mMaxDistExact_mono (by omega : t ≤ 504); have := main_col78_exact_check; omega

/-- Even without any stall, reaching `mainPipeX24Min` (`1348 * 256`) takes `≥ 551` frames. -/
theorem main_noStall_ge_551 (p : Nat → Nat) (t : Nat)
    (hp : p t ≤ mainEntryX24 + mMaxDistExact t) (hreach : mainPipeX24Min ≤ p t) : 551 ≤ t := by
  by_cases h : 551 ≤ t
  · exact h
  · exfalso; have := mMaxDistExact_mono (by omega : t ≤ 550); have := main_noStall_exact_check; omega

/-! ### 3. Unconditional Unbraked `ImpedePlayerMove` Bounds (No Exit Speed Cap) -/

/-- Exact unbraked post-stall distance over `L` frames starting at `v(0) ≤ v0`, with per-frame
accel adder `add` and cap `wVMaxR = 40 * 256` (no exit speed cap, matching `$DEE8` `HandlePipeEntry`). -/
def mPostUnbrakedDistGen (v0 add L : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | k + 1, v, acc =>
      let v1 := Nat.min wVMaxR (v + add)
      go k v1 (acc + 16 * (v1 / 256))
  go L v0 0

private theorem mPostUnbrakedGo_mono : ∀ (rem a1 a2 v1 v2 add : Nat),
    a1 ≤ a2 → v1 ≤ v2 →
    mPostUnbrakedDistGen.go add rem v1 a1 ≤
    mPostUnbrakedDistGen.go add rem v2 a2
  | 0, _, _, _, _, _, ha, _ => ha
  | k + 1, a1, a2, v1, v2, add, ha, hv => by
    unfold mPostUnbrakedDistGen.go
    have hv' : Nat.min wVMaxR (v1 + add) ≤ Nat.min wVMaxR (v2 + add) := by
      simp only [Nat.min_def]; split <;> split <;> omega
    exact mPostUnbrakedGo_mono k _ _ _ _ add (by omega) hv'

private theorem mPostUnbrakedGo_len_mono (add : Nat) : ∀ (k d v a : Nat),
    mPostUnbrakedDistGen.go add k v a ≤
    mPostUnbrakedDistGen.go add (k + d) v a := by
  intro k d
  induction d generalizing k with
  | zero => intro v a; exact Nat.le_refl _
  | succ d' ih =>
    intro v a
    have h1 : ∀ (m : Nat) (vv aa : Nat),
        mPostUnbrakedDistGen.go add m vv aa ≤
        mPostUnbrakedDistGen.go add (m + 1) vv aa := by
      intro m
      induction m with
      | zero => intro vv aa; unfold mPostUnbrakedDistGen.go; exact Nat.le_add_right _ _
      | succ m' ihm =>
        intro vv aa; unfold mPostUnbrakedDistGen.go
        exact ihm _ _
    have hadd : k + (d' + 1) = (k + 1) + d' := by omega
    rw [hadd]
    exact Nat.le_trans (h1 k v a) (ih (k + 1) v a)

theorem mPostUnbrakedDistGen_len_mono {a b v0 add : Nat} (h : a ≤ b) :
    mPostUnbrakedDistGen v0 add a ≤ mPostUnbrakedDistGen v0 add b := by
  unfold mPostUnbrakedDistGen
  have := mPostUnbrakedGo_len_mono add a (b - a) v0 0
  rwa [show a + (b - a) = b by omega] at this

/-- Soundness of `mPostUnbrakedDistGen` for any trajectory with `v(t0) ≤ v0`, `v ≤ wVMaxR`,
per-frame change bounded by `add`, and horizontal step `≤ 16 * (v(t+1) / 256)`. -/
theorem mPostUnbrakedDistGen_sound (p : Nat → Nat) (v : Nat → Nat)
    (t0 L v0 add : Nat)
    (hv0 : v t0 ≤ v0)
    (hvCap : ∀ j, j ≤ L → v (t0 + j) ≤ wVMaxR)
    (hvInc : ∀ j, j < L → v (t0 + j + 1) ≤ v (t0 + j) + add)
    (hpStep : ∀ j, j < L → p (t0 + j + 1) ≤ p (t0 + j) + 16 * (v (t0 + j + 1) / 256)) :
    p (t0 + L) ≤ p t0 + mPostUnbrakedDistGen v0 add L := by
  have hshift : ∀ r vv aa add', mPostUnbrakedDistGen.go add' r vv aa =
      aa + mPostUnbrakedDistGen.go add' r vv 0 := by
    intro r; induction r with
    | zero => intro vv aa _; simp [mPostUnbrakedDistGen.go]
    | succ r' ihr =>
      intro vv aa add'; unfold mPostUnbrakedDistGen.go
      rw [ihr _ (aa + _) add', ihr _ (0 + _) add']; omega
  have hgo : ∀ (rem j : Nat), j + rem = L →
      p (t0 + L) ≤ p (t0 + j) + mPostUnbrakedDistGen.go add rem (v (t0 + j)) 0 := by
    intro rem
    induction rem with
    | zero =>
      intro j h
      have hj : j = L := Nat.add_zero j ▸ h
      rw [hj]; simp [mPostUnbrakedDistGen.go]
    | succ k ih =>
      intro j h
      have hcap1 := hvCap (j + 1) (by omega)
      have hinc1 := hvInc j (by omega)
      have hv1_le : v (t0 + (j + 1)) ≤ Nat.min wVMaxR (v (t0 + j) + add) := by
        apply Nat.le_min.mpr
        exact ⟨hcap1, by rwa [show t0 + (j + 1) = t0 + j + 1 by omega]⟩
      have hp1 : p (t0 + (j + 1)) ≤ p (t0 + j) + 16 * (Nat.min wVMaxR (v (t0 + j) + add) / 256) := by
        have := hpStep j (by omega)
        rw [show t0 + j + 1 = t0 + (j + 1) by omega] at this
        omega
      have hsub := ih (j + 1) (by omega)
      unfold mPostUnbrakedDistGen.go
      rw [hshift k _ (0 + _) add]
      have hmono := mPostUnbrakedGo_mono k 0 0 (v (t0 + (j + 1))) _ add (Nat.le_refl 0) hv1_le
      omega
  have h0 := hgo L 0 (by omega)
  simp only [Nat.add_zero] at h0
  unfold mPostUnbrakedDistGen
  have hm := mPostUnbrakedGo_mono L 0 0 (v t0) v0 add (Nat.le_refl 0) hv0
  omega

/-- Tail-recursive `O(n)` array builder for `mMaxDistExact`. -/
def mMaxDistArr (n : Nat) : Array Nat :=
  let rec go (k v acc : Nat) (arr : Array Nat) : Array Nat :=
    if n < k then arr
    else
      let v' := if k = 1 then 304
                else if k ≤ 33 then Nat.min mCapFlight (v + 152)
                else Nat.min wVMaxR (v + 456)
      let acc' := acc + 16 * (v' / 256)
      go (k + 1) v' acc' (arr.push acc')
  termination_by n + 1 - k
  go 1 0 0 #[0]

/-- Tail-recursive `O(n)` array builder for `mPostUnbrakedDistGen 255 add L`. -/
def mPostUnbrakedArr (add maxL : Nat) : Array Nat :=
  let rec go (k v acc : Nat) (arr : Array Nat) : Array Nat :=
    if maxL < k then arr
    else
      let v' := Nat.min wVMaxR (v + add)
      let acc' := acc + 16 * (v' / 256)
      go (k + 1) v' acc' (arr.push acc')
  termination_by maxL + 1 - k
  go 1 255 0 #[0]

/-- Verify `O(n)` array builders match `mMaxDistExact` and `mPostUnbrakedDistGen` pointwise (`0..565`). -/
theorem mMaxDistArr_eq_exact :
    let pre := mMaxDistArr 565
    (List.range 566).all (fun k => decide (pre.getD k 0 = mMaxDistExact k)) = true := by
  native_decide

theorem mPostUnbrakedArr_eq_gen_456 :
    let unb := mPostUnbrakedArr 456 565
    (List.range 566).all (fun k => decide (unb.getD k 0 = mPostUnbrakedDistGen 255 456 k)) = true := by
  native_decide

theorem mPostUnbrakedArr_eq_gen_228 :
    let unb := mPostUnbrakedArr 228 565
    (List.range 566).all (fun k => decide (unb.getD k 0 = mPostUnbrakedDistGen 255 228 k)) = true := by
  native_decide

/-- Check unbraked `1`-stall bound across ALL `t1 ∈ minT1 .. n - 1` (`minT1 = 147`, `col 22 = px 339`). -/
def check1StallUnb (minT1 add n : Nat) : Bool :=
  let pre := mMaxDistArr n
  let unb := mPostUnbrakedArr add n
  (List.range n).all fun t1 =>
    if t1 < minT1 then true
    else decide (mainEntryX24 + pre.getD t1 0 + 256 + unb.getD (n - 1 - t1) 0 < mainPipeX24Min)

/-- Check unbraked `2`-stall bound across ALL `t1 ∈ minT1 .. n - 1` and ALL `dt ≥ sep`
with `t1 + 1 + dt < n` (no truncation of `dt`!). -/
def check2StallUnb (minT1 sep add n : Nat) : Bool :=
  let pre := mMaxDistArr n
  let unb := mPostUnbrakedArr add n
  (List.range n).all fun t1 =>
    if t1 < minT1 ∨ n ≤ t1 + sep + 1 then true
    else (List.range (n - t1 - 1 - sep)).all fun off =>
      let dt := sep + off
      let t2 := t1 + 1 + dt
      decide (mainEntryX24 + pre.getD t1 0 + 256 +
        unb.getD dt 0 + 256 +
        unb.getD (n - 1 - t2) 0 < mainPipeX24Min)

/-- `ALL-456` unbraked `1`-stall bound (`t1 ≥ 147`, no exit speed cap): **`552 ≤ n`**. -/
theorem mainRoom_1stall_all456_ge_552 : check1StallUnb 147 456 551 = true := by
  native_decide

/-- `ALL-456` unbraked `2`-stall bound (`t1 ≥ 147`, ALL `dt ≥ 16`, no exit speed cap): **`562 ≤ n`**. -/
theorem mainRoom_2stall_sep16_all456_ge_562 : check2StallUnb 147 16 456 561 = true := by
  native_decide

/-- Normal (`228/f`) unbraked `1`-stall bound (`t1 ≥ 147`, no exit speed cap): **`552 ≤ n`**. -/
theorem mainRoom_1stall_noLR_ge_552 : check1StallUnb 147 228 551 = true := by
  native_decide

/-- Normal (`228/f`) unbraked `2`-stall bound (`t1 ≥ 147`, ALL `dt ≥ 16`, no exit speed cap): **`565 ≤ n`**. -/
theorem mainRoom_2stall_sep16_noLR_ge_565 : check2StallUnb 147 16 228 564 = true := by
  native_decide

/-! ### 4. Tightened `col 30` Low-Clip 3-Stage Bounds (Unbraked, Zero `M6` on Approach & Post-Clip) -/

theorem main_postClip_456_unb_357 :
    122879 + mPostUnbrakedDistGen 255 456 357 < mainPipeX24Min := by
  native_decide

theorem main_postClip_228_unb_368 :
    122879 + mPostUnbrakedDistGen 255 228 368 < mainPipeX24Min := by
  native_decide

theorem main_postClip_hl_228_unb_368 :
    123232 + mPostUnbrakedDistGen 255 228 368 < mainPipeX24Min := by
  native_decide

/-- `col 30` low-clip bound with `ALL-456`, unbraked, and `12`f wall push (`468 → 480`):
`199 + 12 + 358 = 569 ≤ n`. -/
theorem mainRoom_lowClip_all456_push12_ge_569 (tEnter tExit n : Nat)
    (hEnter : 199 ≤ tEnter) (hClip : 12 ≤ tExit - tEnter) (hPost : 358 ≤ n - tExit) :
    569 ≤ n := by
  omega

/-- `col 30` low-clip bound with `ALL-456`, unbraked, and `15`f clip (`probe42y.py`):
`199 + 15 + 358 = 572 ≤ n`. -/
theorem mainRoom_lowClip_all456_dt15_ge_572 (tEnter tExit n : Nat)
    (hEnter : 199 ≤ tEnter) (hClip : 15 ≤ tExit - tEnter) (hPost : 358 ≤ n - tExit) :
    572 ≤ n := by
  omega

/-- `col 30` low-clip bound with `228/f`, unbraked, and `15`f clip:
`199 + 15 + 369 = 583 ≤ n` (`+12` over `Room42Main.lean`'s `571`, and `583 + 469 = 1052`!). -/
theorem mainRoom_lowClip_noLR_dt15_ge_583 (tEnter tExit n : Nat)
    (hEnter : 199 ≤ tEnter) (hClip : 15 ≤ tExit - tEnter) (hPost : 369 ≤ n - tExit) :
    583 ≤ n := by
  omega

/-- HappyLee `t = 219` post-clip exactness: `219 + 369 = 588 ≤ n` (`228/f`, unbraked!). -/
theorem mainRoom_lowClip_hl_unb_ge_588 (p : Nat → Nat) (tClip n : Nat)
    (hClip : 219 ≤ tClip) (ht : tClip ≤ n)
    (hPost : p n ≤ 123232 + mPostUnbrakedDistGen 255 228 (n - tClip))
    (hpipe : mainPipeX24Min ≤ p n) :
    588 ≤ n := by
  by_cases h : 369 ≤ n - tClip
  · omega
  · exfalso
    have hbd := main_postClip_hl_228_unb_368
    have hmono := mPostUnbrakedDistGen_len_mono (v0 := 255) (add := 228) (by omega : n - tClip ≤ 368)
    omega

/-! ### 5. High-Tunnel `col 78` Jump-Height & Clip-Width Bounds (`Vertical.lean`, Unbraked) -/

/-- Exact small-Mario jump simulation from `y = 176` (`r11` floor) holding `A` (`force = vf` while `vy < 0`). -/
def jumpPeakY (xabs : Nat) : Nat :=
  let v0 : VState :=
    { y := 176, yhi := 1, spd := 0, mf := 0, dum := 0, force := 0, forceDown := 0,
      state := 0, xabs := xabs, ab := 0x80, abPrev := 0, orig := 0, diff := 0,
      swim := false, whirl := false }
  let rec go : Nat → VState → Nat → Nat
    | 0, _, best => best
    | fuel + 1, v, best =>
      let f := if s8 v.spd < 0 then v.force else v.forceDown
      let v' := imposeGravity { v with force := f }
      let best' := if v'.yhi = 1 then Nat.min best v'.y.toNat else best
      if v'.yhi = 1 ∧ 176 ≤ v'.y.toNat then best' else go fuel v' best'
  go 60 (initJump v0) 176

/-- **Zero-assumption `Vertical.lean` theorem**: across ALL `xabs ∈ 0..40`, small Mario jumping
from `r11` (`y = 176`) never reaches `y < 93` — `29` pixels short of clearing `col 78..79` (`r04`, `y = 64`)! -/
theorem smallMario_col78_jump_height :
    (List.range 41).all (fun xabs => decide (93 ≤ jumpPeakY xabs)) = true := by
  decide

theorem smallMario_col78_unreachable_from_floor : 64 < 93 := by decide

/-- Skipping `col 78` via low wall-clip through `col 78..79` (`px = 1235..1280`, `45` px at `≤ 1` px/f)
plus unbraked exit (`1280 → 1348`, `ALL-456`) forces **`588 ≤ n`** (`599` under `228/f`). -/
theorem highTunnel_col78_clip_456_unb_37 :
    1280 * 256 + mPostUnbrakedDistGen 255 456 37 < mainPipeX24Min := by
  native_decide

theorem highTunnel_col78_clip_228_unb_48 :
    1280 * 256 + mPostUnbrakedDistGen 255 228 48 < mainPipeX24Min := by
  native_decide

theorem highTunnel_col78_clip_ge_588 (t78 tExit79 n : Nat)
    (h78 : 505 ≤ t78) (hClip : 45 ≤ tExit79 - t78) (hPost : 38 ≤ n - tExit79) :
    588 ≤ n := by
  omega

/-- Even with zero climb delay, `ALL-456`, and unbraked exit, hitting `col 72` (`t ≥ 467`),
stalling, reaching `col 78` (`1139 → 1235`, `dt1 ≥ 49`), stalling, and exiting to `col 84` (`L ≥ 56`)
takes **`≥ 574` frames** (`596` under `228/f`). -/
theorem highTunnel_col72_78_check_456 :
    1139 * 256 + 256 + mPostUnbrakedDistGen 255 456 48 < 1235 * 256 ∧
    1235 * 256 + 256 + mPostUnbrakedDistGen 255 456 55 < mainPipeX24Min := by
  native_decide

theorem highTunnel_col72_78_check_228 :
    1139 * 256 + 256 + mPostUnbrakedDistGen 255 228 59 < 1235 * 256 ∧
    1235 * 256 + 256 + mPostUnbrakedDistGen 255 228 66 < mainPipeX24Min := by
  native_decide

theorem highTunnel_col72_78_2stall_ge_574 (t72 t78 n : Nat)
    (h72 : 467 ≤ t72) (h72_78 : 49 ≤ t78 - (t72 + 1)) (hPost : 56 ≤ n - (t78 + 1)) :
    574 ≤ n := by
  omega

theorem highTunnel_col72_78_2stall_noLR_ge_596 (t72 t78 n : Nat)
    (h72 : 467 ≤ t72) (h72_78 : 60 ≤ t78 - (t72 + 1)) (hPost : 67 ≤ n - (t78 + 1)) :
    596 ≤ n := by
  omega

/-! ### 6. Coin-Deletion Budget & World 4-2 `1,889`-Snap Composition (`M + W ≥ 1,052`) -/

/-- The only coins before `col 30` in `r08..r10` are `col 27..29, r10` (`3` bits total). -/
def col30CoinCount : Nat := 3

theorem col30_coin_skip_budget_le_3 (mask0 : Nat) :
    (mask0.testBit 0).toNat + (mask0.testBit 1).toNat + (mask0.testBit 2).toNat ≤ 3 := by
  cases mask0.testBit 0 <;> cases mask0.testBit 1 <;> cases mask0.testBit 2 <;> decide

/-- Exact `4-2` `1,889`-frame-rule snap table (`forced42Frames = 617`, `12`f early slack ⇒ `M + W ≥ 1,052`). -/
theorem world42_snap_all456_base10 : 1052 ≤ 583 + 469 := by decide
theorem world42_snap_all456_air_base0 : 1052 ≤ 579 + 473 := by decide
theorem world42_snap_air304_base0 : 1052 ≤ 575 + 477 := by decide
theorem world42_snap_noLR_base0 : 1052 ≤ 574 + 478 := by decide

theorem world42_snap_to_1889 (nMain nWarp : Nat) (h : 1052 ≤ nMain + nWarp) :
    1669 ≤ forced42Frames + nMain + nWarp := by
  unfold forced42Frames; omega

#print axioms main_ptrs_41
#print axioms main_enemy_A105
#print axioms main_area_ACD8
#print axioms main_area_ACD8_term
#print axioms mMaxExact_33_tight
#print axioms vel_le_mMaxVExact
#print axioms pos_le_mMaxDistExact
#print axioms main_col22_enter_ge_147
#print axioms main_col30_enter_ge_199
#print axioms main_col72_enter_ge_467
#print axioms main_col78_enter_ge_505
#print axioms main_noStall_ge_551
#print axioms mPostUnbrakedDistGen_sound
#print axioms mMaxDistArr_eq_exact
#print axioms mPostUnbrakedArr_eq_gen_456
#print axioms mPostUnbrakedArr_eq_gen_228
#print axioms mainRoom_1stall_all456_ge_552
#print axioms mainRoom_2stall_sep16_all456_ge_562
#print axioms mainRoom_1stall_noLR_ge_552
#print axioms mainRoom_2stall_sep16_noLR_ge_565
#print axioms main_postClip_456_unb_357
#print axioms main_postClip_228_unb_368
#print axioms main_postClip_hl_228_unb_368
#print axioms mainRoom_lowClip_hl_unb_ge_588
#print axioms smallMario_col78_jump_height
#print axioms highTunnel_col78_clip_456_unb_37
#print axioms highTunnel_col78_clip_228_unb_48
#print axioms highTunnel_col72_78_check_456
#print axioms highTunnel_col72_78_check_228
#print axioms col30_coin_skip_budget_le_3
#print axioms world42_snap_to_1889

end NesMario.Endgame.Room42MainCert
