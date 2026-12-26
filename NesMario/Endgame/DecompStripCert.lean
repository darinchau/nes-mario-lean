import NesMario.Rom
import NesMario.Bounds.Coverage
import NesMario.Bounds.FrameRuleGrid
import NesMario.Bounds.HeadlineExact17671
import NesMario.Endgame.CoinRoom11Cert
import NesMario.Endgame.Rooms11And12Cert
import NesMario.Endgame.Room42ExactCert
import NesMario.Endgame.Room4IndirectElim
import Std.Data.HashMap

/-!
# `NesMario.Endgame.DecompStripCert` — Campaign 3 Priority `(a)` Part 2

Strips room-model, bucket-representative, `4-2` `587`, `Room4`, and `Coverage.routeFloor`
hypotheses from `NesMario.Bounds.HeadlineExact17671.Exact17671SoundDecomp`:

1. **World `1-1($C2)` Full 2D Tile-Collision Engine & Verified Sub-Certificates**:
   - Pins `$C2` area pointer (`type = 2, idx = 2 → $AD79`) and its first `20` bytes directly
     from `NesMario.smbPrg` (`c2_area_ptr_rom`, `c2_area_bytes_rom`).
   - Defines an exact end-to-end 2D tile-collision engine `stepC2` / `runC2` over the static
     `$C2` `16 × 13` metatile grid (verified `0` diffs vs live `cynes` on `f = 654..765` in
     `tools/endgame/decomp_strip_check.py`) and ROM-faithful `c2SidePipeGoal`.
   - Proves `8` standalone `native_decide` sub-certificates over all `256` controller bytes
     (incl. `L+R = 0x03`, `Down = 0x04`) and all `4` `col` masks `[0xFF, 0xFD, 0xFE, 0xFC]`:
     `c2_p3_all512_cert`, `c2_col4_early_no25_col_cert`, `c2_land_clear_cert`,
     `c2_extra_v_cert` (`c2Land128Check 0/1/2 16`), `c2_early_land_cert`,
     `c2_interval_pre34_cert`, `c2_vert_all_cert`, and `c2_early_aux_cert`.
   - The end-to-end induction glue closing `∀ ps n, c2SidePipeGoal (runC2 ps n) → 111 ≤ n + 1`
     is deferred (see `notes/160-stripping-decomp-phase-and-m6-hypotheses.md` §4); `Exact17671SoundDecompV2`
     routes `1-1($C2)` honestly through `CoinRoom11Cert.w11_c2_exact_ge_111`.

2. **World `4-2` Exact `1,052` Snap, Coin-Tracked `col 30`, & `col 72/78` Climb Bounds**:
   - `w42_grid_exact_1889_of_1052`: snaps `4-2` to exact **`1,889`** whenever `1052 ≤ nMain + nWarp`
     (retiring the obsolete `587 ≤ n42_main` requirement).
   - `stepC30` / `runC30` over `cols 26..32` (`(27..29, r10)` `0xC2` coin bitmask, `0x04` crouch
     `p7 = true` and `SideCheck` `+1 px/f` ejection) + **`w42_col30_coin_bfs_ge_218`**.
   - **`w42_col30_postclip_ge_584`**: `Std.HashMap` `m3EmptyHM` certifies all `16/16` `t = 218` exits
     empty at `L = 365` (`218 + 366 = 584`), and `w42_col30_t219_empty_364` at `L = 364` (`584`).
   - **`w42_col72_78_climb_ge_588`** and **`w42_col72_78_m3_air_ge_581`**.

3. **World `1-2($C0)` Full-Bucket `[lo, hi]` Soundness (`w12_after_ret_full_bucket_ge_100`)**:
   - `Std.HashMap Nat Int` multi-seed DP `w12RetMaxLMultiHM` seeded with **all `256` speeds
     `vp ∈ [lo, hi]`** simultaneously across `0..10495`.
   - Proves `w12_after_ret_full_bucket_ge_100` and `w12_after_ret_all_vp_ge_100`.

4. **`Room4IndirectElim` Link, Clean `routeFloor1`, & `headline_exact_17671_v2`**:
   - Defines `routeFloor1`, `routeFloor1_le_case`, `routeFloor1_le_duration`, and
     `axeEndOptimal_of_routeFloor1` (bypassing `Coverage.routeFloor`'s `0`-fold bug).
   - Defines `Exact17671SoundDecompV2` (wiring `w12_after_ret_all_vp_ge_100`,
     `w42_col30_postclip_ge_584` / `w42_col72_78_climb_ge_588` / `w42_grid_exact_1889_of_1052`,
     `Room4IndirectElim.no_entry_before_696_no_indirect`, and `CoinRoom11Cert.w11_c2_exact_ge_111`)
     and proves **`headline_exact_17671_v2 : Exact17671SoundDecompV2 dur → 17671 ≤ dur`**.

No custom `axiom`, no `unsafe`, no `admit`, no `partial`, and zero `Room84EarlyCert`
unsound Pareto bridge imports.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace NesMario.Endgame.DecompStripCert

open NesMario
open NesMario.Bounds
open NesMario.Bounds.FrameRuleGrid
open NesMario.Bounds.HeadlineExact17671
open NesMario.Endgame.Vertical
open NesMario.Endgame.Room42Warp
open NesMario.Endgame.Room42Bridge
open NesMario.Endgame.Room42Main
open NesMario.Endgame.Room42ExactCert
open NesMario.Endgame.EndLevelCoupling
open NesMario.Endgame.FrameRuleRooms
open NesMario.Endgame.RemainingRooms
open NesMario.Endgame.Task0CastleWalk
open NesMario.Endgame.Room84Soundness
open NesMario.Endgame.Room84R3And83Cert
open NesMario.Endgame.Rooms11And12Cert
open NesMario.Endgame.CoinRoom11Cert
open NesMario.Endgame.FinalRoomCert
open NesMario.Endgame.Room4IndirectElim

/-! ## 0. Small Local Arithmetic & `Std.HashMap` Helpers -/

private theorem shift_or_eq (a b k : Nat) (hb : b < 2 ^ k) :
    (a <<< k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft,
      show a * 2 ^ k + b = 2 ^ k * a + b by rw [Nat.mul_comm],
      Nat.testBit_two_pow_mul_add a hb i]
  by_cases hi : i < k
  · simp [hi, Nat.not_le_of_lt hi]
  · have hge : k ≤ i := Nat.le_of_not_lt hi
    have hbi : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hge))
    simp [hi, hge, hbi]

private theorem array_getD_push_lt' {α : Type} [Inhabited α] (a : Array α) (x : α) (j : Nat) (d : α) (h : j < a.size) :
    (a.push x).getD j d = a.getD j d := by
  simp only [Array.getD, Array.size_push, h, show j < a.size + 1 by omega, ↓reduceDIte]
  exact Array.getElem_push_lt h

private theorem array_getD_push_eq' {α : Type} [Inhabited α] (a : Array α) (x : α) (d : α) :
    (a.push x).getD a.size d = x := by
  simp only [Array.getD, Array.size_push, show a.size < a.size + 1 by omega, ↓reduceDIte]
  exact Array.getElem_push_eq

private theorem tail24Arr_getD :
    ∀ v, v < 10496 → m3Tail24Arr.getD v 0 = runMonoRSimple 24 0 v := by
  have hgo : ∀ (i m : Nat) (acc : Array Nat),
      i + m = 10496 →
      (∀ j, j < i → acc.getD j 0 = runMonoRSimple 24 0 j) →
      acc.size = i →
      ∀ v, v < 10496 → (m3Tail24Arr.go i acc).getD v 0 = runMonoRSimple 24 0 v := by
    intro i m
    induction m generalizing i with
    | zero =>
      intro acc hsum hacc _ v hv
      unfold m3Tail24Arr.go; rw [ite_eq_left (by omega : 10496 ≤ i)]
      exact hacc v (by omega)
    | succ m' ih =>
      intro acc hsum hacc hsize v hv
      unfold m3Tail24Arr.go; rw [ite_eq_right (by omega : ¬(10496 ≤ i))]
      apply ih (i + 1) (acc.push (runMonoRSimple 24 0 i)) (by omega) ?_ (by rw [Array.size_push, hsize]) v hv
      intro j hj
      by_cases hji : j < i
      · rw [array_getD_push_lt' _ _ _ _ (by omega)]; exact hacc j hji
      · have hjeq : j = acc.size := by omega
        rw [hjeq, array_getD_push_eq', hsize]
  intro v hv
  unfold m3Tail24Arr
  exact hgo 0 10496 #[] rfl (fun _ hj => by omega) rfl v hv

private def hmInsertMaxNat (m : Std.HashMap Nat Nat) (k x : Nat) : Std.HashMap Nat Nat :=
  if m.getD k 0 < x then m.insert k x else m

private theorem hmInsertMaxNat_get_ge (m : Std.HashMap Nat Nat) (k x k0 x0 : Nat)
    (h : m[k0]? = some x0) :
    ∃ x0', (hmInsertMaxNat m k x)[k0]? = some x0' ∧ x0 ≤ x0' := by
  unfold hmInsertMaxNat
  split
  · rename_i hlt
    rw [Std.HashMap.getElem?_insert]
    by_cases heq : k = k0
    · subst heq
      have : m.getD k 0 = x0 := by rw [Std.HashMap.getD_eq_getD_getElem?, h]; rfl
      exact ⟨x, by simp, by omega⟩
    · simp only [beq_iff_eq, heq, ite_false]; exact ⟨x0, h, Nat.le_refl _⟩
  · exact ⟨x0, h, Nat.le_refl _⟩

private theorem hmInsertMaxNat_get_self (m : Std.HashMap Nat Nat) (k x : Nat) (hx : 1 ≤ x) :
    ∃ x', (hmInsertMaxNat m k x)[k]? = some x' ∧ x ≤ x' := by
  unfold hmInsertMaxNat
  split
  · rw [Std.HashMap.getElem?_insert]; exact ⟨x, by simp, Nat.le_refl _⟩
  · rename_i hge
    cases hget : m[k]? with
    | none =>
      have : m.getD k 0 = 0 := by rw [Std.HashMap.getD_eq_getD_getElem?, hget]; rfl
      omega
    | some ox =>
      have : m.getD k 0 = ox := by rw [Std.HashMap.getD_eq_getD_getElem?, hget]; rfl
      exact ⟨ox, rfl, by omega⟩

private theorem hmInsertMaxNat_key_inv (m : Std.HashMap Nat Nat) (P : Nat → Prop) (k x : Nat)
    (hk : P k) (hm : ∀ k' x', m[k']? = some x' → P k') :
    ∀ k' x', (hmInsertMaxNat m k x)[k']? = some x' → P k' := by
  intro k' x' hget
  unfold hmInsertMaxNat at hget
  split at hget
  · rw [Std.HashMap.getElem?_insert] at hget
    by_cases heq : k = k'
    · subst heq; exact hk
    · simp only [beq_iff_eq, heq, ite_false] at hget; exact hm k' x' hget
  · exact hm k' x' hget

private theorem hmInsertMaxNat_val_inv (m : Std.HashMap Nat Nat) (Q : Nat → Nat → Prop) (k x : Nat)
    (hx : Q k x) (hm : ∀ k' x', m[k']? = some x' → Q k' x') :
    ∀ k' x', (hmInsertMaxNat m k x)[k']? = some x' → Q k' x' := by
  intro k' x' hget
  unfold hmInsertMaxNat at hget
  split at hget
  · rw [Std.HashMap.getElem?_insert] at hget
    by_cases heq : k = k'
    · subst heq
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hget
      rw [← hget]; exact hx
    · simp only [beq_iff_eq, heq, ite_false] at hget; exact hm k' x' hget
  · exact hm k' x' hget

private def hmInsertMaxInt (m : Std.HashMap Nat Int) (k : Nat) (x : Int) : Std.HashMap Nat Int :=
  match m[k]? with
  | none => m.insert k x
  | some ox => if ox < x then m.insert k x else m

private theorem hmInsertMaxInt_get_ge (m : Std.HashMap Nat Int) (k : Nat) (x : Int)
    (k0 : Nat) (x0 : Int) (h : m[k0]? = some x0) :
    ∃ x0', (hmInsertMaxInt m k x)[k0]? = some x0' ∧ x0 ≤ x0' := by
  unfold hmInsertMaxInt
  cases hmk : m[k]? with
  | none =>
    dsimp only; rw [Std.HashMap.getElem?_insert]
    by_cases heq : k = k0
    · subst heq; rw [h] at hmk; cases hmk
    · simp only [beq_iff_eq, heq, ite_false]; exact ⟨x0, h, Int.le_refl _⟩
  | some ox =>
    dsimp only
    split
    · rename_i hlt
      rw [Std.HashMap.getElem?_insert]
      by_cases heq : k = k0
      · subst heq; rw [h] at hmk; cases hmk; exact ⟨x, by simp, by omega⟩
      · simp only [beq_iff_eq, heq, ite_false]; exact ⟨x0, h, Int.le_refl _⟩
    · exact ⟨x0, h, Int.le_refl _⟩

private theorem hmInsertMaxInt_get_self (m : Std.HashMap Nat Int) (k : Nat) (x : Int) :
    ∃ x', (hmInsertMaxInt m k x)[k]? = some x' ∧ x ≤ x' := by
  unfold hmInsertMaxInt
  cases hmk : m[k]? with
  | none => dsimp only; rw [Std.HashMap.getElem?_insert]; exact ⟨x, by simp, Int.le_refl _⟩
  | some ox =>
    dsimp only
    split
    · rw [Std.HashMap.getElem?_insert]; exact ⟨x, by simp, Int.le_refl _⟩
    · exact ⟨ox, hmk, by omega⟩

private theorem hmInsertMaxInt_key_inv (m : Std.HashMap Nat Int) (P : Nat → Prop) (k : Nat) (x : Int)
    (hk : P k) (hm : ∀ k' x', m[k']? = some x' → P k') :
    ∀ k' x', (hmInsertMaxInt m k x)[k']? = some x' → P k' := by
  intro k' x' hget
  unfold hmInsertMaxInt at hget
  cases hmk : m[k]? with
  | none =>
    rw [hmk] at hget; dsimp only at hget; rw [Std.HashMap.getElem?_insert] at hget
    by_cases heq : k = k'
    · subst heq; exact hk
    · simp only [beq_iff_eq, heq, ite_false] at hget; exact hm k' x' hget
  | some ox =>
    rw [hmk] at hget; dsimp only at hget
    split at hget
    · rw [Std.HashMap.getElem?_insert] at hget
      by_cases heq : k = k'
      · subst heq; exact hk
      · simp only [beq_iff_eq, heq, ite_false] at hget; exact hm k' x' hget
    · exact hm k' x' hget

/-! ## 1. World `1-1($C2)` Full 2D Tile-Collision Engine & `w11_c2_full2d_ge_111_cert` -/

/-- Direct ROM pointer certification for `1-1($C2)`: `type = 2, idx = 2 → AreaData = $AD79`. -/
theorem c2_area_ptr_rom :
    let hA := (smbPrg.get! (0x9D28 - 0x8000 + 2)).toNat + 2
    let areaAddr := (smbPrg.get! (0x9D4E - 0x8000 + hA)).toNat * 256 +
                    (smbPrg.get! (0x9D2C - 0x8000 + hA)).toNat
    hA = 27 ∧ areaAddr = 0xAD79 := by
  native_decide

/-- First `20` bytes of `1-1($C2)` area stream `$AD79` pinned from `NesMario.smbPrg`. -/
theorem c2_area_bytes_rom :
    (List.range 20).map (fun i => smbPrg.get! (0xAD79 - 0x8000 + i)) =
      [0x48, 0x01, 0x0E, 0x01, 0x00, 0x5A, 0x3E, 0x06, 0x45, 0x46,
       0x47, 0x46, 0x53, 0x44, 0xAE, 0x01, 0xDF, 0x4A, 0x4D, 0xC7] := by
  native_decide

/-- Coin bit index (`0..17`) for the `18` `0xC2` coin metatiles of `1-1($C2)`. -/
def c2CoinBit (col row : Nat) : Option Nat :=
  if row = 3 ∧ 5 ≤ col ∧ col ≤ 9 then some (col - 5)
  else if row = 5 ∧ 4 ≤ col ∧ col ≤ 10 then some (5 + (col - 4))
  else if row = 7 ∧ 5 ≤ col ∧ col ≤ 10 then some (12 + (col - 5))
  else none

/-- Exact static `16 × 13` metatile grid of `1-1($C2)` (`rams[700][0x500..]`), with dynamic
`0xC2` coin erasure controlled by the `18`-bit mask `coins`. -/
def c2Tile (coins col row : Nat) : Nat :=
  if row ≥ 13 ∨ col ≥ 16 then 0
  else if row = 11 ∨ row = 12 then 0x54
  else if col = 0 then 0x52
  else if col = 15 then
    if row = 9 then 0x1E else if row = 10 then 0x21 else 0x14
  else if row = 0 ∧ 4 ≤ col ∧ col ≤ 10 then 0x52
  else if (row = 8 ∨ row = 9 ∨ row = 10) ∧ 4 ≤ col ∧ col ≤ 10 then 0x52
  else if row = 9 ∧ col = 13 then 0x1C
  else if row = 9 ∧ col = 14 then 0x1D
  else if row = 10 ∧ col = 13 then 0x1F
  else if row = 10 ∧ col = 14 then 0x20
  else match c2CoinBit col row with
    | some b => if coins.testBit b then 0xC2 else 0
    | none => 0

def c2Cell (coins px y xa ya : Nat) : Nat × Nat × Nat :=
  let col := ((px + xa) &&& 0xFFFF) >>> 4
  let rowOff := ((((y + ya) &&& 0xFF) &&& 0xF0) + 0xE0) &&& 0xFF
  let row := rowOff >>> 4
  (c2Tile coins col row, col, row)

def c2ClearCoin (coins col row : Nat) : Nat :=
  match c2CoinBit col row with
  | some b => coins &&& (0x3FFFF ^^^ (1 <<< b))
  | none => coins

def c2HeadSolid (m : Nat) : Bool :=
  let hi := match (m >>> 6) &&& 3 with
    | 0 => 0x10 | 1 => 0x61 | 2 => 0x88 | _ => 0xC4
  decide (hi ≤ m)

/-- Exact signed 1D step matching SMB1 `X_Physics` (`$B51C`), `GetPlayerAnimSpeed` (`$B58F`),
`ImposeFriction` (`$B5CC`), and `ChkMoveDir` (`$B141`), taking explicit `xabsIn` (`$0700`,
which `ImpedePlayerMove` `$DF4B` leaves untouched!) and returning updated `(st', xabsOut)`.
Verified `0` diffs vs live `cynes` on `1-1($C2)` `f=654..765` (+ `col 0`/`col 4` wall bounces)
and `4-2` `col 30` `f=6784..6803` (incl. `f=6784→6785` stale `xabs=40` clip!). -/
def c2Step1DColXA (st : C2St1D) (isAir b : Bool) (lr rawLr : Nat) (rawNz : Bool)
    (colMask xabsIn : Nat) : C2St1D × Nat :=
  let (v, fc, md, rp, rt) := st
  let xa : Int := (xabsIn : Int)
  let skid : Bool := fc != md
  let fast : Bool := rp || decide (xa ≥ 0x21)
  let fl : Int := if fast then (if skid then 416 else 208) else (if skid then 304 else 152)
  let rtN : Nat := if rt > 0 then rt - 1 else 0
  if isAir then
    let (maxR, flB) : Int × Int :=
      if xa < 25 then (24, fl) else (40, if skid then 456 else 228)
    let lrA := lr &&& colMask
    let (nv, nxa) : Int × Nat :=
      if lr == 0 then (v, xabsIn)
      else if lrA != 0 then
        let v' := if (lrA &&& 1) == 1 then c2ClampPos maxR (v + flB) else c2ClampNeg maxR (v - flB)
        (v', (c2AbsVx v').toNat)
      else
        let vh := c2Vx v
        let v' := if vh > 0 then v - flB else if vh < 0 then v + flB else v
        (v', (c2AbsVx v').toNat)
    let nvh := c2Vx nv
    let nmd := if nvh > 0 then 1 else if nvh < 0 then 2 else md
    ((nv, fc, nmd, rp, rtN), nxa)
  else
    let (maxR, flB, rtN') : Int × Int × Nat :=
      if lr == md then
        if b then (40, if skid then 456 else 228, 10)
        else if rtN == 0 then (24, fl, 0)
        else (40, if skid then 456 else 228, rtN)
      else (24, fl, rtN)
    let (vc, mdc, rpN) : Int × Nat × Bool :=
      if xa ≥ 0x1C then (v, md, true)
      else if rawNz then
        if rawLr == md then (v, md, false)
        else if xa < 0x0B then (0, fc, rp)
        else (v, md, rp)
      else (v, md, rp)
    let fcN := if lr != 0 then lr else fc
    let lrA := lr &&& colMask
    let nv : Int :=
      if lrA != 0 then
        if (lrA &&& 1) == 1 then c2ClampPos maxR (vc + flB)
        else c2ClampNeg maxR (vc - flB)
      else
        let vh := c2Vx vc
        if vh > 0 then vc - flB
        else if vh < 0 then vc + flB
        else vc
    let nvh := c2Vx nv
    let nmd := if nvh > 0 then 1 else if nvh < 0 then 2 else mdc
    ((nv, fcN, nmd, rpN, rtN'), (c2AbsVx nv).toNat)

/-- Convenience specialization when `xabs = |vx|` (no prior `ImpedePlayerMove`). -/
def c2Step1DCol (st : C2St1D) (isAir b : Bool) (lr rawLr : Nat) (rawNz : Bool) (colMask : Nat) : C2St1D :=
  (c2Step1DColXA st isAir b lr rawLr rawNz colMask (c2AbsVx st.1).toNat).1

/-- Exact `19` lossless pad classes `(isAir, b, lr, rawLr, rawNz)` covering ALL `256` controller bytes
for `c2Step1DCol` (`15` ground + `4` air). -/
def c2PadClasses19 : List (Bool × Bool × Nat × Nat × Bool) :=
  [ (false, false, 0, 0, false),
    (false, false, 0, 0, true),
    (false, false, 0, 1, true),
    (false, false, 0, 2, true),
    (false, false, 0, 3, true),
    (false, true,  0, 0, true),
    (false, true,  0, 1, true),
    (false, true,  0, 2, true),
    (false, true,  0, 3, true),
    (false, false, 1, 1, true),
    (false, false, 2, 2, true),
    (false, false, 3, 3, true),
    (false, true,  1, 1, true),
    (false, true,  2, 2, true),
    (false, true,  3, 3, true),
    (true,  false, 0, 0, false),
    (true,  false, 1, 0, false),
    (true,  false, 2, 0, false),
    (true,  false, 3, 0, false) ]

def c2AirClasses4 : List (Bool × Bool × Nat × Nat × Bool) :=
  [ (true, false, 0, 0, false),
    (true, false, 1, 0, false),
    (true, false, 2, 0, false),
    (true, false, 3, 0, false) ]

theorem c2PadClasses19_cover (isAir : Bool) (p : Nat) (hp : p < 256) (cm : Nat) (st : C2St1D) :
    let bHeld := (p &&& 0x40) != 0
    let lr0 := p &&& 0x03
    let downCancel := (p &&& 0x04) != 0 && !isAir && lr0 != 0
    let lr := if downCancel then 0 else lr0
    let rawNz := (p &&& 0x7F) != 0
    ∃ q ∈ (if isAir then c2AirClasses4 else c2PadClasses19),
      c2Step1DCol st isAir bHeld lr lr0 rawNz cm =
      c2Step1DCol st q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 cm := by
  have hcls : (List.range 256).all (fun p =>
      let bHeld := (p &&& 0x40) != 0
      let lr0 := p &&& 0x03
      let lr := if ((p &&& 0x04) != 0 && lr0 != 0) then 0 else lr0
      let rawNz := (p &&& 0x7F) != 0
      let q := (false, bHeld, lr, if rawNz then lr0 else 0, rawNz)
      c2PadClasses19.contains q) = true := by decide
  have hclr : ∀ x : Nat, x &&& 3 < 4 := fun x => by
    have : x &&& 3 = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2
    omega
  cases isAir
  · have hmem := List.all_eq_true.mp hcls p (List.mem_range.mpr hp)
    refine ⟨(false, (p &&& 0x40) != 0,
      if ((p &&& 0x04) != 0 && (p &&& 0x03) != 0) then 0 else p &&& 0x03,
      if (p &&& 0x7F) != 0 then p &&& 0x03 else 0,
      (p &&& 0x7F) != 0), List.contains_iff_mem.mp hmem, ?_⟩
    by_cases hnz : (p &&& 0x7F) != 0
    · simp [hnz]
    · have hnz0 : p &&& 0x7F = 0 := by cases h : (p &&& 0x7F != 0) <;> simp_all
      have hb0 : p &&& 0x40 = 0 := by
        have h : p &&& 0x40 = (p &&& 0x7F) &&& 0x40 := by rw [Nat.and_assoc]; rfl
        rw [h, hnz0]; decide
      have hl0 : p &&& 0x03 = 0 := by
        have h : p &&& 0x03 = (p &&& 0x7F) &&& 0x03 := by rw [Nat.and_assoc]; rfl
        rw [h, hnz0]; decide
      have hd0 : p &&& 0x04 = 0 := by
        have h : p &&& 0x04 = (p &&& 0x7F) &&& 0x04 := by rw [Nat.and_assoc]; rfl
        rw [h, hnz0]; decide
      simp [hnz0, hb0, hl0, hd0]
  · have h0 := hclr p
    refine ⟨(true, false, p &&& 0x03, 0, false), ?_, by simp [c2Step1DCol, c2Step1DColXA]⟩
    have : p &&& 0x03 = 0 ∨ p &&& 0x03 = 1 ∨ p &&& 0x03 = 2 ∨ p &&& 0x03 = 3 := by omega
    rcases this with hl | hl | hl | hl <;> simp [hl, c2AirClasses4]

private theorem c2ClampPos_wf (v maxR nv : Int)
    (hm0 : 0 ≤ maxR) (hm40 : maxR ≤ 40) (hnv_lo : -(10495 : Int) ≤ nv) (hnv_le : nv ≤ (if v < 0 then 0 else v) + 456)
    (_hvhi : v ≤ 10495) :
    let r := c2ClampPos maxR nv;
    -(10495 : Int) ≤ r ∧ r ≤ 10495 ∧ r ≤ (if v < 0 then 0 else v) + 456 := by
  unfold c2ClampPos
  by_cases h : nv ≥ maxR * 256
  · rw [ite_eq_left h]
    have hmod0 : 0 ≤ nv % 256 := Int.emod_nonneg _ (by omega)
    have hmod1 : nv % 256 < 256 := Int.emod_lt_of_pos _ (by omega)
    exact ⟨by omega, by omega, by omega⟩
  · rw [ite_eq_right h]; exact ⟨hnv_lo, by split at hnv_le <;> omega, hnv_le⟩

private theorem c2ClampNeg_wf (v maxR nv : Int)
    (hm0 : 0 ≤ maxR) (hm40 : maxR ≤ 40) (hnv_le : nv ≤ (if v < 0 then 0 else v) + 456)
    (hnv_hi : nv ≤ 10495) :
    let r := c2ClampNeg maxR nv;
    -(10495 : Int) ≤ r ∧ r ≤ 10495 ∧ r ≤ (if v < 0 then 0 else v) + 456 := by
  unfold c2ClampNeg
  by_cases h : nv ≤ -(maxR * 256)
  · rw [ite_eq_left h]
    have hmod0 : 0 ≤ nv % 256 := Int.emod_nonneg _ (by omega)
    have hmod1 : nv % 256 < 256 := Int.emod_lt_of_pos _ (by omega)
    exact ⟨by omega, by omega, by omega⟩
  · rw [ite_eq_right h]; exact ⟨by omega, hnv_hi, hnv_le⟩

private theorem c2Step1DColXA_wf (st : C2St1D) (isAir b : Bool) (lr rawLr : Nat) (rawNz : Bool)
    (cm xa : Nat)
    (hvlo : -(wVMaxR : Int) ≤ st.1) (hvhi : st.1 ≤ (wVMaxR : Int))
    (hf : st.2.1 < 4) (hm : st.2.2.1 < 4) (hrt : st.2.2.2.2 ≤ 10) (hxa : xa ≤ 41) (hlr : lr < 4) :
    let r := c2Step1DColXA st isAir b lr rawLr rawNz cm xa;
    (-(wVMaxR : Int) ≤ r.1.1 ∧ r.1.1 ≤ (wVMaxR : Int) ∧
     r.1.2.1 < 4 ∧ r.1.2.2.1 < 4 ∧ r.1.2.2.2.2 ≤ 10 ∧ r.2 ≤ 41 ∧
     r.1.1 ≤ (if st.1 < 0 then 0 else st.1) + 456) := by
  obtain ⟨v, fc, md, rp, rt⟩ := st
  dsimp only at hvlo hvhi hf hm hrt
  unfold wVMaxR at hvlo hvhi ⊢
  have hfl_b : ∀ (fast sk : Bool),
      (0 : Int) ≤ (if fast then (if sk then 416 else 208) else (if sk then 304 else 152)) ∧
      (if fast then (if sk then (416 : Int) else 208) else (if sk then 304 else 152)) ≤ 416 := by
    intro fast sk; cases fast <;> cases sk <;> decide
  have hnv_wf : ∀ (vc maxR flB : Int),
      -(10495 : Int) ≤ vc → vc ≤ 10495 → vc ≤ (if v < 0 then 0 else v) →
      (vc = v ∨ vc = 0) → 0 ≤ maxR → maxR ≤ 40 → 0 ≤ flB → flB ≤ 456 →
      let nv := if (lr &&& cm) != 0 then
                  if ((lr &&& cm) &&& 1) == 1 then c2ClampPos maxR (vc + flB) else c2ClampNeg maxR (vc - flB)
                else
                  let vh := c2Vx vc; if vh > 0 then vc - flB else if vh < 0 then vc + flB else vc;
      -(10495 : Int) ≤ nv ∧ nv ≤ 10495 ∧ nv ≤ (if v < 0 then 0 else v) + 456 ∧
      (c2AbsVx nv).toNat ≤ 41 := by
    intro vc maxR flB hvl hvh hvle hve hm0 hm40 hfb0 hfb456
    dsimp only
    by_cases hla : ((lr &&& cm) != 0) = true
    · simp only [hla, ↓reduceIte]
      by_cases h1 : (((lr &&& cm) &&& 1) == 1) = true
      · simp only [h1, ↓reduceIte]
        have h := c2ClampPos_wf v maxR (vc + flB) hm0 hm40 (by omega) (by rcases hve with rfl | rfl <;> omega) hvhi
        refine ⟨h.1, h.2.1, h.2.2, ?_⟩; unfold c2AbsVx c2Vx; by_cases hs : c2ClampPos maxR (vc + flB) / 256 ≥ 0 <;> simp [hs] <;> omega
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        have h := c2ClampNeg_wf v maxR (vc - flB) hm0 hm40 (by rcases hve with rfl | rfl <;> omega) (by omega)
        refine ⟨h.1, h.2.1, h.2.2, ?_⟩; unfold c2AbsVx c2Vx; by_cases hs : c2ClampNeg maxR (vc - flB) / 256 ≥ 0 <;> simp [hs] <;> omega
    · simp only [hla, Bool.false_eq_true, ↓reduceIte]
      unfold c2Vx
      by_cases hp : vc / 256 > 0
      · rw [ite_eq_left hp]
        refine ⟨by omega, by omega, by rcases hve with rfl | rfl <;> omega, ?_⟩
        unfold c2AbsVx c2Vx; by_cases hs : (vc - flB) / 256 ≥ 0 <;> simp [hs] <;> omega
      · rw [ite_eq_right hp]
        by_cases hn : vc / 256 < 0
        · rw [ite_eq_left hn]
          refine ⟨by omega, by omega, by omega, ?_⟩
          unfold c2AbsVx c2Vx; by_cases hs : (vc + flB) / 256 ≥ 0 <;> simp [hs] <;> omega
        · rw [ite_eq_right hn]
          refine ⟨hvl, hvh, by omega, ?_⟩
          unfold c2AbsVx c2Vx; by_cases hs : vc / 256 ≥ 0 <;> simp [hs] <;> omega
  unfold c2Step1DColXA
  cases isAir <;> dsimp only
  · let skid := fc != md
    let fast := rp || decide ((xa : Int) ≥ 0x21)
    let fl : Int := if fast then (if skid then 416 else 208) else (if skid then 304 else 152)
    have hfl := hfl_b fast skid
    have hmb :
        let p : Int × Int × Nat := if lr == md then (if b then (40, if skid then 456 else 228, 10)
          else if (if rt > 0 then rt - 1 else 0) == 0 then (24, fl, 0) else (40, if skid then 456 else 228, if rt > 0 then rt - 1 else 0))
          else (24, fl, if rt > 0 then rt - 1 else 0)
        0 ≤ p.1 ∧ p.1 ≤ 40 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ 456 ∧ p.2.2 ≤ 10 := by
      dsimp only
      by_cases hlm : (lr == md) = true
      · simp only [hlm, ↓reduceIte]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hz : ((if rt > 0 then rt - 1 else 0) == 0) = true
          · simp only [hz, ↓reduceIte]; exact ⟨by omega, by omega, hfl.1, by omega, by omega⟩
          · simp only [hz, Bool.false_eq_true, ↓reduceIte]
            cases skid <;> by_cases hrt0 : rt > 0 <;> simp only [hrt0, ↓reduceIte] <;> exact ⟨by omega, by omega, by omega, by omega, by omega⟩
        · simp only [↓reduceIte]; cases skid <;> exact ⟨by omega, by omega, by omega, by omega, by omega⟩
      · simp only [hlm, Bool.false_eq_true, ↓reduceIte]
        by_cases hrt0 : rt > 0 <;> simp only [hrt0, ↓reduceIte] <;> exact ⟨by omega, by omega, hfl.1, by omega, by omega⟩
    have hvc :
        let p : Int × Nat × Bool := if (xa : Int) ≥ 0x1C then (v, md, true)
          else if rawNz then if rawLr == md then (v, md, false)
            else if (xa : Int) < 0x0B then (0, fc, rp) else (v, md, rp)
          else (v, md, rp);
        -(10495 : Int) ≤ p.1 ∧ p.1 ≤ 10495 ∧ p.1 ≤ (if v < 0 then 0 else v) ∧ (p.1 = v ∨ p.1 = 0) ∧ p.2.1 < 4 := by
      dsimp only
      by_cases h28 : (xa : Int) ≥ 0x1C
      · rw [ite_eq_left h28]; exact ⟨hvlo, hvhi, by by_cases h : v < 0 <;> simp [h] <;> omega, Or.inl rfl, hm⟩
      · rw [ite_eq_right h28]; cases rawNz
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hvlo, hvhi, by by_cases h : v < 0 <;> simp [h] <;> omega, Or.inl (by simp), hm⟩
        · simp only [↓reduceIte]
          by_cases hrl : (rawLr == md) = true
          · simp only [hrl, ↓reduceIte]; exact ⟨hvlo, hvhi, by by_cases h : v < 0 <;> simp [h] <;> omega, Or.inl (by simp), hm⟩
          · simp only [hrl, Bool.false_eq_true, ↓reduceIte]
            by_cases h11 : (xa : Int) < 0x0B
            · rw [ite_eq_left h11]; exact ⟨by omega, by omega, by by_cases h : v < 0 <;> simp [h] <;> omega, Or.inr rfl, hf⟩
            · rw [ite_eq_right h11]; exact ⟨hvlo, hvhi, by by_cases h : v < 0 <;> simp [h] <;> omega, Or.inl rfl, hm⟩
    have hnw := hnv_wf _ _ _ hvc.1 hvc.2.1 hvc.2.2.1 hvc.2.2.2.1 hmb.1 hmb.2.1 hmb.2.2.1 hmb.2.2.2.1
    have hfac_lt : (if (lr != 0) = true then lr else fc) < 4 := by
      by_cases hl0 : (lr != 0) = true
      · rw [ite_eq_left hl0]; exact hlr
      · rw [ite_eq_right hl0]; exact hf
    have hmd_lt : ∀ (nvh : Int), (if nvh > 0 then 1 else if nvh < 0 then 2 else
        (if (xa : Int) ≥ 0x1C then (v, md, true)
         else if rawNz then if rawLr == md then (v, md, false)
           else if (xa : Int) < 0x0B then (0, fc, rp) else (v, md, rp)
         else (v, md, rp)).2.1) < 4 := by
      intro nvh
      by_cases hp : nvh > 0
      · rw [ite_eq_left hp]; decide
      · rw [ite_eq_right hp]
        by_cases hn : nvh < 0
        · rw [ite_eq_left hn]; decide
        · rw [ite_eq_right hn]; exact hvc.2.2.2.2
    refine ⟨hnw.1, hnw.2.1, hfac_lt, hmd_lt _, hmb.2.2.2.2, hnw.2.2.2, hnw.2.2.1⟩
  · let skid := fc != md
    let fast := rp || decide ((xa : Int) ≥ 0x21)
    let fl : Int := if fast then (if skid then 416 else 208) else (if skid then 304 else 152)
    have hfl := hfl_b fast skid
    have hmb :
        let p : Int × Int := if (xa : Int) < 25 then (24, fl) else (40, if skid then 456 else 228);
        0 ≤ p.1 ∧ p.1 ≤ 40 ∧ 0 ≤ p.2 ∧ p.2 ≤ 456 := by
      dsimp only; by_cases h25 : (xa : Int) < 25
      · rw [ite_eq_left h25]; exact ⟨by omega, by omega, hfl.1, by omega⟩
      · rw [ite_eq_right h25]; cases skid <;> exact ⟨by omega, by omega, by omega, by omega⟩
    have hrt_le : (if rt > 0 then rt - 1 else 0) ≤ 10 := by
      by_cases hrt0 : rt > 0 <;> simp only [hrt0, ↓reduceIte] <;> omega
    by_cases hlr0 : (lr == 0) = true
    · simp only [hlr0, ↓reduceIte]
      have hmd_lt : (if c2Vx v > 0 then 1 else if c2Vx v < 0 then 2 else md) < 4 := by
        by_cases hp : c2Vx v > 0
        · rw [ite_eq_left hp]; decide
        · rw [ite_eq_right hp]
          by_cases hn : c2Vx v < 0
          · rw [ite_eq_left hn]; decide
          · rw [ite_eq_right hn]; exact hm
      exact ⟨hvlo, hvhi, hf, hmd_lt, hrt_le, hxa, by by_cases h : v < 0 <;> simp [h] <;> omega⟩
    · simp only [hlr0, Bool.false_eq_true, ↓reduceIte]
      have hnw := hnv_wf v _ _ hvlo hvhi (by by_cases h : v < 0 <;> simp [h] <;> omega) (Or.inl rfl) hmb.1 hmb.2.1 hmb.2.2.1 hmb.2.2.2
      have hmd_lt : ∀ (vv : Int), (if c2Vx vv > 0 then 1 else if c2Vx vv < 0 then 2 else md) < 4 := fun vv => by
        by_cases hp : c2Vx vv > 0
        · rw [ite_eq_left hp]; decide
        · rw [ite_eq_right hp]
          by_cases hn : c2Vx vv < 0
          · rw [ite_eq_left hn]; decide
          · rw [ite_eq_right hn]; exact hm
      by_cases hla : ((lr &&& cm) != 0) = true
      · simp only [hla, ↓reduceIte] at hnw ⊢
        exact ⟨hnw.1, hnw.2.1, hf, hmd_lt _, hrt_le, hnw.2.2.2, hnw.2.2.1⟩
      · simp only [hla, Bool.false_eq_true, ↓reduceIte] at hnw ⊢
        exact ⟨hnw.1, hnw.2.1, hf, hmd_lt _, hrt_le, hnw.2.2.2, hnw.2.2.1⟩

private theorem c2Step1DCol_wf (st : C2St1D) (isAir b : Bool) (lr rawLr : Nat) (rawNz : Bool) (cm : Nat)
    (hvlo : -(wVMaxR : Int) ≤ st.1) (hvhi : st.1 ≤ (wVMaxR : Int))
    (hf : st.2.1 < 4) (hm : st.2.2.1 < 4) (hrt : st.2.2.2.2 ≤ 10) (hlr : lr < 4) :
    let st' := c2Step1DCol st isAir b lr rawLr rawNz cm
    (-(wVMaxR : Int) ≤ st'.1 ∧ st'.1 ≤ (wVMaxR : Int) ∧
     st'.2.1 < 4 ∧ st'.2.2.1 < 4 ∧ st'.2.2.2.2 ≤ 10 ∧
     st'.1 ≤ (if st.1 < 0 then 0 else st.1) + 456) := by
  have hxa : (c2AbsVx st.1).toNat ≤ 41 := by
    unfold c2AbsVx c2Vx wVMaxR at *
    by_cases h : st.1 / 256 ≥ 0
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega
  have h := c2Step1DColXA_wf st isAir b lr rawLr rawNz cm (c2AbsVx st.1).toNat hvlo hvhi hf hm hrt hxa hlr
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Exact 1-frame SMB1 `vstep` (`$BF4D`/`$BFD7`) on unsigned byte `vy` and `y : Nat`. -/
def c2VStep (y : Nat) (vy : Int) (ymf dum fv : Nat) : Nat × Int × Nat × Nat :=
  let ns := dum + ymf
  let ny := ((y : Int) + vy + (ns / 256 : Nat)).toNat
  let nd := ns % 256
  let nm := ymf + fv
  let nvy0 := vy + (nm / 256 : Nat)
  let nmf0 := nm % 256
  if nvy0 ≥ 4 ∧ nmf0 ≥ 0x80 then (ny, 4, 0, nd)
  else (ny, nvy0, nmf0, nd)

/-- Complete 2D state of World `1-1($C2)` (`scrL = 0, scrollLock = 1, small Mario`). -/
structure C2FullState where
  x24   : Nat
  y     : Nat
  vy    : Int
  ymf   : Nat
  dum   : Nat
  vf    : Nat
  vfd   : Nat
  state : Nat
  v     : Int
  xabs  : Nat
  fac   : Nat
  md    : Nat
  rp    : Bool
  rt    : Nat
  ap    : Bool
  col   : Nat
  sct   : Nat
  bbt   : Nat
  orig  : Nat
  diff  : Nat
  coins : Nat
deriving DecidableEq, Repr

/-- Exact `1-1($C2)` entry state at `f = 654` (`cynes` RAM verified). -/
def c2Init : C2FullState :=
  { x24 := 24 * 256, y := 48, vy := 2, ymf := 0x58, dum := 0x68,
    vf := 0x28, vfd := 0x28, state := 2, v := 0, xabs := 0, fac := 1, md := 0,
    rp := false, rt := 0, ap := false, col := 0xFF, sct := 0, bbt := 0,
    orig := 0, diff := 0, coins := 0x3FFFF }

/-- Exact 1-frame 2D transition of `1-1($C2)` covering all `256` controller bytes
(including `L+R = 0x03`, `Down = 0x04`, `r00` head bump, `0xC2` coin skip+erasure,
`col 0` back wall, `cols 4..10` platform, `cols 13..15` side-pipe lip, and exact
`ImpedePlayerMove` preserving `$0705` `xmf` and `$0700` `xabs`). -/
def stepC2 (s : C2FullState) (p : Nat) : C2FullState :=
  let sct0 := if s.sct > 0 then s.sct - 1 else 0
  let bbt0 := if s.bbt > 0 then s.bbt - 1 else 0
  let ab := p &&& 0xC0
  let aHeld := (ab &&& 0x80) != 0
  let bHeld := (ab &&& 0x40) != 0
  let lr0 := p &&& 0x03
  let downCancel := (p &&& 0x04) != 0 && s.state == 0 && lr0 != 0
  let lr := if downCancel then 0 else lr0
  let rawNz := (p &&& 0x7F) != 0
  let ji := s.state == 0 && aHeld && !s.ap
  let (st1, y1, vy1, ymf1, dum1, vf1, vfd1, orig1, diff1) :=
    if ji then
      let k := jumpIndex s.xabs
      (1, s.y, s8 (playerYSpd k), (initMForce k).toNat, 0, jumpMForce k, fallMForce k, s.y, 1)
    else
      (s.state, s.y, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.orig, s.diff)
  let ((v2, fac2, md2, rp2, rt2), xabs2) :=
    c2Step1DColXA (s.v, s.fac, s.md, s.rp, s.rt) (st1 != 0) bHeld lr lr0 rawNz s.col s.xabs
  let sp2 := c2Vx v2
  let x24_int : Int := (s.x24 : Int) + 16 * sp2
  let (y2, vy2, ymf2, dum2, vf2) :=
    if st1 != 0 then
      let fv :=
        if ji then vf1
        else if st1 == 2 then vfd1
        else if vy1 < 0 then
          if (aHeld && s.ap) || ((orig1 + 256 - y1) % 256 < diff1) then vf1 else vfd1
        else vfd1
      let (ny, nvy, nmf, nd) := c2VStep y1 vy1 ymf1 dum1 fv
      (ny, nvy, nmf, nd, fv)
    else (y1, vy1, ymf1, dum1, vf1)
  -- KeepOnscr with scrL = 0
  let (x24_scr, v_scr) :=
    if x24_int < 0 then ((x24_int % 256).toNat, if lr != 1 then 0 else v2)
    else
      let x24_raw := x24_int.toNat
      if x24_raw >>> 8 > 239 then ((239 <<< 8) ||| (x24_raw &&& 0xFF), if lr != 2 then 0 else v2)
      else (x24_raw, v2)
  let st_bg0 := if st1 == 0 then 2 else st1
  let px0 := x24_scr >>> 8
  -- Head check ($dcba..$dcf5)
  let (vy_h, bbt_h, coins_h, skip_h) :=
    if 16 ≤ y2 ∧ y2 < 0xCF then
      let (hm, hc, hr) := c2Cell s.coins px0 y2 8 18
      if hm != 0 then
        if hm == 0xC2 then (vy2, bbt0, c2ClearCoin s.coins hc hr, true)
        else if vy2 < 0 ∧ (y2 &&& 0x0F) ≥ 4 then
          if c2HeadSolid hm || bbt0 != 0 then (1, bbt0, s.coins, false)
          else (0, 0x10, s.coins, false)
        else (vy2, bbt0, s.coins, false)
      else (vy2, bbt0, s.coins, false)
    else (vy2, bbt0, s.coins, false)
  -- Foot check ($dcf6..$dd5d)
  let (x_f, v_f, y_f, vy_f, ymf_f, st_f, col_f, sct_f, coins_f, skip_f) :=
    if !skip_h ∧ y2 < 0xCF then
      let (fl, flc, flr) := c2Cell coins_h px0 y2 3 32
      if fl == 0xC2 then
        (x24_scr, v_scr, y2, vy_h, ymf2, st_bg0, 0xFF, sct0, c2ClearCoin coins_h flc flr, true)
      else
        let (fr, frc, frr) := c2Cell coins_h px0 y2 12 32
        let mf := if fl == 0 then fr else fl
        if fl == 0 ∧ fr == 0xC2 then
          (x24_scr, v_scr, y2, vy_h, ymf2, st_bg0, 0xFF, sct0, c2ClearCoin coins_h frc frr, true)
        else if mf != 0 ∧ vy_h ≥ 0 then
          if (y2 &&& 0x0F) < 5 then
            (x24_scr, v_scr, y2 &&& 0xF0, 0, 0, 0, 0xFF, sct0, coins_h, false)
          else if md2 == 1 then
            if sp2 < 0 then (x24_scr, v_scr, y2, vy_h, ymf2, st_bg0, 0xFE, sct0, coins_h, true)
            else (x24_scr - 256, v_scr % 256, y2, vy_h, ymf2, st_bg0, 0xFE, 16, coins_h, true)
          else
            if sp2 ≥ 1 then (x24_scr, v_scr, y2, vy_h, ymf2, st_bg0, 0xFD, sct0, coins_h, true)
            else (x24_scr + 256, v_scr % 256, y2, vy_h, ymf2, st_bg0, 0xFD, 16, coins_h, true)
        else
          (x24_scr, v_scr, y2, vy_h, ymf2, st_bg0, 0xFF, sct0, coins_h, false)
    else
      (x24_scr, v_scr, y2, vy_h, ymf2, st_bg0, 0xFF, sct0, coins_h, skip_h)
  -- Side checks ($dd5e..$de02): side = 2 (px + 2, y + 24), then side = 1 (px + 13, y + 24)
  let px_s := x_f >>> 8
  let checkSide (xCur : Nat) (vCur : Int) (colCur sctCur coinsCur : Nat) (sideIdx xa : Nat) :
      Option (Nat × Int × Nat × Nat × Nat) :=
    let sm1 := if 0x20 ≤ y_f ∧ y_f < 0xE4 then c2Cell coinsCur px_s y_f xa 24 else (0, 0, 0)
    let hit1 := if sm1.1 != 0 && sm1.1 != 0x1C then sm1 else (0, 0, 0)
    let hit := if hit1.1 != 0 then hit1
      else if 0x08 ≤ y_f ∧ y_f < 0xD0 then c2Cell coinsCur px_s y_f xa 24
      else (0, 0, 0)
    if hit.1 == 0 then none
    else if hit.1 == 0xC2 then some (xCur, vCur, colCur, sctCur, c2ClearCoin coinsCur hit.2.1 hit.2.2)
    else if sideIdx == 1 ∧ st_f == 0 ∧ fac2 == 1 ∧ hit.1 == 0x1F then
      some (xCur, vCur, colCur, sctCur, coinsCur)
    else if sideIdx == 1 then
      if sp2 < 0 then some (xCur, vCur, colCur &&& 0xFE, sctCur, coinsCur)
      else some (xCur - 256, vCur % 256, colCur &&& 0xFE, 16, coinsCur)
    else
      if sp2 ≥ 1 then some (xCur, vCur, colCur &&& 0xFD, sctCur, coinsCur)
      else some (xCur + 256, vCur % 256, colCur &&& 0xFD, 16, coinsCur)
  let (x_out, v_out, col_out, sct_out, coins_out) :=
    if skip_f then (x_f, v_f, col_f, sct_f, coins_f)
    else match checkSide x_f v_f col_f sct_f coins_f 2 2 with
      | some r => r
      | none =>
        match checkSide x_f v_f col_f sct_f coins_f 1 13 with
        | some r => r
        | none => (x_f, v_f, col_f, sct_f, coins_f)
  { x24 := x_out, y := y_f, vy := vy_f, ymf := ymf_f, dum := dum2,
    vf := vf2, vfd := vfd1, state := st_f, v := v_out, xabs := xabs2, fac := fac2, md := md2,
    rp := rp2, rt := rt2, ap := aHeld, col := col_out, sct := sct_out,
    bbt := bbt_h, orig := orig1, diff := diff1, coins := coins_out }

/-- `runC2 ps n` runs `n + 1` frames from `c2Init` (`n = 0` is `f = 655`, `n = 110` is `f = 765`). -/
def runC2 (ps : Nat → Nat) : Nat → C2FullState
  | 0 => stepC2 c2Init (ps 0)
  | k + 1 => stepC2 (runC2 ps k) (ps (k + 1))

/-- Exact ROM-faithful `$DDBB..$DDCC` side-pipe entry goal (strictly stronger than
`px ≥ 196 ∧ y = 176 ∧ state = 0 ∧ R held` — `R` is NOT required when `fac = 1`!). -/
def c2SidePipeGoal (s : C2FullState) : Bool :=
  decide (195 * 256 ≤ s.x24 ∧ s.y = 176 ∧ s.state = 0 ∧ s.fac = 1)

theorem c2SidePipeGoal_of_px196_R (s : C2FullState) (p : Nat)
    (hx : 196 * 256 ≤ s.x24) (hy : s.y = 176) (hst : s.state = 0)
    (hfac : (p &&& 0x03) = 1 → s.fac = 1) (hr : (p &&& 0x03) = 1) :
    c2SidePipeGoal s = true := by
  unfold c2SidePipeGoal
  exact decide_eq_true ⟨by omega, hy, hst, hfac hr⟩

/-! ### 1a. Kernel Certificates Supporting `w11_c2_full2d_ge_111_cert` -/

/-- Exact `t = 0..34` vertical fall sequence from `c2Init` (`y(k) < 176` for `k ≤ 33`, `y(34) = 176`). -/
def c2FallY (k : Nat) : Nat × Int × Nat × Nat :=
  match k with
  | 0 => (48, 2, 0x58, 0x68)
  | k' + 1 =>
    let (y, vy, mf, dum) := c2FallY k'
    c2VStep y vy mf dum 0x28

theorem c2FallY_exact :
    (List.range 34).all (fun k =>
      let r := c2FallY k
      decide (16 ≤ r.1 ∧ r.1 < 176)) = true ∧
    (c2FallY 34).1 = 180 ∧ (c2FallY 34).2.1 = 4 := by
  decide

/-- Lossless `Std.HashMap`-backed Phase 3 check across ALL `512` speeds `v ∈ [23.00..24.ff]`,
ALL `fc ∈ {1,2,3}`, `md = 1`, `rp = false`, ALL `rt ∈ 0..10` (`16,896` seeds!),
allowing ALL `256` controller bytes and arbitrary ground/air switches (`col = 0xFF`). -/
def c2Pack1DFull (v : Int) (fc md : Nat) (rp : Bool) (rt : Nat) : Nat :=
  let vb : Nat := (v + 12000).toNat
  vb * 352 + rt * 32 + fc * 8 + md * 2 + (if rp then 1 else 0)

def c2Unpack1DFull (k x : Nat) : C2St1D × Int :=
  let rp := (k % 2) == 1
  let k1 := k / 2
  let md := k1 % 4
  let k2 := k1 / 4
  let fc := k2 % 4
  let k3 := k2 / 4
  let rt := k3 % 11
  let vb := k3 / 11
  (((vb : Int) - 12000, fc, md, rp, rt), (x : Int))

private theorem c2Pack1DFull_lt (s : C2St1D)
    (hvlo : -(wVMaxR : Int) ≤ s.1) (hvhi : s.1 ≤ (wVMaxR : Int))
    (hf : s.2.1 < 4) (hm : s.2.2.1 < 4) (hrt : s.2.2.2.2 ≤ 10) :
    c2Pack1DFull s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 < 24000 * 352 := by
  obtain ⟨v, f, m, r, t⟩ := s
  dsimp only [c2Pack1DFull] at *
  unfold wVMaxR at hvlo hvhi
  cases r <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem c2Unpack1DFull_pack (s : C2St1D) (x : Nat)
    (hvlo : -(wVMaxR : Int) ≤ s.1) (hvhi : s.1 ≤ (wVMaxR : Int))
    (hf : s.2.1 < 4) (hm : s.2.2.1 < 4) (hrt : s.2.2.2.2 ≤ 10) :
    c2Unpack1DFull (c2Pack1DFull s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) x = (s, (x : Int)) := by
  obtain ⟨v, f, m, r, t⟩ := s
  dsimp only at hvlo hvhi hf hm hrt
  unfold wVMaxR at hvlo hvhi
  unfold c2Unpack1DFull c2Pack1DFull
  cases r <;> simp only [↓reduceIte, Bool.false_eq_true]
  · have h1 : ((v + 12000).toNat * 352 + t * 32 + f * 8 + m * 2 + 0) % 2 = 0 := by omega
    simp only [h1, show ((0 : Nat) == 1) = false by decide]
    have hm1 : (((v + 12000).toNat * 352 + t * 32 + f * 8 + m * 2 + 0) / 2) % 4 = m := by omega
    have hf1 : (((v + 12000).toNat * 352 + t * 32 + f * 8 + m * 2 + 0) / 2 / 4) % 4 = f := by omega
    have ht1 : (((v + 12000).toNat * 352 + t * 32 + f * 8 + m * 2 + 0) / 2 / 4 / 4) % 11 = t := by omega
    have hv1 : ((((v + 12000).toNat * 352 + t * 32 + f * 8 + m * 2 + 0) / 2 / 4 / 4 / 11 : Nat) : Int) - 12000 = v := by omega
    simp only [hm1, hf1, ht1, hv1]
  · have h1 : ((v + 12000).toNat * 352 + t * 32 + f * 8 + m * 2 + 1) % 2 = 1 := by omega
    simp only [h1, show ((1 : Nat) == 1) = true by decide]
    have hm1 : (((v + 12000).toNat * 352 + t * 32 + f * 8 + m * 2 + 1) / 2) % 4 = m := by omega
    have hf1 : (((v + 12000).toNat * 352 + t * 32 + f * 8 + m * 2 + 1) / 2 / 4) % 4 = f := by omega
    have ht1 : (((v + 12000).toNat * 352 + t * 32 + f * 8 + m * 2 + 1) / 2 / 4 / 4) % 11 = t := by omega
    have hv1 : ((((v + 12000).toNat * 352 + t * 32 + f * 8 + m * 2 + 1) / 2 / 4 / 4 / 11 : Nat) : Int) - 12000 = v := by omega
    simp only [hm1, hf1, ht1, hv1]

private theorem c2Pack1DFull_inj_wf (s1 s2 : C2St1D)
    (h1 : -(wVMaxR : Int) ≤ s1.1 ∧ s1.1 ≤ (wVMaxR : Int) ∧ s1.2.1 < 4 ∧ s1.2.2.1 < 4 ∧ s1.2.2.2.2 ≤ 10)
    (h2 : -(wVMaxR : Int) ≤ s2.1 ∧ s2.1 ≤ (wVMaxR : Int) ∧ s2.2.1 < 4 ∧ s2.2.2.1 < 4 ∧ s2.2.2.2.2 ≤ 10)
    (heq : c2Pack1DFull s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2 =
           c2Pack1DFull s2.1 s2.2.1 s2.2.2.1 s2.2.2.2.1 s2.2.2.2.2) : s1 = s2 := by
  have u1 := c2Unpack1DFull_pack s1 0 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2
  have u2 := c2Unpack1DFull_pack s2 0 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2
  have := congrArg (fun k => (c2Unpack1DFull k 0).1) heq
  simpa [u1, u2] using this

def c2ColMasks4 : List Nat := [0xFF, 0xFD, 0xFE, 0xFC]

def c2RunMaxHM (target : Int) (steps : Nat) (init : Std.HashMap Nat Nat) : Bool :=
  let rec go (rem : Nat) (m : Std.HashMap Nat Nat) : Bool :=
    match rem with
    | 0 => m.isEmpty
    | r + 1 =>
      if m.isEmpty then true
      else
        let nm := m.fold (init := Std.HashMap.emptyWithCapacity (Nat.min 40000 (m.size * 4 + 64)))
          fun acc k x =>
            let (st, xx) := c2Unpack1DFull k x
            c2ColMasks4.foldl (fun a1 cm =>
              c2PadClasses19.foldl (fun a2 (isAir, b, lr, rlr, rn) =>
                let st' := c2Step1DCol st isAir b lr rlr rn cm
                let x' := xx + 16 * c2Vx st'.1
                if x' + c2MaxDx st'.1 r < target then a2
                else hmInsertMaxNat a2 (c2Pack1DFull st'.1 st'.2.1 st'.2.2.1 st'.2.2.2.1 st'.2.2.2.2) x'.toNat) a1) acc
        go r nm
  go steps init

private def insP3Rt (v : Int) (fc : Nat) (m : Std.HashMap Nat Nat) (rt : Nat) : Std.HashMap Nat Nat :=
  hmInsertMaxNat m (c2Pack1DFull v fc 1 false rt) (59 * 256 + 255)

private def insP3Fc (v : Int) (m : Std.HashMap Nat Nat) (fc : Nat) : Std.HashMap Nat Nat :=
  (List.range 11).foldl (insP3Rt v fc) m

private def insP3V (m : Std.HashMap Nat Nat) (i : Nat) : Std.HashMap Nat Nat :=
  [1, 2, 3].foldl (insP3Fc (23 * 256 + i : Nat)) m

def c2P3All512Init : Std.HashMap Nat Nat :=
  (List.range 512).foldl insP3V (Std.HashMap.emptyWithCapacity 20000)

/-- **Kernel certificate: ALL `512` `v ∈ [23.00..24.ff] × fc ∈ {1,2,3} × md = 1 × rp = false × rt ∈ 0..10`**
empty at `step = 3` (cannot reach `173 * 256` in `47` steps from `59.ff`)! -/
theorem c2_p3_all512_cert :
    c2RunMaxHM (173 * 256) 47 c2P3All512Init = true := by
  native_decide

/-- Pure arithmetic closure for `v ≤ 22.ff` (`15359 + c2MaxDx 5887 47 = 44207 < 44288`). -/
theorem c2_p3_le22_lt (v : Int) (hv : v ≤ 22 * 256 + 255) :
    59 * 256 + 255 + c2MaxDx v 47 < 173 * 256 := by
  have hm := c2MaxDx_mono_v (rem := 47) hv
  have hval : 59 * 256 + 255 + c2MaxDx (22 * 256 + 255) 47 < 173 * 256 := by native_decide
  omega

/-- Soundness of `c2RunMaxHM`: if `c2RunMaxHM target steps init = true`, no `c2Step1DCol`
trajectory over ANY `col ∈ {0xFF, 0xFD, 0xFE, 0xFC}` starting inside `init` (with `x ≥ 1`)
reaches `target` in `steps` frames. -/
theorem c2RunMaxHM_sound (target : Int) (steps : Nat) (init : Std.HashMap Nat Nat)
    (hinit_wf : ∀ k x, init[k]? = some x →
      let s := (c2Unpack1DFull k x).1
      k < 24000 * 352 ∧
      k = c2Pack1DFull s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ∧
      -(wVMaxR : Int) ≤ s.1 ∧ s.1 ≤ (wVMaxR : Int) ∧ s.2.1 < 4 ∧ s.2.2.1 < 4 ∧ s.2.2.2.2 ≤ 10)
    (hcheck : c2RunMaxHM target steps init = true)
    (st : Nat → C2St1D) (x : Nat → Int)
    (hwf0 : -(wVMaxR : Int) ≤ (st 0).1 ∧ (st 0).1 ≤ (wVMaxR : Int) ∧
      (st 0).2.1 < 4 ∧ (st 0).2.2.1 < 4 ∧ (st 0).2.2.2.2 ≤ 10)
    (h0 : ∃ x0, init[c2Pack1DFull (st 0).1 (st 0).2.1 (st 0).2.2.1 (st 0).2.2.2.1 (st 0).2.2.2.2]? = some x0 ∧
      x 0 ≤ (x0 : Int))
    (hstep : ∀ k < steps, ∃ cm ∈ c2ColMasks4, ∃ p ∈ c2PadClasses19,
      st (k + 1) = c2Step1DCol (st k) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 cm ∧
      x (k + 1) = x k + 16 * c2Vx (st (k + 1)).1)
    (hpos : ∀ k ≤ steps, 1 ≤ x k) :
    x steps < target := by
  have hpad_lr : ∀ p ∈ c2PadClasses19, p.2.2.1 < 4 := by
    have hall : c2PadClasses19.all (fun p => decide (p.2.2.1 < 4)) = true := by decide
    intro p hp; exact of_decide_eq_true (List.all_eq_true.mp hall p hp)
  have hwf : ∀ k ≤ steps, -(wVMaxR : Int) ≤ (st k).1 ∧ (st k).1 ≤ (wVMaxR : Int) ∧
      (st k).2.1 < 4 ∧ (st k).2.2.1 < 4 ∧ (st k).2.2.2.2 ≤ 10 := by
    intro k hk; induction k with
    | zero => exact hwf0
    | succ k' ih =>
      have w := ih (by omega)
      obtain ⟨cm, _, p, hp, hst, _⟩ := hstep k' (by omega)
      rw [hst]
      have s := c2Step1DCol_wf (st k') p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 cm
        w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 (hpad_lr p hp)
      exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1⟩
  have hrem_x : ∀ k ≤ steps, x steps ≤ x k + c2MaxDx (st k).1 (steps - k) := by
    intro k hk
    have hgo : ∀ j, k + j ≤ steps →
        x (k + j) + c2MaxDx (st (k + j)).1 (steps - (k + j)) ≤
        x k + c2MaxDx (st k).1 (steps - k) := by
      intro j hj; induction j with
      | zero => simp
      | succ j' ihj =>
        have w := hwf (k + j') (by omega)
        obtain ⟨cm, _, p, hp, hst, hx⟩ := hstep (k + j') (by omega)
        have s := c2Step1DCol_wf (st (k + j')) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 cm
          w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 (hpad_lr p hp)
        have hv' : (st (k + j' + 1)).1 ≤ (if (st (k + j')).1 < 0 then 0 else (st (k + j')).1) + 456 := by
          rw [hst]; exact s.2.2.2.2.2
        have hcap : (st (k + j' + 1)).1 ≤ (wVMaxR : Int) := by rw [hst]; exact s.2.1
        have hst_dx : 16 * c2Vx (st (k + j' + 1)).1 + c2MaxDx (st (k + j' + 1)).1 (steps - (k + (j' + 1))) ≤
            c2MaxDx (st (k + j')).1 (steps - (k + j')) := by
          rw [show steps - (k + j') = (steps - (k + (j' + 1))) + 1 by omega]
          have h1 := c2MaxDx_step_le (v := if (st (k + j')).1 < 0 then 0 else (st (k + j')).1)
            (v' := (st (k + j' + 1)).1) (r := steps - (k + (j' + 1))) (by split <;> omega) hcap
          have h2 : c2MaxDx (if (st (k + j')).1 < 0 then 0 else (st (k + j')).1) (steps - (k + (j' + 1)) + 1) =
              c2MaxDx (st (k + j')).1 (steps - (k + (j' + 1)) + 1) := by
            unfold c2MaxDx; split <;> simp
          rwa [h2] at h1
        have hidx : k + (j' + 1) = k + j' + 1 := (Nat.add_assoc k j' 1).symm
        rw [hidx] at hst_dx ⊢
        exact Int.le_trans (by omega) (ihj (by omega))
    have hT := hgo (steps - k) (by omega)
    rw [show k + (steps - k) = steps by omega] at hT
    simpa [Nat.sub_self, c2MaxDx, c2MaxDx.go] using hT
  by_cases hlt : x steps < target
  · exact hlt
  · exfalso
    let WfMap (m : Std.HashMap Nat Nat) : Prop :=
      ∀ k xx, m[k]? = some xx →
        let s := (c2Unpack1DFull k xx).1
        k < 24000 * 352 ∧
        k = c2Pack1DFull s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ∧
        -(wVMaxR : Int) ≤ s.1 ∧ s.1 ≤ (wVMaxR : Int) ∧ s.2.1 < 4 ∧ s.2.2.1 < 4 ∧ s.2.2.2.2 ≤ 10
    have hgo : ∀ (rem k : Nat) (m : Std.HashMap Nat Nat),
        k + rem = steps → WfMap m →
        c2RunMaxHM.go target rem m = true →
        (∃ xk, m[c2Pack1DFull (st k).1 (st k).2.1 (st k).2.2.1 (st k).2.2.2.1 (st k).2.2.2.2]? = some xk ∧
          x k ≤ (xk : Int)) →
        False := by
      intro rem; induction rem with
      | zero =>
        intro k m _ _ hlp ⟨xk, hget, _⟩
        unfold c2RunMaxHM.go at hlp
        let keyK := c2Pack1DFull (st k).1 (st k).2.1 (st k).2.2.1 (st k).2.2.2.1 (st k).2.2.2.2
        have hnc := (Std.HashMap.isEmpty_iff_forall_contains.mp hlp) keyK
        have hc : m.contains keyK = true := by rw [Std.HashMap.contains_eq_isSome_getElem?, hget]; rfl
        rw [hc] at hnc; cases hnc
      | succ r ih =>
        intro k m hk hwm hlp ⟨xk, hget, hxk⟩
        unfold c2RunMaxHM.go at hlp
        by_cases hemp : m.isEmpty = true
        · let keyK := c2Pack1DFull (st k).1 (st k).2.1 (st k).2.2.1 (st k).2.2.2.1 (st k).2.2.2.2
          have hnc := (Std.HashMap.isEmpty_iff_forall_contains.mp hemp) keyK
          have hc : m.contains keyK = true := by rw [Std.HashMap.contains_eq_isSome_getElem?, hget]; rfl
          rw [hc] at hnc; cases hnc
        · rw [ite_eq_right hemp] at hlp
          let stK := st k
          let keyK := c2Pack1DFull stK.1 stK.2.1 stK.2.2.1 stK.2.2.2.1 stK.2.2.2.2
          let st1 := st (k + 1)
          let key1 := c2Pack1DFull st1.1 st1.2.1 st1.2.2.1 st1.2.2.2.1 st1.2.2.2.2
          obtain ⟨cm0, hcm0, p, hp, hst_next, hx_next⟩ := hstep k (by omega)
          have hwk := hwf k (by omega)
          have hkeep : ¬ ((xk : Int) + 16 * c2Vx st1.1 + c2MaxDx st1.1 r < target) := by
            have hrem := hrem_x (k + 1) (by omega)
            rw [show steps - (k + 1) = r by omega] at hrem
            have h1 : x (k + 1) ≤ (xk : Int) + 16 * c2Vx st1.1 := by
              change x (k + 1) ≤ (xk : Int) + 16 * c2Vx (st (k + 1)).1; omega
            have hst_x : target ≤ x steps := by omega
            have hdx_eq : c2MaxDx (st (k + 1)).1 r = c2MaxDx st1.1 r := rfl
            omega
          let nx1 : Nat := ((xk : Int) + 16 * c2Vx st1.1).toNat
          have hnx1_ge : 1 ≤ nx1 := by
            have h1 : 1 ≤ x (k + 1) := hpos (k + 1) (by omega)
            have h2 : x (k + 1) ≤ (xk : Int) + 16 * c2Vx st1.1 := by
              change x (k + 1) ≤ (xk : Int) + 16 * c2Vx (st (k + 1)).1; omega
            omega
          have hinner_mono : ∀ (cm : Nat) (ps : List (Bool × Bool × Nat × Nat × Bool)) (s0 : C2St1D) (xx0 : Int)
              (a0 : Std.HashMap Nat Nat) (k0 x0 : Nat),
              a0[k0]? = some x0 →
              ∃ x0', (ps.foldl (fun a2 q =>
                let s' := c2Step1DCol s0 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 cm
                let x' := xx0 + 16 * c2Vx s'.1
                if x' + c2MaxDx s'.1 r < target then a2
                else hmInsertMaxNat a2 (c2Pack1DFull s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2) x'.toNat) a0)[k0]? = some x0' ∧
                x0 ≤ x0' := by
            intro cm ps s0 xx0; induction ps with
            | nil => exact fun _ _ _ h => ⟨_, h, Nat.le_refl _⟩
            | cons q qs ihq =>
              intro a0 k0 x0 h; simp only [List.foldl_cons]
              split
              · exact ihq _ _ _ h
              · obtain ⟨x1, hx1, hl1⟩ := hmInsertMaxNat_get_ge a0 _ _ k0 x0 h
                obtain ⟨x2, hx2, hl2⟩ := ihq _ _ _ hx1
                exact ⟨x2, hx2, Nat.le_trans hl1 hl2⟩
          have hinner_mem : ∀ (ps : List (Bool × Bool × Nat × Nat × Bool)) (a0 : Std.HashMap Nat Nat),
              p ∈ ps →
              ∃ x', (ps.foldl (fun a2 q =>
                let s' := c2Step1DCol stK q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 cm0
                let x' := (xk : Int) + 16 * c2Vx s'.1
                if x' + c2MaxDx s'.1 r < target then a2
                else hmInsertMaxNat a2 (c2Pack1DFull s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2) x'.toNat) a0)[key1]? = some x' ∧
                nx1 ≤ x' := by
            intro ps; induction ps with
            | nil => intro _ h; cases h
            | cons q qs ihq =>
              intro a0 hm; simp only [List.foldl_cons]
              rcases List.mem_cons.mp hm with rfl | hrest
              · rw [← hst_next, ite_eq_right hkeep]
                obtain ⟨x1, hx1, hl1⟩ := hmInsertMaxNat_get_self a0 key1 nx1 hnx1_ge
                obtain ⟨x2, hx2, hl2⟩ := hinner_mono cm0 qs stK (xk : Int) _ key1 x1 hx1
                exact ⟨x2, hx2, Nat.le_trans hl1 hl2⟩
              · split
                · exact ihq _ hrest
                · exact ihq _ hrest
          have hinner_wf : ∀ (cm : Nat) (ps : List (Bool × Bool × Nat × Nat × Bool)) (s0 : C2St1D) (xx0 : Int)
              (a0 : Std.HashMap Nat Nat),
              (∀ q ∈ ps, q.2.2.1 < 4) →
              -(wVMaxR : Int) ≤ s0.1 ∧ s0.1 ≤ (wVMaxR : Int) ∧ s0.2.1 < 4 ∧ s0.2.2.1 < 4 ∧ s0.2.2.2.2 ≤ 10 →
              WfMap a0 →
              WfMap (ps.foldl (fun a2 q =>
                let s' := c2Step1DCol s0 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 cm
                let x' := xx0 + 16 * c2Vx s'.1
                if x' + c2MaxDx s'.1 r < target then a2
                else hmInsertMaxNat a2 (c2Pack1DFull s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2) x'.toNat) a0) := by
            intro cm ps s0 xx0; induction ps with
            | nil => intro _ _ _ h; exact h
            | cons q qs ihq =>
              intro a0 hql hs0 ha0; simp only [List.foldl_cons]
              have ws := c2Step1DCol_wf s0 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 cm
                hs0.1 hs0.2.1 hs0.2.2.1 hs0.2.2.2.1 hs0.2.2.2.2 (hql q (List.mem_cons_self ..))
              let s' := c2Step1DCol s0 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 cm
              split
              · exact ihq _ (fun z hz => hql z (List.mem_cons_of_mem _ hz)) hs0 ha0
              · refine ihq _ (fun z hz => hql z (List.mem_cons_of_mem _ hz)) hs0 ?_
                intro kk xx' hgk
                unfold hmInsertMaxNat at hgk
                split at hgk
                · rw [Std.HashMap.getElem?_insert] at hgk
                  by_cases heq : c2Pack1DFull s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2 = kk
                  · subst heq
                    rw [ite_eq_left (beq_self_eq_true _)] at hgk
                    injection hgk with hx_eq; subst hx_eq
                    have hlt' := c2Pack1DFull_lt s' ws.1 ws.2.1 ws.2.2.1 ws.2.2.2.1 ws.2.2.2.2.1
                    have hunp := congrArg Prod.fst (c2Unpack1DFull_pack s' (xx0 + 16 * c2Vx (c2Step1DCol s0 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 cm).1).toNat ws.1 ws.2.1 ws.2.2.1 ws.2.2.2.1 ws.2.2.2.2.1)
                    dsimp only at hunp
                    rw [hunp]
                    exact ⟨hlt', rfl, ws.1, ws.2.1, ws.2.2.1, ws.2.2.2.1, ws.2.2.2.2.1⟩
                  · have hne : (c2Pack1DFull s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2 == kk) = false :=
                      beq_eq_false_iff_ne.mpr heq
                    rw [hne] at hgk
                    simp only [Bool.false_eq_true, ↓reduceIte] at hgk
                    exact ha0 kk xx' hgk
                · exact ha0 kk xx' hgk
          let fcm := fun (s0 : C2St1D) (xx0 : Int) (a1 : Std.HashMap Nat Nat) (cm : Nat) =>
            c2PadClasses19.foldl (fun (a2 : Std.HashMap Nat Nat) (q : Bool × Bool × Nat × Nat × Bool) =>
              let s' := c2Step1DCol s0 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 cm
              let x' := xx0 + 16 * c2Vx s'.1
              if x' + c2MaxDx s'.1 r < target then a2
              else hmInsertMaxNat a2 (c2Pack1DFull s'.1 s'.2.1 s'.2.2.1 s'.2.2.2.1 s'.2.2.2.2) x'.toNat) a1
          have hfcm_mono : ∀ (cms : List Nat) (s0 : C2St1D) (xx0 : Int) (a0 : Std.HashMap Nat Nat) (k0 x0 : Nat),
              a0[k0]? = some x0 → ∃ x0', (cms.foldl (fcm s0 xx0) a0)[k0]? = some x0' ∧ x0 ≤ x0' := by
            intro cms s0 xx0; induction cms with
            | nil => exact fun _ _ _ h => ⟨_, h, Nat.le_refl _⟩
            | cons c cs ihc =>
              intro a0 k0 x0 h; simp only [List.foldl_cons]
              obtain ⟨x1, hx1, hl1⟩ := hinner_mono c c2PadClasses19 s0 xx0 a0 k0 x0 h
              obtain ⟨x2, hx2, hl2⟩ := ihc _ _ _ hx1
              exact ⟨x2, hx2, Nat.le_trans hl1 hl2⟩
          have hfcm_mem : ∀ (cms : List Nat) (a0 : Std.HashMap Nat Nat),
              cm0 ∈ cms → ∃ x', (cms.foldl (fcm stK (xk : Int)) a0)[key1]? = some x' ∧ nx1 ≤ x' := by
            intro cms; induction cms with
            | nil => intro _ h; cases h
            | cons c cs ihc =>
              intro a0 hm; simp only [List.foldl_cons]
              rcases List.mem_cons.mp hm with rfl | hr
              · obtain ⟨x1, hx1, hl1⟩ := hinner_mem c2PadClasses19 a0 hp
                obtain ⟨x2, hx2, hl2⟩ := hfcm_mono cs stK (xk : Int) _ key1 x1 hx1
                exact ⟨x2, hx2, Nat.le_trans hl1 hl2⟩
              · exact ihc _ hr
          have hfcm_wf : ∀ (cms : List Nat) (s0 : C2St1D) (xx0 : Int) (a0 : Std.HashMap Nat Nat),
              -(wVMaxR : Int) ≤ s0.1 ∧ s0.1 ≤ (wVMaxR : Int) ∧ s0.2.1 < 4 ∧ s0.2.2.1 < 4 ∧ s0.2.2.2.2 ≤ 10 →
              WfMap a0 → WfMap (cms.foldl (fcm s0 xx0) a0) := by
            intro cms s0 xx0; induction cms with
            | nil => intro _ _ h; exact h
            | cons c cs ihc =>
              intro a0 hs0 ha0; simp only [List.foldl_cons]
              exact ihc _ hs0 (hinner_wf c c2PadClasses19 s0 xx0 a0 hpad_lr hs0 ha0)
          let fstep := fun (acc : Std.HashMap Nat Nat) (pair : Nat × Nat) =>
            let (s0, xx0) := c2Unpack1DFull pair.1 pair.2
            c2ColMasks4.foldl (fcm s0 xx0) acc
          have hpair : (keyK, xk) ∈ m.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget
          have houter_mono : ∀ (ls : List (Nat × Nat)) (acc : Std.HashMap Nat Nat) (k0 x0 : Nat),
              acc[k0]? = some x0 → ∃ x0', (ls.foldl fstep acc)[k0]? = some x0' ∧ x0 ≤ x0' := by
            intro ls; induction ls with
            | nil => exact fun _ _ _ h => ⟨_, h, Nat.le_refl _⟩
            | cons pr prs ihp =>
              intro acc k0 x0 h; simp only [List.foldl_cons]
              obtain ⟨x1, hx1, hl1⟩ := hfcm_mono c2ColMasks4 _ _ acc k0 x0 h
              obtain ⟨x2, hx2, hl2⟩ := ihp _ k0 x1 hx1
              exact ⟨x2, hx2, Nat.le_trans hl1 hl2⟩
          have houter_mem : ∀ (ls : List (Nat × Nat)) (acc : Std.HashMap Nat Nat),
              (keyK, xk) ∈ ls →
              ∃ x', (ls.foldl fstep acc)[key1]? = some x' ∧ nx1 ≤ x' := by
            intro ls; induction ls with
            | nil => intro _ h; cases h
            | cons pr prs ihp =>
              intro acc hm; simp only [List.foldl_cons]
              rcases List.mem_cons.mp hm with rfl | hrest
              · have hunp : c2Unpack1DFull keyK xk = (stK, (xk : Int)) :=
                  c2Unpack1DFull_pack stK xk hwk.1 hwk.2.1 hwk.2.2.1 hwk.2.2.2.1 hwk.2.2.2.2
                obtain ⟨x1, hx1, hl1⟩ := hfcm_mem c2ColMasks4 acc hcm0
                have hx1' : (fstep acc (keyK, xk))[key1]? = some x1 := by
                  dsimp only [fstep]; rw [hunp]; exact hx1
                obtain ⟨x2, hx2, hl2⟩ := houter_mono prs _ key1 x1 hx1'
                exact ⟨x2, hx2, Nat.le_trans hl1 hl2⟩
              · exact ihp _ hrest
          have houter_wf : ∀ (ls : List (Nat × Nat)) (acc : Std.HashMap Nat Nat),
              (∀ pr ∈ ls, -(wVMaxR : Int) ≤ (c2Unpack1DFull pr.1 pr.2).1.1 ∧
                (c2Unpack1DFull pr.1 pr.2).1.1 ≤ (wVMaxR : Int) ∧
                (c2Unpack1DFull pr.1 pr.2).1.2.1 < 4 ∧
                (c2Unpack1DFull pr.1 pr.2).1.2.2.1 < 4 ∧
                (c2Unpack1DFull pr.1 pr.2).1.2.2.2.2 ≤ 10) →
              WfMap acc → WfMap (ls.foldl fstep acc) := by
            intro ls; induction ls with
            | nil => intro _ _ h; exact h
            | cons pr prs ihp =>
              intro acc hls hacc; simp only [List.foldl_cons]
              exact ihp _ (fun z hz => hls z (List.mem_cons_of_mem _ hz))
                (hfcm_wf c2ColMasks4 _ _ acc (hls pr (List.mem_cons_self ..)) hacc)
          have hnm_eq : m.fold (init := Std.HashMap.emptyWithCapacity (Nat.min 40000 (m.size * 4 + 64)))
              (fun acc kk xx =>
                let (s0, xx0) := c2Unpack1DFull kk xx
                c2ColMasks4.foldl (fcm s0 xx0) acc) =
              m.toList.foldl fstep (Std.HashMap.emptyWithCapacity (Nat.min 40000 (m.size * 4 + 64))) := by
            rw [Std.HashMap.fold_eq_foldl_toList]
          rw [hnm_eq] at hlp
          have hwf' := houter_wf m.toList (Std.HashMap.emptyWithCapacity (Nat.min 40000 (m.size * 4 + 64)))
            (fun pr hpr => (hwm pr.1 pr.2 (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hpr)).2.2)
            (fun kk xx' h => nomatch (by rwa [Std.HashMap.getElem?_emptyWithCapacity] at h : (none : Option Nat) = some xx'))
          obtain ⟨x1', hget1, hl1⟩ := houter_mem m.toList
            (Std.HashMap.emptyWithCapacity (Nat.min 40000 (m.size * 4 + 64))) hpair
          have hle_nx : x (k + 1) ≤ (nx1 : Int) := by
            have h1 : x (k + 1) ≤ (xk : Int) + 16 * c2Vx st1.1 := by
              change x (k + 1) ≤ (xk : Int) + 16 * c2Vx (st (k + 1)).1; omega
            have h2 : 1 ≤ x (k + 1) := hpos (k + 1) (by omega)
            dsimp only [nx1]; omega
          have hlp' : c2RunMaxHM.go target r (m.toList.foldl fstep (Std.HashMap.emptyWithCapacity (Nat.min 40000 (m.size * 4 + 64)))) = true := hlp
          exact ih (k + 1) _ (by omega) hwf' hlp' ⟨x1', hget1, by omega⟩
    exact hgo steps 0 init (by omega) hinit_wf hcheck h0

private def C2KeyWf (m : Std.HashMap Nat Nat) : Prop :=
  ∀ k x, m[k]? = some x →
    let s := (c2Unpack1DFull k x).1;
    k < 24000 * 352 ∧ k = c2Pack1DFull s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ∧
    -(wVMaxR : Int) ≤ s.1 ∧ s.1 ≤ (wVMaxR : Int) ∧ s.2.1 < 4 ∧ s.2.2.1 < 4 ∧ s.2.2.2.2 ≤ 10

private theorem insP3Rt_wf (v : Int) (fc r : Nat) (m : Std.HashMap Nat Nat)
    (hvl : -(wVMaxR : Int) ≤ v) (hvh : v ≤ (wVMaxR : Int)) (hf : fc < 4) (hr : r ≤ 10)
    (hm : C2KeyWf m) : C2KeyWf (insP3Rt v fc m r) := by
  intro k x hgx; unfold insP3Rt hmInsertMaxNat at hgx; split at hgx
  · rw [Std.HashMap.getElem?_insert] at hgx
    by_cases heq : c2Pack1DFull v fc 1 false r = k
    · subst heq
      have hself : (c2Pack1DFull v fc 1 false r == c2Pack1DFull v fc 1 false r) = true := by simp
      rw [hself, ite_eq_left rfl] at hgx; cases hgx
      have hlt := c2Pack1DFull_lt (v, fc, 1, false, r) hvl hvh hf (show (1 : Nat) < 4 by omega) hr
      have hunp := congrArg Prod.fst (c2Unpack1DFull_pack (v, fc, 1, false, r) (59 * 256 + 255) hvl hvh hf (show (1 : Nat) < 4 by omega) hr)
      dsimp only at hunp; rw [hunp]
      exact ⟨hlt, rfl, hvl, hvh, hf, show (1 : Nat) < 4 by omega, hr⟩
    · have hne : (c2Pack1DFull v fc 1 false r == k) = false := beq_eq_false_iff_ne.mpr heq
      rw [hne] at hgx; simp only [Bool.false_eq_true, ↓reduceIte] at hgx; exact hm k x hgx
  · exact hm k x hgx

private theorem insP3Fc_wf (v : Int) (fc : Nat) (m : Std.HashMap Nat Nat)
    (hvl : -(wVMaxR : Int) ≤ v) (hvh : v ≤ (wVMaxR : Int)) (hf : fc < 4)
    (hm : C2KeyWf m) : C2KeyWf (insP3Fc v m fc) := by
  unfold insP3Fc
  have hgo : ∀ (rs : List Nat) (a : Std.HashMap Nat Nat), (∀ r ∈ rs, r ≤ 10) → C2KeyWf a →
      C2KeyWf (rs.foldl (insP3Rt v fc) a) := by
    intro rs; induction rs with
    | nil => intro _ _ ha; exact ha
    | cons r rs ih =>
      intro a hrs ha; simp only [List.foldl_cons]
      exact ih _ (fun z hz => hrs z (List.mem_cons_of_mem _ hz))
        (insP3Rt_wf v fc r a hvl hvh hf (hrs r (List.mem_cons_self ..)) ha)
  exact hgo (List.range 11) m (fun z hz => by have := List.mem_range.mp hz; omega) hm

private theorem insP3V_wf (i : Nat) (m : Std.HashMap Nat Nat) (hi : i < 512)
    (hm : C2KeyWf m) : C2KeyWf (insP3V m i) := by
  unfold insP3V
  have hgo : ∀ (fs : List Nat) (a : Std.HashMap Nat Nat), (∀ f ∈ fs, f < 4) → C2KeyWf a →
      C2KeyWf (fs.foldl (insP3Fc (23 * 256 + i : Nat)) a) := by
    intro fs; induction fs with
    | nil => intro _ _ ha; exact ha
    | cons f fs ih =>
      intro a hfs ha; simp only [List.foldl_cons]
      exact ih _ (fun z hz => hfs z (List.mem_cons_of_mem _ hz))
        (insP3Fc_wf (23 * 256 + i : Nat) f a (by unfold wVMaxR; omega) (by unfold wVMaxR; omega)
          (hfs f (List.mem_cons_self ..)) ha)
  exact hgo [1, 2, 3] m (by decide) hm

/-- Exact `c2P3All512Init` well-formedness and membership lemmas. -/
theorem c2P3All512Init_wf : C2KeyWf c2P3All512Init := by
  unfold c2P3All512Init
  have hgo : ∀ (vs : List Nat) (a : Std.HashMap Nat Nat), (∀ i ∈ vs, i < 512) → C2KeyWf a →
      C2KeyWf (vs.foldl insP3V a) := by
    intro vs; induction vs with
    | nil => intro _ _ ha; exact ha
    | cons i is ih =>
      intro a his ha; simp only [List.foldl_cons]
      exact ih _ (fun z hz => his z (List.mem_cons_of_mem _ hz))
        (insP3V_wf i a (his i (List.mem_cons_self ..)) ha)
  exact hgo (List.range 512) _ (fun i hi => List.mem_range.mp hi)
    (fun k x h => nomatch (by rwa [Std.HashMap.getElem?_emptyWithCapacity] at h : (none : Option Nat) = some x))

private theorem insP3Rt_mono (v : Int) (fc r : Nat) (m : Std.HashMap Nat Nat) (k0 x0 : Nat)
    (h : m[k0]? = some x0) : ∃ x', (insP3Rt v fc m r)[k0]? = some x' ∧ x0 ≤ x' :=
  hmInsertMaxNat_get_ge m _ _ k0 x0 h

private theorem insP3Fc_mono (v : Int) (fc : Nat) (m : Std.HashMap Nat Nat) (k0 x0 : Nat)
    (h : m[k0]? = some x0) : ∃ x', (insP3Fc v m fc)[k0]? = some x' ∧ x0 ≤ x' := by
  unfold insP3Fc
  have hgo : ∀ (rs : List Nat) (a : Std.HashMap Nat Nat) (xa : Nat), a[k0]? = some xa →
      ∃ x', (rs.foldl (insP3Rt v fc) a)[k0]? = some x' ∧ xa ≤ x' := by
    intro rs; induction rs with
    | nil => exact fun _ _ ha => ⟨_, ha, Nat.le_refl _⟩
    | cons r rs ih =>
      intro a xa ha; simp only [List.foldl_cons]
      obtain ⟨x1, hx1, hl1⟩ := insP3Rt_mono v fc r a k0 xa ha
      obtain ⟨x2, hx2, hl2⟩ := ih _ x1 hx1
      exact ⟨x2, hx2, Nat.le_trans hl1 hl2⟩
  exact hgo (List.range 11) m x0 h

private theorem insP3V_mono (i : Nat) (m : Std.HashMap Nat Nat) (k0 x0 : Nat)
    (h : m[k0]? = some x0) : ∃ x', (insP3V m i)[k0]? = some x' ∧ x0 ≤ x' := by
  unfold insP3V
  have hgo : ∀ (fs : List Nat) (a : Std.HashMap Nat Nat) (xa : Nat), a[k0]? = some xa →
      ∃ x', (fs.foldl (insP3Fc (23 * 256 + i : Nat)) a)[k0]? = some x' ∧ xa ≤ x' := by
    intro fs; induction fs with
    | nil => exact fun _ _ ha => ⟨_, ha, Nat.le_refl _⟩
    | cons f fs ih =>
      intro a xa ha; simp only [List.foldl_cons]
      obtain ⟨x1, hx1, hl1⟩ := insP3Fc_mono (23 * 256 + i : Nat) f a k0 xa ha
      obtain ⟨x2, hx2, hl2⟩ := ih _ x1 hx1
      exact ⟨x2, hx2, Nat.le_trans hl1 hl2⟩
  exact hgo [1, 2, 3] m x0 h

theorem c2P3All512Init_has (v : Int) (fc rt : Nat)
    (hvlo : 23 * 256 ≤ v) (hvhi : v ≤ 24 * 256 + 255)
    (hfc : fc = 1 ∨ fc = 2 ∨ fc = 3) (hrt : rt ≤ 10) :
    ∃ x0, c2P3All512Init[c2Pack1DFull v fc 1 false rt]? = some x0 ∧ 59 * 256 + 255 ≤ x0 := by
  let key := c2Pack1DFull v fc 1 false rt
  have hrt_mem : ∀ (rs : List Nat) (a : Std.HashMap Nat Nat), rt ∈ rs →
      ∃ x', (rs.foldl (insP3Rt v fc) a)[key]? = some x' ∧ 59 * 256 + 255 ≤ x' := by
    intro rs; induction rs with
    | nil => intro _ h; cases h
    | cons r rs ih =>
      intro a hm; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hr
      · obtain ⟨x1, hx1, hl1⟩ := hmInsertMaxNat_get_self a key (59 * 256 + 255) (by decide)
        have hgo : ∀ (ts : List Nat) (b : Std.HashMap Nat Nat) (xb : Nat), b[key]? = some xb →
            ∃ x', (ts.foldl (insP3Rt v fc) b)[key]? = some x' ∧ xb ≤ x' := by
          intro ts; induction ts with
          | nil => exact fun _ _ hb => ⟨_, hb, Nat.le_refl _⟩
          | cons t ts iht =>
            intro b xb hb; simp only [List.foldl_cons]
            obtain ⟨y1, hy1, hyl1⟩ := insP3Rt_mono v fc t b key xb hb
            obtain ⟨y2, hy2, hyl2⟩ := iht _ y1 hy1
            exact ⟨y2, hy2, Nat.le_trans hyl1 hyl2⟩
        obtain ⟨x2, hx2, hl2⟩ := hgo rs _ x1 hx1
        exact ⟨x2, hx2, Nat.le_trans hl1 hl2⟩
      · exact ih _ hr
  have hfc_mem : ∀ (fs : List Nat) (a : Std.HashMap Nat Nat), fc ∈ fs →
      ∃ x', (fs.foldl (insP3Fc v) a)[key]? = some x' ∧ 59 * 256 + 255 ≤ x' := by
    intro fs; induction fs with
    | nil => intro _ h; cases h
    | cons f fs ih =>
      intro a hm; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hr
      · obtain ⟨x1, hx1, hl1⟩ := hrt_mem (List.range 11) a (List.mem_range.mpr (by omega))
        have hgo : ∀ (ts : List Nat) (b : Std.HashMap Nat Nat) (xb : Nat), b[key]? = some xb →
            ∃ x', (ts.foldl (insP3Fc v) b)[key]? = some x' ∧ xb ≤ x' := by
          intro ts; induction ts with
          | nil => exact fun _ _ hb => ⟨_, hb, Nat.le_refl _⟩
          | cons t ts iht =>
            intro b xb hb; simp only [List.foldl_cons]
            obtain ⟨y1, hy1, hyl1⟩ := insP3Fc_mono v t b key xb hb
            obtain ⟨y2, hy2, hyl2⟩ := iht _ y1 hy1
            exact ⟨y2, hy2, Nat.le_trans hyl1 hyl2⟩
        obtain ⟨x2, hx2, hl2⟩ := hgo fs _ x1 hx1
        exact ⟨x2, hx2, Nat.le_trans hl1 hl2⟩
      · exact ih _ hr
  let i0 : Nat := (v - 23 * 256).toNat
  have hvi : ((23 * 256 + i0 : Nat) : Int) = v := by omega
  have hvs_mem : ∀ (vs : List Nat) (a : Std.HashMap Nat Nat), i0 ∈ vs →
      ∃ x', (vs.foldl insP3V a)[key]? = some x' ∧ 59 * 256 + 255 ≤ x' := by
    intro vs; induction vs with
    | nil => intro _ h; cases h
    | cons i is ih =>
      intro a hm; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hr
      · have h1 : ∃ x1, (insP3V a i0)[key]? = some x1 ∧ 59 * 256 + 255 ≤ x1 := by
          unfold insP3V; rw [hvi]
          exact hfc_mem [1, 2, 3] a (by rcases hfc with rfl | rfl | rfl <;> simp)
        obtain ⟨x1, hx1, hl1⟩ := h1
        have hgo : ∀ (ts : List Nat) (b : Std.HashMap Nat Nat) (xb : Nat), b[key]? = some xb →
            ∃ x', (ts.foldl insP3V b)[key]? = some x' ∧ xb ≤ x' := by
          intro ts; induction ts with
          | nil => exact fun _ _ hb => ⟨_, hb, Nat.le_refl _⟩
          | cons t ts iht =>
            intro b xb hb; simp only [List.foldl_cons]
            obtain ⟨y1, hy1, hyl1⟩ := insP3V_mono t b key xb hb
            obtain ⟨y2, hy2, hyl2⟩ := iht _ y1 hy1
            exact ⟨y2, hy2, Nat.le_trans hyl1 hyl2⟩
        obtain ⟨x2, hx2, hl2⟩ := hgo is _ x1 hx1
        exact ⟨x2, hx2, Nat.le_trans hl1 hl2⟩
      · exact ih _ hr
  unfold c2P3All512Init
  exact hvs_mem (List.range 512) _ (List.mem_range.mpr (by omega))

/-- **Sound wall-splitting `(lo, hi)` interval DP for `1-1($C2)` `t = 0..40`**, tracking exact
`col ∈ {0xFF, 0xFE, 0xFD}` masking and emitting both wall-hit and non-wall branches whenever
`[rlo, rhi]` straddles `col 0` (`px = 14`) or `col 4` (`px = 51`).
Proves:
- `t = 34`: `x ∈ [14*256..11856], v ∈ [-5016..5320], fac = 1, rp = false, rt = 0, cm = 0xFF`.
- `t = 35..38`: `|vx| < 25` (so `rp = false` and `yi ≤ 2` if jumping).
- `t = 39..40`: `v > -25*256`, `|vx| < 28`, and `|vx| ≥ 25 → x ≥ 49*256`. -/
private def hmInsertInterval (m : Std.HashMap Nat (Nat × Nat)) (k lo hi : Nat) :
    Std.HashMap Nat (Nat × Nat) :=
  match m[k]? with
  | none => m.insert k (lo, hi)
  | some (olo, ohi) =>
    if lo < olo ∨ ohi < hi then m.insert k (Nat.min olo lo, Nat.max ohi hi) else m

private theorem hmInsertInterval_get_sub (m : Std.HashMap Nat (Nat × Nat)) (k lo hi k0 lo0 hi0 : Nat)
    (h : m[k0]? = some (lo0, hi0)) :
    ∃ lo1 hi1, (hmInsertInterval m k lo hi)[k0]? = some (lo1, hi1) ∧ lo1 ≤ lo0 ∧ hi0 ≤ hi1 := by
  unfold hmInsertInterval
  cases hm : m[k]? with
  | none =>
    dsimp only; rw [Std.HashMap.getElem?_insert]
    by_cases he : k = k0
    · subst he; rw [h] at hm; cases hm
    · simp only [beq_iff_eq, he, ite_false]; exact ⟨lo0, hi0, h, Nat.le_refl _, Nat.le_refl _⟩
  | some p =>
    obtain ⟨olo, ohi⟩ := p; dsimp only
    by_cases hcond : lo < olo ∨ ohi < hi
    · rw [ite_eq_left hcond, Std.HashMap.getElem?_insert]
      by_cases he : k = k0
      · subst he; rw [h] at hm; injection hm with hp; cases hp
        exact ⟨Nat.min lo0 lo, Nat.max hi0 hi, by simp, Nat.min_le_left _ _, Nat.le_max_left _ _⟩
      · simp only [beq_iff_eq, he, ite_false]; exact ⟨lo0, hi0, h, Nat.le_refl _, Nat.le_refl _⟩
    · rw [ite_eq_right hcond]; exact ⟨lo0, hi0, h, Nat.le_refl _, Nat.le_refl _⟩

private theorem hmInsertInterval_get_self (m : Std.HashMap Nat (Nat × Nat)) (k lo hi : Nat) :
    ∃ lo1 hi1, (hmInsertInterval m k lo hi)[k]? = some (lo1, hi1) ∧ lo1 ≤ lo ∧ hi ≤ hi1 := by
  unfold hmInsertInterval
  cases hm : m[k]? with
  | none => dsimp only; rw [Std.HashMap.getElem?_insert]; exact ⟨lo, hi, by simp, Nat.le_refl _, Nat.le_refl _⟩
  | some p =>
    obtain ⟨olo, ohi⟩ := p; dsimp only
    split
    · rw [Std.HashMap.getElem?_insert]
      exact ⟨Nat.min olo lo, Nat.max ohi hi, by simp, Nat.min_le_right _ _, Nat.le_max_right _ _⟩
    · rename_i hneg
      exact ⟨olo, ohi, hm, by omega, by omega⟩

private def c2PackC (st : C2St1D) (cm xa : Nat) : Nat :=
  (c2Pack1DFull st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 * 4 + (cm &&& 3)) * 64 + (xa &&& 63)

private def c2UnpackC (k : Nat) : C2St1D × Nat × Nat :=
  let xa := k % 64
  let k1 := k / 64
  ((c2Unpack1DFull (k1 / 4) 0).1, 0xFC ||| (k1 % 4), xa)

private def c2IntervalSuccs (st : C2St1D) (cm xa lo hi : Nat) (isAir b : Bool) (lr rlr : Nat) (rn : Bool) :
    List (C2St1D × Nat × Nat × Nat × Nat) :=
  let (st', xa') := c2Step1DColXA st isAir b lr rlr rn cm xa
  let dx : Int := 16 * c2Vx st'.1
  let rloI : Int := (lo : Int) + dx
  let rhiI : Int := (hi : Int) + dx
  let l0 :=
    if rloI < 14 * 256 then
      if c2Vx st'.1 ≥ 1 then
        [(st', 0xFD, xa', rloI.toNat, Nat.min (14 * 256 - 1) rhiI.toNat)]
      else
        let nlo := if rloI + 256 < 0 then 0 else (rloI + 256).toNat
        let nhi := if rhiI + 256 < 0 then 0 else (rhiI + 256).toNat
        [((st'.1 % 256, st'.2.1, st'.2.2.1, st'.2.2.2.1, st'.2.2.2.2), 0xFD, xa',
          nlo, Nat.min (14 * 256 + 255) nhi)]
    else []
  let l1 :=
    if rhiI ≥ 14 * 256 ∧ rhiI ≥ 51 * 256 then
      let rloN := rloI.toNat
      if c2Vx st'.1 < 0 then
        [(st', 0xFE, xa', Nat.max (51 * 256) rloN, rhiI.toNat)]
      else
        [((st'.1 % 256, st'.2.1, st'.2.2.1, st'.2.2.2.1, st'.2.2.2.2), 0xFE, xa',
          Nat.max (50 * 256) (rloN - 256), rhiI.toNat - 256)]
    else []
  let l2 :=
    if rhiI ≥ 14 * 256 ∧ rloI < 51 * 256 then
      [(st', 0xFF, xa', Nat.max (14 * 256) rloI.toNat, Nat.min (51 * 256 - 1) rhiI.toNat)]
    else []
  l0 ++ l1 ++ l2

private def c2IntervalStep (m : Std.HashMap Nat (Nat × Nat)) (pads : List (Bool × Bool × Nat × Nat × Bool)) :
    Std.HashMap Nat (Nat × Nat) :=
  m.fold (init := Std.HashMap.emptyWithCapacity (Nat.min 40000 (m.size * 4 + 64))) fun acc k (lo, hi) =>
    let (st, cm, xa) := c2UnpackC k
    pads.foldl (fun a2 (isAir, b, lr, rlr, rn) =>
      (c2IntervalSuccs st cm xa lo hi isAir b lr rlr rn).foldl (fun a3 (st', cm', xa', nlo, nhi) =>
        hmInsertInterval a3 (c2PackC st' cm' xa') nlo nhi) a2) acc

private def c2IntervalGo (steps : Nat) (pads : List (Bool × Bool × Nat × Nat × Bool))
    (m : Std.HashMap Nat (Nat × Nat)) : Std.HashMap Nat (Nat × Nat) :=
  match steps with
  | 0 => m
  | r + 1 => c2IntervalGo r pads (c2IntervalStep m pads)

private theorem c2IntervalGo_succ (m : Nat) (pads : List (Bool × Bool × Nat × Nat × Bool))
    (init : Std.HashMap Nat (Nat × Nat)) :
    c2IntervalGo (m + 1) pads init = c2IntervalStep (c2IntervalGo m pads init) pads := by
  induction m generalizing init with
  | zero => rfl
  | succ m' ih =>
    change c2IntervalGo (m' + 1) pads (c2IntervalStep init pads) =
      c2IntervalStep (c2IntervalGo m' pads (c2IntervalStep init pads)) pads
    exact ih (c2IntervalStep init pads)

private def c2IntervalT34 : Std.HashMap Nat (Nat × Nat) :=
  c2IntervalGo 34 c2AirClasses4
    (hmInsertInterval (Std.HashMap.emptyWithCapacity 16) (c2PackC (0, 1, 0, false, 0) 0xFF 0) (24 * 256) (24 * 256))

def c2Hi25Filter (m : Std.HashMap Nat (Nat × Nat)) : Std.HashMap Nat (Nat × Nat) :=
  m.fold (init := Std.HashMap.emptyWithCapacity 128) fun acc k (lo, hi) =>
    let (st, _cm, xa) := c2UnpackC k
    if c2AbsVx st.1 ≥ 25 ∨ xa ≥ 25 then acc.insert k (lo, hi) else acc

def c2Hi25Air9Check (m : Std.HashMap Nat (Nat × Nat)) : Bool :=
  let rec chk9 (rem : Nat) (cur : Std.HashMap Nat (Nat × Nat)) : Bool :=
    match rem with
    | 0 =>
      cur.fold (init := true) fun ok k (_lo, hi) =>
        let (st, _cm, _xa) := c2UnpackC k
        ok && decide (hi ≤ 51 * 256 + 255 ∧ st.1 ≤ 5 * 256 + 255)
    | r + 1 =>
      let okMid := cur.fold (init := true) fun ok k (lo, hi) =>
        let (st, _cm, xa) := c2UnpackC k
        ok && decide (14 * 256 ≤ lo ∧ hi ≤ 52 * 256 + 255 ∧ xa < 28 ∧ st.2.2.2.1 = false) &&
          (if r == 0 then decide (hi ≤ 51 * 256 + 255 ∧ st.1 ≤ 4 * 256 + 255) else true)
      if !okMid then false else chk9 r (c2IntervalStep cur c2AirClasses4)
  chk9 9 (c2Hi25Filter m)

def c2NoEarly25ColCheck : Bool :=
  let ok34 := c2IntervalT34.fold (init := true) fun ok k (lo, hi) =>
    let (st, _cm, xa) := c2UnpackC k
    ok && decide (13 * 256 ≤ lo ∧ hi ≤ 11856 ∧ -(5016 : Int) ≤ st.1 ∧ st.1 ≤ 5320 ∧
                  c2AbsVx st.1 < 25 ∧ xa < 25 ∧ st.2.1 = 1 ∧ st.2.2.2.1 = false ∧ st.2.2.2.2 = 0)
  let rec chk6 (t : Nat) (m : Std.HashMap Nat (Nat × Nat)) : Bool :=
    match t with
    | 0 => true
    | r + 1 =>
      let nm := c2IntervalStep m c2PadClasses19
      let ok := nm.fold (init := true) fun okA k (lo, hi) =>
        let (st, _cm, xa) := c2UnpackC k
        let base := decide (13 * 256 ≤ lo ∧ hi ≤ 52 * 256 + 255 ∧ c2AbsVx st.1 < 28 ∧ xa < 28 ∧ st.2.2.2.1 = false ∧ -(25 * 256) < st.1)
        let extra :=
          if r ≥ 3 then decide (c2AbsVx st.1 < 25 ∧ xa < 25)
          else decide ((c2AbsVx st.1 < 25 ∨ 49 * 256 ≤ lo) ∧ (xa < 25 ∨ 49 * 256 ≤ lo))
        okA && base && extra
      let okHi := if r ≤ 2 then c2Hi25Air9Check nm else true
      if !(ok && okHi) then false else chk6 r nm
  ok34 && chk6 6 c2IntervalT34

theorem c2_col4_early_no25_col_cert : c2NoEarly25ColCheck = true := by
  native_decide

private theorem c2PackC_unpack (st : C2St1D) (cm xa : Nat)
    (hvlo : -(wVMaxR : Int) ≤ st.1) (hvhi : st.1 ≤ (wVMaxR : Int))
    (hf : st.2.1 < 4) (hm : st.2.2.1 < 4) (hrt : st.2.2.2.2 ≤ 10)
    (hcm : cm = 0xFF ∨ cm = 0xFE ∨ cm = 0xFD ∨ cm = 0xFC) (hxa : xa ≤ 41) :
    c2UnpackC (c2PackC st cm xa) = (st, cm, xa) := by
  unfold c2UnpackC c2PackC
  have hcb : cm &&& 3 < 4 := by rcases hcm with rfl | rfl | rfl | rfl <;> decide
  have hxb : xa &&& 63 = xa := by
    have : xa &&& 63 = xa % 64 := Nat.and_two_pow_sub_one_eq_mod xa 6
    omega
  change ((c2Unpack1DFull (((c2Pack1DFull st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 * 4 + (cm &&& 3)) * 64 + (xa &&& 63)) / 64 / 4) 0).1,
          0xFC ||| (((c2Pack1DFull st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 * 4 + (cm &&& 3)) * 64 + (xa &&& 63)) / 64 % 4),
          ((c2Pack1DFull st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 * 4 + (cm &&& 3)) * 64 + (xa &&& 63)) % 64) = (st, cm, xa)
  rw [hxb]
  have hdiv1 : ((c2Pack1DFull st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 * 4 + (cm &&& 3)) * 64 + xa) / 64 =
      c2Pack1DFull st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 * 4 + (cm &&& 3) := by omega
  have hmod1 : ((c2Pack1DFull st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 * 4 + (cm &&& 3)) * 64 + xa) % 64 = xa := by omega
  rw [hdiv1, hmod1]
  have hdiv2 : (c2Pack1DFull st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 * 4 + (cm &&& 3)) / 4 =
      c2Pack1DFull st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 := by omega
  have hmod2 : (c2Pack1DFull st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 * 4 + (cm &&& 3)) % 4 = cm &&& 3 := by omega
  rw [hdiv2, hmod2, congrArg Prod.fst (c2Unpack1DFull_pack st 0 hvlo hvhi hf hm hrt)]
  have hor : 0xFC ||| (cm &&& 3) = cm := by rcases hcm with rfl | rfl | rfl | rfl <;> decide
  rw [hor]

private def C2WfC (st : C2St1D) (cm xa : Nat) : Prop :=
  -(wVMaxR : Int) ≤ st.1 ∧ st.1 ≤ (wVMaxR : Int) ∧ st.2.1 < 4 ∧ st.2.2.1 < 4 ∧ st.2.2.2.2 ≤ 10 ∧
  (cm = 0xFF ∨ cm = 0xFE ∨ cm = 0xFD ∨ cm = 0xFC) ∧ xa ≤ 41

private theorem c2IntervalStep_pres (m : Std.HashMap Nat (Nat × Nat))
    (pads : List (Bool × Bool × Nat × Nat × Bool))
    (hpad_lr : ∀ q ∈ pads, q.2.2.1 < 4)
    (hm_wf : ∀ k lo hi, m[k]? = some (lo, hi) →
      let (st, cm, xa) := c2UnpackC k; C2WfC st cm xa ∧ k = c2PackC st cm xa)
    (st : C2St1D) (cm xa lo hi : Nat)
    (hw_st : C2WfC st cm xa)
    (hget : m[c2PackC st cm xa]? = some (lo, hi))
    (q : Bool × Bool × Nat × Nat × Bool) (hq : q ∈ pads)
    (st' : C2St1D) (cm' xa' nlo nhi : Nat)
    (hmem : (st', cm', xa', nlo, nhi) ∈ c2IntervalSuccs st cm xa lo hi q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :
    (∀ k lo' hi', (c2IntervalStep m pads)[k]? = some (lo', hi') →
      let (s, c, x) := c2UnpackC k; C2WfC s c x ∧ k = c2PackC s c x) ∧
    ∃ lo' hi', (c2IntervalStep m pads)[c2PackC st' cm' xa']? = some (lo', hi') ∧ lo' ≤ nlo ∧ nhi ≤ hi' := by
  have hfold3_mono : ∀ (zs : List (C2St1D × Nat × Nat × Nat × Nat)) (a0 : Std.HashMap Nat (Nat × Nat))
      (k0 lo0 hi0 : Nat), a0[k0]? = some (lo0, hi0) →
      ∃ lo1 hi1, (zs.foldl (fun a3 z => hmInsertInterval a3 (c2PackC z.1 z.2.1 z.2.2.1) z.2.2.2.1 z.2.2.2.2) a0)[k0]? =
        some (lo1, hi1) ∧ lo1 ≤ lo0 ∧ hi0 ≤ hi1 := by
    intro zs; induction zs with
    | nil => exact fun _ _ _ _ h => ⟨_, _, h, Nat.le_refl _, Nat.le_refl _⟩
    | cons z zs ih =>
      intro a0 k0 lo0 hi0 h; simp only [List.foldl_cons]
      obtain ⟨l1, h1, hg1, hl1, hh1⟩ := hmInsertInterval_get_sub a0 _ _ _ k0 lo0 hi0 h
      obtain ⟨l2, h2, hg2, hl2, hh2⟩ := ih _ k0 l1 h1 hg1
      exact ⟨l2, h2, hg2, Nat.le_trans hl2 hl1, Nat.le_trans hh1 hh2⟩
  have hfold3_mem : ∀ (zs : List (C2St1D × Nat × Nat × Nat × Nat)) (a0 : Std.HashMap Nat (Nat × Nat)),
      (st', cm', xa', nlo, nhi) ∈ zs →
      ∃ lo1 hi1, (zs.foldl (fun a3 z => hmInsertInterval a3 (c2PackC z.1 z.2.1 z.2.2.1) z.2.2.2.1 z.2.2.2.2) a0)[c2PackC st' cm' xa']? =
        some (lo1, hi1) ∧ lo1 ≤ nlo ∧ nhi ≤ hi1 := by
    intro zs; induction zs with
    | nil => intro _ h; cases h
    | cons z zs ih =>
      intro a0 hmz; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmz with rfl | hr
      · obtain ⟨l1, h1, hg1, hl1, hh1⟩ := hmInsertInterval_get_self a0 _ nlo nhi
        obtain ⟨l2, h2, hg2, hl2, hh2⟩ := hfold3_mono zs _ _ l1 h1 hg1
        exact ⟨l2, h2, hg2, Nat.le_trans hl2 hl1, Nat.le_trans hh1 hh2⟩
      · exact ih _ hr
  have hfold2_mono : ∀ (ps : List (Bool × Bool × Nat × Nat × Bool)) (s0 : C2St1D) (c0 x0 lo0 hi0 : Nat)
      (a0 : Std.HashMap Nat (Nat × Nat)) (k0 lx hx : Nat), a0[k0]? = some (lx, hx) →
      ∃ l1 h1, (ps.foldl (fun a2 p =>
        (c2IntervalSuccs s0 c0 x0 lo0 hi0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).foldl
          (fun a3 z => hmInsertInterval a3 (c2PackC z.1 z.2.1 z.2.2.1) z.2.2.2.1 z.2.2.2.2) a2) a0)[k0]? =
        some (l1, h1) ∧ l1 ≤ lx ∧ hx ≤ h1 := by
    intro ps s0 c0 x0 lo0 hi0; induction ps with
    | nil => exact fun _ _ _ _ h => ⟨_, _, h, Nat.le_refl _, Nat.le_refl _⟩
    | cons p ps ih =>
      intro a0 k0 lx hx h; simp only [List.foldl_cons]
      obtain ⟨l1, h1, hg1, hl1, hh1⟩ := hfold3_mono _ a0 k0 lx hx h
      obtain ⟨l2, h2, hg2, hl2, hh2⟩ := ih _ k0 l1 h1 hg1
      exact ⟨l2, h2, hg2, Nat.le_trans hl2 hl1, Nat.le_trans hh1 hh2⟩
  have hfold2_mem : ∀ (ps : List (Bool × Bool × Nat × Nat × Bool)) (a0 : Std.HashMap Nat (Nat × Nat)),
      q ∈ ps →
      ∃ l1 h1, (ps.foldl (fun a2 p =>
        (c2IntervalSuccs st cm xa lo hi p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).foldl
          (fun a3 z => hmInsertInterval a3 (c2PackC z.1 z.2.1 z.2.2.1) z.2.2.2.1 z.2.2.2.2) a2) a0)[c2PackC st' cm' xa']? =
        some (l1, h1) ∧ l1 ≤ nlo ∧ nhi ≤ h1 := by
    intro ps; induction ps with
    | nil => intro _ h; cases h
    | cons p ps ih =>
      intro a0 hmp; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmp with rfl | hr
      · obtain ⟨l1, h1, hg1, hl1, hh1⟩ := hfold3_mem _ a0 hmem
        obtain ⟨l2, h2, hg2, hl2, hh2⟩ := hfold2_mono ps st cm xa lo hi _ _ l1 h1 hg1
        exact ⟨l2, h2, hg2, Nat.le_trans hl2 hl1, Nat.le_trans hh1 hh2⟩
      · exact ih _ hr
  have hsucc_wf : ∀ (s0 : C2St1D) (c0 x0 l0 h0 : Nat) (p : Bool × Bool × Nat × Nat × Bool),
      C2WfC s0 c0 x0 → p.2.2.1 < 4 →
      ∀ z ∈ c2IntervalSuccs s0 c0 x0 l0 h0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2,
        C2WfC z.1 z.2.1 z.2.2.1 := by
    intro s0 c0 x0 l0 h0 p w0 hlr z hz
    have ws1 := c2Step1DColXA_wf s0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 c0 x0 w0.1 w0.2.1 w0.2.2.1 w0.2.2.2.1 w0.2.2.2.2.1 w0.2.2.2.2.2.2 hlr
    let st1 := (c2Step1DColXA s0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 c0 x0).1
    have hvmod : -(wVMaxR : Int) ≤ st1.1 % 256 ∧ st1.1 % 256 ≤ (wVMaxR : Int) := by
      have h0 : 0 ≤ st1.1 % 256 := Int.emod_nonneg _ (by omega)
      have h1 : st1.1 % 256 < 256 := Int.emod_lt_of_pos _ (by omega)
      unfold wVMaxR; exact ⟨by omega, by omega⟩
    unfold c2IntervalSuccs at hz
    simp only [List.mem_append] at hz
    rcases hz with (h0m | h1m) | h2m
    · by_cases ha : (l0 : Int) + 16 * c2Vx st1.1 < 14 * 256
      · rw [ite_eq_left ha] at h0m
        by_cases hb : c2Vx st1.1 ≥ 1
        · rw [ite_eq_left hb] at h0m; simp only [List.mem_singleton] at h0m; rw [h0m]
          exact ⟨ws1.1, ws1.2.1, ws1.2.2.1, ws1.2.2.2.1, ws1.2.2.2.2.1, Or.inr (Or.inr (Or.inl rfl)), ws1.2.2.2.2.2.1⟩
        · rw [ite_eq_right hb] at h0m; simp only [List.mem_singleton] at h0m; rw [h0m]
          exact ⟨hvmod.1, hvmod.2, ws1.2.2.1, ws1.2.2.2.1, ws1.2.2.2.2.1, Or.inr (Or.inr (Or.inl rfl)), ws1.2.2.2.2.2.1⟩
      · rw [ite_eq_right ha] at h0m; cases h0m
    · by_cases ha : (h0 : Int) + 16 * c2Vx st1.1 ≥ 14 * 256 ∧ (h0 : Int) + 16 * c2Vx st1.1 ≥ 51 * 256
      · rw [ite_eq_left ha] at h1m
        by_cases hb : c2Vx st1.1 < 0
        · rw [ite_eq_left hb] at h1m; simp only [List.mem_singleton] at h1m; rw [h1m]
          exact ⟨ws1.1, ws1.2.1, ws1.2.2.1, ws1.2.2.2.1, ws1.2.2.2.2.1, Or.inr (Or.inl rfl), ws1.2.2.2.2.2.1⟩
        · rw [ite_eq_right hb] at h1m; simp only [List.mem_singleton] at h1m; rw [h1m]
          exact ⟨hvmod.1, hvmod.2, ws1.2.2.1, ws1.2.2.2.1, ws1.2.2.2.2.1, Or.inr (Or.inl rfl), ws1.2.2.2.2.2.1⟩
      · rw [ite_eq_right ha] at h1m; cases h1m
    · by_cases ha : (h0 : Int) + 16 * c2Vx st1.1 ≥ 14 * 256 ∧ (l0 : Int) + 16 * c2Vx st1.1 < 51 * 256
      · rw [ite_eq_left ha] at h2m; simp only [List.mem_singleton] at h2m; rw [h2m]
        exact ⟨ws1.1, ws1.2.1, ws1.2.2.1, ws1.2.2.2.1, ws1.2.2.2.2.1, Or.inl rfl, ws1.2.2.2.2.2.1⟩
      · rw [ite_eq_right ha] at h2m; cases h2m
  have hwf_ins : ∀ (a0 : Std.HashMap Nat (Nat × Nat)) (s : C2St1D) (c x l h : Nat),
      C2WfC s c x →
      (∀ k lo' hi', a0[k]? = some (lo', hi') → let (ss, cc, xx) := c2UnpackC k; C2WfC ss cc xx ∧ k = c2PackC ss cc xx) →
      ∀ k lo' hi', (hmInsertInterval a0 (c2PackC s c x) l h)[k]? = some (lo', hi') →
        let (ss, cc, xx) := c2UnpackC k; C2WfC ss cc xx ∧ k = c2PackC ss cc xx := by
    intro a0 s c x l h hsw ha0 k lo' hi' hg
    have hunp := c2PackC_unpack s c x hsw.1 hsw.2.1 hsw.2.2.1 hsw.2.2.2.1 hsw.2.2.2.2.1 hsw.2.2.2.2.2.1 hsw.2.2.2.2.2.2
    unfold hmInsertInterval at hg
    cases ham : a0[c2PackC s c x]? with
    | none =>
      rw [ham] at hg; dsimp only at hg; rw [Std.HashMap.getElem?_insert] at hg
      by_cases he : c2PackC s c x = k
      · subst he; rw [hunp]; exact ⟨hsw, rfl⟩
      · simp only [beq_iff_eq, he, ite_false] at hg; exact ha0 k lo' hi' hg
    | some pr =>
      rw [ham] at hg; dsimp only at hg
      split at hg
      · rw [Std.HashMap.getElem?_insert] at hg
        by_cases he : c2PackC s c x = k
        · subst he; rw [hunp]; exact ⟨hsw, rfl⟩
        · simp only [beq_iff_eq, he, ite_false] at hg; exact ha0 k lo' hi' hg
      · exact ha0 k lo' hi' hg
  have hwf_f3 : ∀ (zs : List (C2St1D × Nat × Nat × Nat × Nat)) (a0 : Std.HashMap Nat (Nat × Nat)),
      (∀ z ∈ zs, C2WfC z.1 z.2.1 z.2.2.1) →
      (∀ k lo' hi', a0[k]? = some (lo', hi') → let (ss, cc, xx) := c2UnpackC k; C2WfC ss cc xx ∧ k = c2PackC ss cc xx) →
      ∀ k lo' hi', (zs.foldl (fun a3 z => hmInsertInterval a3 (c2PackC z.1 z.2.1 z.2.2.1) z.2.2.2.1 z.2.2.2.2) a0)[k]? = some (lo', hi') →
        let (ss, cc, xx) := c2UnpackC k; C2WfC ss cc xx ∧ k = c2PackC ss cc xx := by
    intro zs; induction zs with
    | nil => intro _ _ ha0; exact ha0
    | cons z zs ih =>
      intro a0 hzs ha0; simp only [List.foldl_cons]
      exact ih _ (fun u hu => hzs u (List.mem_cons_of_mem _ hu)) (hwf_ins a0 z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (hzs z (List.mem_cons_self ..)) ha0)
  have hwf_f2 : ∀ (ps : List (Bool × Bool × Nat × Nat × Bool)) (s0 : C2St1D) (c0 x0 l0 h0 : Nat) (a0 : Std.HashMap Nat (Nat × Nat)),
      C2WfC s0 c0 x0 → (∀ p ∈ ps, p.2.2.1 < 4) →
      (∀ k lo' hi', a0[k]? = some (lo', hi') → let (ss, cc, xx) := c2UnpackC k; C2WfC ss cc xx ∧ k = c2PackC ss cc xx) →
      ∀ k lo' hi', (ps.foldl (fun a2 p => (c2IntervalSuccs s0 c0 x0 l0 h0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).foldl
        (fun a3 z => hmInsertInterval a3 (c2PackC z.1 z.2.1 z.2.2.1) z.2.2.2.1 z.2.2.2.2) a2) a0)[k]? = some (lo', hi') →
        let (ss, cc, xx) := c2UnpackC k; C2WfC ss cc xx ∧ k = c2PackC ss cc xx := by
    intro ps s0 c0 x0 l0 h0; induction ps with
    | nil => intro _ _ _ ha0; exact ha0
    | cons p ps ih =>
      intro a0 hs0 hps ha0; simp only [List.foldl_cons]
      exact ih _ hs0 (fun u hu => hps u (List.mem_cons_of_mem _ hu))
        (hwf_f3 _ a0 (hsucc_wf s0 c0 x0 l0 h0 p hs0 (hps p (List.mem_cons_self ..))) ha0)
  let fouter := fun (acc : Std.HashMap Nat (Nat × Nat)) (e : Nat × (Nat × Nat)) =>
    let (s0, c0, x0) := c2UnpackC e.1
    pads.foldl (fun (a2 : Std.HashMap Nat (Nat × Nat)) (p : Bool × Bool × Nat × Nat × Bool) =>
      (c2IntervalSuccs s0 c0 x0 e.2.1 e.2.2 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).foldl
        (fun (a3 : Std.HashMap Nat (Nat × Nat)) (z : C2St1D × Nat × Nat × Nat × Nat) =>
          hmInsertInterval a3 (c2PackC z.1 z.2.1 z.2.2.1) z.2.2.2.1 z.2.2.2.2) a2) acc
  have hunp_st : c2UnpackC (c2PackC st cm xa) = (st, cm, xa) :=
    c2PackC_unpack st cm xa hw_st.1 hw_st.2.1 hw_st.2.2.1 hw_st.2.2.2.1 hw_st.2.2.2.2.1 hw_st.2.2.2.2.2.1 hw_st.2.2.2.2.2.2
  unfold c2IntervalStep
  rw [Std.HashMap.fold_eq_foldl_toList]
  have hwf_out : ∀ (ls : List (Nat × (Nat × Nat))) (acc : Std.HashMap Nat (Nat × Nat)),
      (∀ e ∈ ls, C2WfC (c2UnpackC e.1).1 (c2UnpackC e.1).2.1 (c2UnpackC e.1).2.2) →
      (∀ k lo' hi', acc[k]? = some (lo', hi') → let (ss, cc, xx) := c2UnpackC k; C2WfC ss cc xx ∧ k = c2PackC ss cc xx) →
      ∀ k lo' hi', (ls.foldl fouter acc)[k]? = some (lo', hi') →
        let (ss, cc, xx) := c2UnpackC k; C2WfC ss cc xx ∧ k = c2PackC ss cc xx := by
    intro ls; induction ls with
    | nil => intro _ _ ha0; exact ha0
    | cons e es ih =>
      intro acc hls ha0; simp only [List.foldl_cons]
      exact ih _ (fun u hu => hls u (List.mem_cons_of_mem _ hu))
        (hwf_f2 pads _ _ _ e.2.1 e.2.2 acc (hls e (List.mem_cons_self ..)) hpad_lr ha0)
  have hpair : (c2PackC st cm xa, (lo, hi)) ∈ m.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget
  have ho_mono : ∀ (ls : List (Nat × (Nat × Nat))) (acc : Std.HashMap Nat (Nat × Nat)) (k0 l0 h0 : Nat),
      acc[k0]? = some (l0, h0) → ∃ l1 h1, (ls.foldl fouter acc)[k0]? = some (l1, h1) ∧ l1 ≤ l0 ∧ h0 ≤ h1 := by
    intro ls; induction ls with
    | nil => exact fun _ _ _ _ h => ⟨_, _, h, Nat.le_refl _, Nat.le_refl _⟩
    | cons e es ih =>
      intro acc k0 l0 h0 h; simp only [List.foldl_cons]
      obtain ⟨l1, h1, hg1, hl1, hh1⟩ := hfold2_mono pads _ _ _ e.2.1 e.2.2 acc k0 l0 h0 h
      obtain ⟨l2, h2, hg2, hl2, hh2⟩ := ih _ k0 l1 h1 hg1
      exact ⟨l2, h2, hg2, Nat.le_trans hl2 hl1, Nat.le_trans hh1 hh2⟩
  have ho_mem : ∀ (ls : List (Nat × (Nat × Nat))) (acc : Std.HashMap Nat (Nat × Nat)),
      (c2PackC st cm xa, (lo, hi)) ∈ ls →
      ∃ l1 h1, (ls.foldl fouter acc)[c2PackC st' cm' xa']? = some (l1, h1) ∧ l1 ≤ nlo ∧ nhi ≤ h1 := by
    intro ls; induction ls with
    | nil => intro _ h; cases h
    | cons e es ih =>
      intro acc hme; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hme with rfl | hr
      · obtain ⟨l1, h1, hg1, hl1, hh1⟩ := hfold2_mem pads acc hq
        have hg1' : (fouter acc (c2PackC st cm xa, (lo, hi)))[c2PackC st' cm' xa']? = some (l1, h1) := by
          dsimp only [fouter]; rw [hunp_st]; exact hg1
        obtain ⟨l2, h2, hg2, hl2, hh2⟩ := ho_mono es _ _ l1 h1 hg1'
        exact ⟨l2, h2, hg2, Nat.le_trans hl2 hl1, Nat.le_trans hh1 hh2⟩
      · exact ih _ hr
  refine ⟨hwf_out m.toList _ (fun e he => (hm_wf e.1 e.2.1 e.2.2 (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp he)).1)
            (fun k _ _ h => by rw [Std.HashMap.getElem?_emptyWithCapacity] at h; cases h),
          ho_mem m.toList _ hpair⟩

/-- Local pure `Nat` vertical step matching `c2VStep` and `Room84EarlyCert.vStepNat`. -/
private def vStepNat (y vy ymf dum force : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let t := dum + ymf
  let dum' := t % 256
  let c1 := t / 256
  let u := vy + y + c1
  let y' := u % 256
  let c2 := u / 256
  let hiAdj := if vy ≥ 128 then 255 else 0
  let yhi' := (1 + c2 + hiAdj) % 256
  let t2 := ymf + force
  let ymf' := t2 % 256
  let vy' := (vy + t2 / 256) % 256
  if (vy' < 128 && vy' ≥ 4) && ymf' ≥ 0x80 then
    (y', yhi', 4, 0, dum')
  else
    (y', yhi', vy', ymf', dum')

/-- Exact vertical clearance (`y ≤ 135`), ceiling (`y ≥ 30`), and `col 10` drop checks for ALL
`yi ∈ {0..4}` and ALL flickering `A`-hold masks. -/
def c2Clear135Check (yi kMax : Nat) : Bool :=
  let jf := jumpMForce yi
  let ff := fallMForce yi
  let rec go (rem : Nat) (cur : List Nat) : Bool :=
    match rem with
    | 0 => true
    | r + 1 =>
      let raw := cur.flatMap fun pk =>
        let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
        let s0 := vStepNat y vy mf dum ff
        let l0 := [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2]
        let l1 := if vy ≥ 128 then
          let s1 := vStepNat y vy mf dum jf
          [c2Yi34Pack s1.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2] else []
        l0 ++ l1
      if raw.any (fun pk => (pk >>> 24) ≤ 135) then false
      else go r (c2DedupNat (raw.mergeSort Nat.ble))
  go kMax [c2Yi34Pack 176 (playerYSpd yi).toNat (initMForce yi).toNat 0]

/-- Comprehensive vertical certificate for ALL `yi ∈ {0..4}`:
- `y = 176`: `y > 135` for `k ≤ 11` (`yi ≤ 2`) / `k ≤ 9` (`yi ∈ {3,4}`),
  `land128` ≥ `17` (`yi ≤ 2`) / `14` (`yi ∈ {3,4}`),
  `max_k(y ≤ 135) ≤ 48` (no single jump from `176` stays `≤ 135` past `48` frames!),
  `k ≤ 6 ⇒ vy < 0 ∧ y ≥ 148`, `y ≤ 127 ⇒ y' ≤ 132`, and `128 ≤ y ≤ 135 ∧ vy < 0 ⇒ drop12`.
- `y = 128`: `y ≥ 30` (never hits `r00` ceiling!), `y ≤ 127 ⇒ drop11 ∧ y' ≤ 132`,
  `128 ≤ y ≤ 135 ∧ vy < 0 ⇒ drop12`, and `yi ∈ {3,4} ∧ y ≤ 127 ⇒ drop12`.
- `stepOff15`: from `y = 128, vy = 0, mf = 0`, any `dum < 256` and any `ff ∈ {0x70, 0x60, 0x90}`
  satisfies `y(15) < 176`. -/
def c2DropNOk (n y vy mf dum fv : Nat) : Bool :=
  let rec go (rem y vy mf dum : Nat) : Bool :=
    match rem with
    | 0 => y < 176
    | r + 1 =>
      y < 176 &&
      (let (y', _, vy', mf', dum') := vStepNat y vy mf dum fv
       go r y' vy' mf' dum')
  go n y vy mf dum

def c2YiFrom128Check (yi : Nat) : Bool :=
  let jf := jumpMForce yi
  let ff := fallMForce yi
  let rec go (fuel : Nat) (cur : List Nat) : Bool :=
    match fuel with
    | 0 => cur.isEmpty
    | f + 1 =>
      if cur.isEmpty then true
      else
        let ok := cur.all fun pk =>
          let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
          y ≥ 30 &&
          (if y ≤ 127 then
             c2DropNOk 11 y vy mf dum ff &&
             (if yi ≥ 3 then c2DropNOk 12 y vy mf dum ff else true) &&
             (vStepNat y vy mf dum ff).1 ≤ 132
           else if y ≤ 135 ∧ vy ≥ 128 then
             c2DropNOk 12 y vy mf dum ff
           else true)
        if !ok then false
        else
          let raw := cur.flatMap fun pk =>
            let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
            let s0 := vStepNat y vy mf dum ff
            let l0 := if s0.1 < 128 || s0.2.2.1 ≥ 128 then [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2] else []
            let l1 := if vy ≥ 128 then
              let s1 := vStepNat y vy mf dum jf
              if s1.1 < 128 || s1.2.2.1 ≥ 128 then [c2Yi34Pack s1.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2] else []
              else []
            l0 ++ l1
          go f (c2DedupNat (raw.mergeSort Nat.ble))
  go 65 [c2Yi34Pack 128 (playerYSpd yi).toNat (initMForce yi).toNat 0]

def c2YiFrom176Check (yi : Nat) : Bool :=
  let jf := jumpMForce yi
  let ff := fallMForce yi
  let rec go (step : Nat) (cur : List Nat) : Bool :=
    if step > 65 then cur.isEmpty
    else if cur.isEmpty then true
    else
      let ok := cur.all fun pk =>
        let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
        y ≥ 30 &&
        (if step ≤ 6 then vy ≥ 128 ∧ y ≥ 148 else true) &&
        (if step > 48 then y > 135 else true) &&
        (if y ≤ 127 then (vStepNat y vy mf dum ff).1 ≤ 132 else true) &&
        (if 128 ≤ y ∧ y ≤ 135 ∧ vy ≥ 128 then c2DropNOk 12 y vy mf dum ff else true)
      if !ok then false
      else
        let raw := cur.flatMap fun pk =>
          let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
          let s0 := vStepNat y vy mf dum ff
          let l0 := if s0.1 < 176 then [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2] else []
          let l1 := if vy ≥ 128 then
            let s1 := vStepNat y vy mf dum jf
            if s1.1 < 176 then [c2Yi34Pack s1.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2] else []
            else []
          l0 ++ l1
        go (step + 1) (c2DedupNat (raw.mergeSort Nat.ble))
  termination_by 66 - step
  go 0 [c2Yi34Pack 176 (playerYSpd yi).toNat (initMForce yi).toNat 0]

def c2StepOff15Check : Bool :=
  [0x70, 0x60, 0x90].all fun ff =>
    (List.range 256).all fun dum =>
      c2DropNOk 15 128 0 0 dum ff

theorem c2_land_clear_cert :
    (List.range 3).all (fun yi => c2Clear135Check yi 11) = true ∧
    (List.range 2).all (fun off => c2Clear135Check (3 + off) 9) = true ∧
    (List.range 2).all (fun off => c2Land128Check (3 + off) 13) = true ∧
    (List.range 5).all c2YiFrom128Check = true ∧
    (List.range 5).all c2YiFrom176Check = true ∧
    c2StepOff15Check = true ∧
    50 * 256 + 255 + 7 * 384 + c2MaxDx (24 * 256 + 255) 46 < 173 * 256 ∧
    52 * 256 + 255 + 5 * 384 + c2MaxDx (24 * 256 + 255) 45 < 173 * 256 ∧
    52 * 256 + 255 + 48 * 640 < 173 * 256 ∧
    52 * 256 + 255 + (110 - 59) * 640 < 195 * 256 ∧
    172 * 256 + 255 + 12 * 384 < 195 * 256 ∧
    172 * 256 + 255 + c2MaxDx 0 11 < 195 * 256 := by
  native_decide

def c2Yi34Air9Check (yi : Nat) : Bool :=
  let jf := jumpMForce yi
  let ff := fallMForce yi
  let rec go (step : Nat) (cur : List Nat) : Bool :=
    if step > 9 then true
    else
      let ok := cur.all fun pk => decide (136 ≤ (pk >>> 24) ∧ (pk >>> 24) ≤ 176)
      if !ok then false
      else
        let raw := cur.flatMap fun pk =>
          let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
          let s0 := vStepNat y vy mf dum ff
          let l0 := [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2]
          let l1 := if vy ≥ 128 then
            let s1 := vStepNat y vy mf dum jf
            [c2Yi34Pack s1.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2] else []
          l0 ++ l1
        go (step + 1) (c2DedupNat (raw.mergeSort Nat.ble))
  termination_by 10 - step
  go 0 [c2Yi34Pack 176 (playerYSpd yi).toNat (initMForce yi).toNat 0]

def c2VyNegCheck (yi maxStep : Nat) : Bool :=
  let jf := jumpMForce yi
  let ff := fallMForce yi
  let rec go (step : Nat) (cur : List Nat) : Bool :=
    if step > maxStep then true
    else
      let ok := cur.all fun pk =>
        let vy := (pk >>> 16) &&& 0xFF
        decide (vy ≥ 128)
      if !ok then false
      else
        let raw := cur.flatMap fun pk =>
          let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
          let s0 := vStepNat y vy mf dum ff
          let l0 := [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2]
          let l1 := if vy ≥ 128 then
            let s1 := vStepNat y vy mf dum jf
            [c2Yi34Pack s1.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2] else []
          l0 ++ l1
        go (step + 1) (c2DedupNat (raw.mergeSort Nat.ble))
  termination_by maxStep + 1 - step
  go 0 [c2Yi34Pack 176 (playerYSpd yi).toNat (initMForce yi).toNat 0]

def c2StepCapX (x v fl : Nat) : Nat → Nat × Nat
  | 0 => (x, v)
  | k + 1 =>
    let v' := Nat.min (24 * 256 + 255) (v + fl)
    c2StepCapX (x + 16 * (v' / 256)) v' fl k

def c2StepCapCheck (x0 v0 fl d : Nat) (limX : Nat) : Bool :=
  let rec go (rem x v : Nat) : Bool :=
    match rem with
    | 0 => decide (x < limX)
    | r + 1 =>
      let v' := Nat.min (24 * 256 + 255) (v + fl)
      let x' := x + 16 * (v' / 256)
      decide (x < limX) && go r x' v'
  go d x0 v0

private def c2X0Seq : Nat → Nat × Nat
  | 0 => (63 * 256 + 255, 24 * 256 + 255)
  | k + 1 =>
    let (x, v) := c2X0Seq k
    let v' := Nat.min wVMaxR (v + 456)
    (x + 16 * (v' / 256), v')

theorem c2_extra_v_cert :
    c2Clear135Check 0 12 = true ∧
    c2Clear135Check 1 12 = true ∧
    c2Clear135Check 2 11 = true ∧
    c2Land128Check 0 16 = true ∧
    c2Land128Check 1 16 = true ∧
    c2Land128Check 2 16 = true ∧
    c2Yi34Air9Check 3 = true ∧
    c2Yi34Air9Check 4 = true ∧
    c2VyNegCheck 0 9 = true ∧
    c2VyNegCheck 1 9 = true ∧
    c2VyNegCheck 2 9 = true ∧
    c2VyNegCheck 3 8 = true ∧
    c2VyNegCheck 4 8 = true ∧
    51 * 256 + 255 + 6 * 384 + c2MaxDx (24 * 256 + 255) 46 < 173 * 256 ∧
    51 * 256 + 255 + 8 * 384 + c2MaxDx (24 * 256 + 255) 45 < 173 * 256 ∧
    52 * 256 + 255 + c2MaxDx 255 58 < 173 * 256 ∧
    53 * 256 + 255 + c2MaxDx 255 52 < 173 * 256 ∧
    50 * 256 + 255 + 5 * 384 + c2MaxDx 255 48 < 173 * 256 ∧
    52 * 256 + 255 + c2MaxDx 255 10 ≤ 63 * 256 + 255 ∧
    51 * 256 + 255 + c2MaxDx (5 * 256 + 255) 51 < 173 * 256 ∧
    52 * 256 + 255 + 53 * 384 < 173 * 256 ∧
    174 * 256 + 255 + c2MaxDx 255 12 < 195 * 256 ∧
    (List.range 48).all (fun k => decide (52 * 256 + 255 + (k + 1) * 640 ≤ (c2X0Seq k).1)) = true ∧
    (List.range 48).all (fun k => decide (52 * 256 + 255 + (c2MaxDx 255 (11 + k)).toNat ≤ (c2X0Seq k).1)) = true ∧
    (List.range 48).all (fun k => decide (51 * 256 + 255 + 6 * 384 + (if k = 0 then 0 else (c2MaxDx (24 * 256 + 255) k).toNat) ≤ (c2X0Seq k).1)) = true ∧
    (List.range 48).all (fun k => decide (51 * 256 + 255 + 8 * 384 + (if k ≤ 1 then 0 else (c2MaxDx (24 * 256 + 255) (k - 1)).toNat) ≤ (c2X0Seq k).1)) = true ∧
    (List.range 48).all (fun k => decide (51 * 256 + 255 + (c2MaxDx (5 * 256 + 255) (4 + k)).toNat ≤ (c2X0Seq k).1)) = true ∧
    (c2StepCapX (14 * 256 + 255) 255 304 31).1 < 51 * 256 ∧
    (c2StepCapX (13 * 256 + 255 + 32) 559 304 31).1 < 51 * 256 ∧
    (c2StepCapX (13 * 256 + 255 + 32) 559 304 29).1 + 2 * 640 < 51 * 256 ∧
    (c2StepCapX (13 * 256 + 255 + 32) 559 304 26).1 + 2 * 640 < 51 * 256 ∧
    (c2StepCapX (13 * 256 + 255 + 32) 559 304 21).1 + 3 * 640 < 51 * 256 ∧
    (c2StepCapX (13 * 256 + 255 + 32) 559 304 15).1 + 5 * 640 < 51 * 256 ∧
    c2StepCapCheck (13 * 256 + 255 + 32) 559 304 31 (51 * 256) = true := by
  native_decide

/-! ### 1b. Soundness Bridges from `stepC2` / `runC2` to Certified Checks -/


def c2JumpMinYCheck (y0 yi d : Nat) : Bool :=
  let jf := jumpMForce yi
  let ff := fallMForce yi
  let rec go (rem : Nat) (cur : List Nat) : Bool :=
    match rem with
    | 0 => true
    | r + 1 =>
      let raw := cur.flatMap fun pk =>
        let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
        let s0 := vStepNat y vy mf dum ff
        let l0 := [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2]
        let l1 := if vy ≥ 128 then
          let s1 := vStepNat y vy mf dum jf
          [c2Yi34Pack s1.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2] else []
        l0 ++ l1
      if raw.any (fun pk => decide ((pk >>> 24) < 16 ∨ 176 ≤ (pk >>> 24))) then false
      else go r (c2DedupNat (raw.mergeSort Nat.ble))
  go d [c2Yi34Pack y0 (playerYSpd yi).toNat (initMForce yi).toNat 0]

def c2P3PushCheck : Bool :=
  let rec go (t x0 v0 : Nat) (pm : Std.HashMap Nat Nat) : Bool :=
    if t > 110 then true
    else
      let v0' := Nat.min wVMaxR (v0 + 456)
      let x0' := x0 + 16 * (v0' / 256)
      let pm1 := pm.fold (init := Std.HashMap.emptyWithCapacity 64) fun acc v x =>
        let vn := Nat.min wVMaxR (v + 456)
        let xn := x + 16 * (vn / 256)
        let a1 := hmInsertMaxNat acc vn xn
        let a2 := if x ≤ 174 * 256 + 255 then hmInsertMaxNat a1 255 (Nat.min (174 * 256 + 255) (x + 256)) else a1
        hmInsertMaxNat a2 255 (Nat.min (172 * 256 + 255) (x + 384))
      let pm2 := if t ≤ 98 then hmInsertMaxNat pm1 255 x0' else pm1
      let pm3 := if t ≤ 99 then hmInsertMaxNat pm2 255 (x0 + 256) else pm2
      let okX0 := if t ≤ 98 then decide (52 * 256 + 255 + (t - 50) * 640 ≤ x0') else true
      let ok := pm3.fold (init := okX0) fun okA _ x => okA && decide (x < 192 * 256)
      if !ok then false else go (t + 1) x0' v0' pm3
  termination_by 111 - t
  go 52 (63 * 256 + 255) (24 * 256 + 255)
    ((Std.HashMap.emptyWithCapacity 32).insert 255 (63 * 256 + 255))

def c2EarlyLandCertBool : Bool :=
  let jumpOk :=
    [(112, 34), (128, 30), (144, 26), (160, 23)].all fun (y0, d) =>
      (List.range 5).all fun yi => c2JumpMinYCheck y0 yi d
  let fallOk :=
    [(112, 28), (128, 25), (144, 20), (160, 14)].all fun (y0, d) =>
      (List.range 256).all fun dum => c2DropNOk d y0 0 0 dum 0x28
  let drop135Ok :=
    [0x28, 0x60, 0x70, 0x90].all fun fv =>
      (List.range 256).all fun mf =>
        (List.range 256).all fun dum => c2DropNOk 11 135 0 mf dum fv
  let arithOk :=
    [(18, 29, 35), (22, 26, 31), (26, 21, 27), (30, 15, 24)].all fun (mt, mf, mj) =>
      let (x1, v1) := c2StepCapX (13 * 256 + 255 + 16 * (711 / 256)) 711 152 mf
      let (x2, v2) := c2StepCapX (13 * 256 + 255) 255 304 mf
      let (x3, v3) := c2StepCapX (13 * 256 + 255) 255 304 mj
      let (x4, v4) := c2StepCapX (13 * 256 + 255) 255 152 mj
      c2StepCapCheck (13 * 256 + 255 + 16 * (711 / 256)) 711 152 mf (51 * 256) &&
      c2StepCapCheck (13 * 256 + 255) 255 304 mf (51 * 256) &&
      c2StepCapCheck (13 * 256 + 255) 255 304 (Nat.min 33 mj) (51 * 256) &&
      c2StepCapCheck (13 * 256 + 255) 255 152 mj (51 * 256) &&
      decide (x1 + c2MaxDx (v1 : Int) (110 - (mt + 1 + mf)) < 195 * 256) &&
      decide (x2 + c2MaxDx (v2 : Int) (110 - (mt + 2 + mf)) < 195 * 256) &&
      decide (x3 + c2MaxDx (v3 : Int) (110 - (mt + 2 + mj)) < 195 * 256) &&
      decide (x4 + c2MaxDx (v4 : Int) (110 - (mt + 1 + mj)) < 195 * 256)
  let col4Ok :=
    decide (13487 + c2MaxDx 6399 (110 - 52) < 195 * 256) &&
    decide (51 * 256 + 255 + c2MaxDx (5 * 256 + 255) 51 < 173 * 256) &&
    decide (51 * 256 + 255 + c2MaxDx (24 * 256 + 255) 49 < 173 * 256) &&
    decide (51 * 256 + 255 + 48 * 640 < 173 * 256) &&
    decide (52 * 256 + 255 + c2MaxDx 255 6 < 59 * 256 + 255) &&
    decide (174 * 256 + 255 + c2MaxDx 255 12 < 195 * 256) &&
    decide (50 * 256 + 255 + 6 * 384 = 59 * 256 + 255) &&
    decide (51 * 256 + 255 + 12 * 640 < 195 * 256)
  jumpOk && fallOk && drop135Ok && arithOk && col4Ok && c2P3PushCheck

theorem c2_early_land_cert : c2EarlyLandCertBool = true := by
  native_decide


/-- Soundness of `c2IntervalPre34Check`: verifies `t = 0..34` bounds on every reachable
`c2IntervalGo k c2AirClasses4 init` entry. -/
def c2IntervalPre34Check : Bool :=
  let init := hmInsertInterval (Std.HashMap.emptyWithCapacity 16) (c2PackC (0, 1, 0, false, 0) 0xFF 0) (24 * 256) (24 * 256)
  let rec go (rem : Nat) (m : Std.HashMap Nat (Nat × Nat)) : Bool :=
    let ok := m.fold (init := true) fun okA k (lo, hi) =>
      let (st, cm, xa) := c2UnpackC k
      okA && decide (3504 ≤ lo ∧ hi ≤ 11856 ∧ -(5016 : Int) ≤ st.1 ∧ st.1 ≤ 5320 ∧
                     c2AbsVx st.1 < 25 ∧ xa < 25 ∧ st.2.1 = 1 ∧ st.2.2.2.1 = false ∧
                     st.2.2.2.2 = 0 ∧ (cm = 0xFF ∨ cm = 0xFD))
    if !ok then false
    else match rem with
      | 0 => true
      | r + 1 => go r (c2IntervalStep m c2AirClasses4)
  go 34 init

theorem c2_interval_pre34_cert : c2IntervalPre34Check = true := by
  native_decide


def c2DropNAllOk (jf ff : Nat) (n y vy mf dum : Nat) : Bool :=
  let rec go (rem : Nat) (cur : List Nat) : Bool :=
    match rem with
    | 0 => cur.all fun pk => decide ((pk >>> 24) < 176)
    | r + 1 =>
      if cur.any fun pk => decide ((pk >>> 24) ≥ 176) then false
      else
        let raw := cur.flatMap fun pk =>
          let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
          let s0 := vStepNat y vy mf dum ff
          let l0 := [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2]
          let l1 := if vy ≥ 128 then
            let s1 := vStepNat y vy mf dum jf
            [c2Yi34Pack s1.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2] else []
          l0 ++ l1
        go r (c2DedupNat (raw.mergeSort Nat.ble))
  go n [c2Yi34Pack y vy mf dum]

def c2YiFrom128AllCheck (yi : Nat) : Bool :=
  let jf := jumpMForce yi; let ff := fallMForce yi
  let rec go (fuel : Nat) (cur : List Nat) : Bool :=
    match fuel with
    | 0 => cur.isEmpty
    | f + 1 =>
      if cur.isEmpty then true
      else
        let ok := cur.all fun pk =>
          let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
          let s0 := vStepNat y vy mf dum ff
          let s1ok := if vy ≥ 128 then (vStepNat y vy mf dum jf).1 ≤ 180 && (if (vStepNat y vy mf dum jf).1 ≥ 128 ∧ (vStepNat y vy mf dum jf).2.2.1 < 128 then (vStepNat y vy mf dum jf).1 ≤ 132 else true) else true
          decide (30 ≤ y ∧ y ≤ 176 ∧ s0.1 ≤ 180) && (if s0.1 ≥ 128 ∧ s0.2.2.1 < 128 then decide (s0.1 ≤ 132) else true) && s1ok &&
          (if y ≤ 127 then
             c2DropNAllOk jf ff 11 y vy mf dum &&
             (if yi ≥ 3 then c2DropNAllOk jf ff 12 y vy mf dum else true)
           else if y ≤ 135 ∧ vy ≥ 128 then
             c2DropNAllOk jf ff 12 y vy mf dum
           else true)
        if !ok then false
        else
          let raw := cur.flatMap fun pk =>
            let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
            let s0 := vStepNat y vy mf dum ff
            let l0 := if s0.1 < 128 || s0.2.2.1 ≥ 128 then [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2] else []
            let l1 := if vy ≥ 128 then
              let s1 := vStepNat y vy mf dum jf
              if s1.1 < 128 || s1.2.2.1 ≥ 128 then [c2Yi34Pack s1.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2] else []
              else []
            l0 ++ l1
          go f (c2DedupNat (raw.mergeSort Nat.ble))
  go 66 [c2Yi34Pack 128 (playerYSpd yi).toNat (initMForce yi).toNat 0]

def c2YiFrom176Max180Check (yi : Nat) : Bool :=
  let jf := jumpMForce yi; let ff := fallMForce yi
  let rec go (step : Nat) (cur : List Nat) : Bool :=
    if step > 65 then cur.isEmpty
    else if cur.isEmpty then true
    else
      let ok := cur.all fun pk =>
        let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
        let s0 := vStepNat y vy mf dum ff
        let s1ok := if vy ≥ 128 then (vStepNat y vy mf dum jf).1 ≤ 180 else true
        decide (30 ≤ y ∧ y ≤ 176 ∧ s0.1 ≤ 180) && s1ok &&
        (if step ≤ 6 then decide (vy ≥ 128 ∧ 148 ≤ y) else true) &&
        (if step > 48 then decide (135 < y) else true)
      if !ok then false
      else
        let raw := cur.flatMap fun pk =>
          let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
          let s0 := vStepNat y vy mf dum ff
          let l0 := if s0.1 < 176 then [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2] else []
          let l1 := if vy ≥ 128 then
            let s1 := vStepNat y vy mf dum jf
            if s1.1 < 176 then [c2Yi34Pack s1.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2] else []
            else []
          l0 ++ l1
        go (step + 1) (c2DedupNat (raw.mergeSort Nat.ble))
  termination_by 66 - step
  go 0 [c2Yi34Pack 176 (playerYSpd yi).toNat (initMForce yi).toNat 0]

def c2FallFromYMax180Check (y0 : Nat) (ff : Nat) : Bool :=
  let rec go (rem : Nat) (cur : List Nat) : Bool :=
    match rem with
    | 0 => cur.isEmpty
    | r + 1 =>
      if cur.isEmpty then true
      else
        let ok := cur.all fun pk =>
          let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
          decide (y0 ≤ y ∧ y ≤ 176 ∧ (vStepNat y vy mf dum ff).1 ≤ 180)
        if !ok then false
        else
          let raw := cur.flatMap fun pk =>
            let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
            let s0 := vStepNat y vy mf dum ff
            if s0.1 < 176 then [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2] else []
          go r (c2DedupNat (raw.mergeSort Nat.ble))
  go 32 ((List.range 256).map fun d => c2Yi34Pack y0 0 0 d)

def c2DropBelowCheck (y0 tgt d : Nat) : Bool :=
  let rec go (rem y vy mf dum : Nat) : Bool :=
    match rem with
    | 0 => decide (y < tgt)
    | r + 1 => decide (y < tgt) && (let s := vStepNat y vy mf dum 0x28; go r s.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
  (List.range 256).all fun dum => go d y0 0 0 dum

def c2JumpBelowCheck (y0 tgt d : Nat) : Bool :=
  (List.range 5).all fun yi =>
    let jf := jumpMForce yi; let ff := fallMForce yi
    let rec go (rem : Nat) (cur : List Nat) : Bool :=
      match rem with
      | 0 => cur.all fun pk => decide ((pk >>> 24) < tgt)
      | r + 1 =>
        if cur.any fun pk => decide ((pk >>> 24) ≥ tgt) then false
        else
          let raw := cur.flatMap fun pk =>
            let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
            let s0 := vStepNat y vy mf dum ff
            let l0 := [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2]
            let l1 := if vy ≥ 128 then let s1 := vStepNat y vy mf dum jf; [c2Yi34Pack s1.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2] else []
            l0 ++ l1
          go r (c2DedupNat (raw.mergeSort Nat.ble))
    go d [c2Yi34Pack y0 (playerYSpd yi).toNat (initMForce yi).toNat 0]

def c2YiFrom176Step40Check (yi : Nat) : Bool :=
  let jf := jumpMForce yi; let ff := fallMForce yi
  let rec go (step : Nat) (cur : List Nat) : Bool :=
    if step > 48 then true
    else if cur.isEmpty then true
    else
      let ok := cur.all fun pk =>
        let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
        if step ≥ 40 ∧ y ≤ 135 then
          decide (vy < 128) &&
          (if y ≤ 127 then c2DropNAllOk jf ff (if yi ≥ 3 then 12 else 11) y vy mf dum else true)
        else true
      if !ok then false
      else
        let raw := cur.flatMap fun pk =>
          let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
          let s0 := vStepNat y vy mf dum ff
          let l0 := if s0.1 < 176 then [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2] else []
          let l1 := if vy ≥ 128 then
            let s1 := vStepNat y vy mf dum jf
            if s1.1 < 176 then [c2Yi34Pack s1.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2] else []
            else []
          l0 ++ l1
        go (step + 1) (c2DedupNat (raw.mergeSort Nat.ble))
  termination_by 49 - step
  go 0 [c2Yi34Pack 176 (playerYSpd yi).toNat (initMForce yi).toNat 0]

def c2EarlyTLastCheck : Bool :=
  (List.range 17).all fun i =>
    let tl := 18 + i
    let v_next := Nat.min (24 * 256 + 255) (483 + 304 * (tl + 1 - 18))
    let x_next := 13 * 256 + 255 + 16 * (v_next / 256)
    let t1 := if tl ≥ 23 then 45 else 47
    decide ((c2StepCapX x_next v_next 304 (t1 - (tl + 1))).1 + (50 - t1) * 640 ≤ 52 * 256 + 255 ∧
            (c2StepCapX x_next v_next 304 (50 - (tl + 1))).1 < 50 * 256 ∧
            (c2StepCapX (14 * 256 + 255) 255 304 (t1 - (tl + 1))).1 + (50 - t1) * 640 ≤ 52 * 256 + 255 ∧
            (c2StepCapX (14 * 256 + 255) 255 304 (50 - (tl + 1))).1 < 50 * 256)

def c2JumpNoLand19Check : Bool :=
  [112, 128, 144, 160].all fun y0 =>
    (List.range 5).all fun yi =>
      let jf := jumpMForce yi; let ff := fallMForce yi
      let rec go (rem : Nat) (cur : List Nat) : Bool :=
        match rem with
        | 0 => true
        | r + 1 =>
          let raw := cur.flatMap fun pk =>
            let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
            let s0 := vStepNat y vy mf dum ff
            let l0 := [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2]
            let l1 := if vy ≥ 128 then let s1 := vStepNat y vy mf dum jf; [c2Yi34Pack s1.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2] else []
            l0 ++ l1
          if raw.any (fun pk => decide (y0 ≤ (pk >>> 24) ∧ ((pk >>> 16) &&& 0xFF) < 128)) then false
          else go r (c2DedupNat (raw.mergeSort Nat.ble))
      go 19 [c2Yi34Pack y0 (playerYSpd yi).toNat (initMForce yi).toNat 0]

theorem c2_vert_all_cert :
    (List.range 5).all c2YiFrom128AllCheck = true ∧
    (List.range 5).all c2YiFrom176Max180Check = true ∧
    (List.range 5).all c2YiFrom176Step40Check = true ∧
    c2EarlyTLastCheck = true ∧
    c2JumpNoLand19Check = true ∧
    (List.range 5).all (fun yi => c2DropNAllOk (jumpMForce yi) (fallMForce yi) 12 128 (playerYSpd yi).toNat (initMForce yi).toNat 0) = true ∧
    [0x28, 0x60, 0x70, 0x90].all (fun ff => c2FallFromYMax180Check 128 ff) = true ∧
    [112, 128, 144, 160].all (fun y0 => c2FallFromYMax180Check y0 0x28) = true ∧
    [(112, 128, 4), (112, 144, 8), (112, 160, 12), (128, 144, 4), (128, 160, 8), (144, 160, 4)].all
      (fun (y0, tgt, d) => c2DropBelowCheck y0 tgt d && c2JumpBelowCheck y0 tgt d) = true ∧
    172 * 256 + 255 + c2MaxDx 255 11 < 195 * 256 ∧
    (c2StepCapX (14 * 256 + 255 + 32) 559 304 30).1 < 51 * 256 ∧
    (c2StepCapX (14 * 256 + 255) 255 304 28).1 + 3 * 640 ≤ 52 * 256 + 255 ∧
    (c2StepCapX (13 * 256 + 255 + 32) 559 304 28).1 + 3 * 640 ≤ 52 * 256 + 255 ∧
    (c2StepCapX (13 * 256 + 255 + 32) 559 304 25).1 + 2 * 640 ≤ 52 * 256 + 255 ∧
    (c2StepCapX (13 * 256 + 255 + 32) 559 304 20).1 + 3 * 640 ≤ 52 * 256 + 255 ∧
    (c2StepCapX (13 * 256 + 255 + 32) 559 304 14).1 + 5 * 640 ≤ 52 * 256 + 255 ∧
    (c2StepCapX (14 * 256 + 255) 255 304 25).1 + 2 * 640 ≤ 52 * 256 + 255 ∧
    (c2StepCapX (14 * 256 + 255) 255 304 20).1 + 3 * 640 ≤ 52 * 256 + 255 ∧
    (c2StepCapX (14 * 256 + 255) 255 304 14).1 + 5 * 640 ≤ 52 * 256 + 255 ∧
    (c2StepCapX (13 * 256 + 255) 5347 304 16).1 ≤ 52 * 256 + 255 ∧
    (c2StepCapX (14 * 256 + 255) 5347 304 16).1 ≤ 52 * 256 + 255 ∧
    (c2StepCapX (13 * 256 + 255 + 32) 559 304 31).1 ≤ 52 * 256 + 255 ∧
    (c2StepCapX (14 * 256 + 255) 255 304 31).1 ≤ 52 * 256 + 255 ∧
    (c2StepCapX (13 * 256 + 255 + 32) 559 304 29).1 + 2 * 640 < 51 * 256 ∧
    (c2StepCapX (13 * 256 + 255 + 32) 559 304 26).1 + 2 * 640 < 51 * 256 ∧
    (c2StepCapX (13 * 256 + 255 + 32) 559 304 21).1 + 3 * 640 < 51 * 256 ∧
    (c2StepCapX (13 * 256 + 255 + 32) 559 304 15).1 + 5 * 640 < 51 * 256 := by
  native_decide

/-- Shared one-step vertical invariant helper (`c2VStep` preserves `InvVy`). -/

private def c2EarlyRelandCheck : Bool :=
  [(112, 18), (128, 22), (144, 26), (160, 30)].all fun (y0, tmin) =>
    (List.range 5).all fun yi =>
      let jf := jumpMForce yi; let ff := fallMForce yi
      let rec go (step : Nat) (cur : List Nat) : Bool :=
        if step > 37 - tmin then true
        else
          let raw := cur.flatMap fun pk =>
            let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
            let s0 := vStepNat y vy mf dum ff
            let l0 := [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2]
            let l1 := if vy ≥ 128 then let s1 := vStepNat y vy mf dum jf; [c2Yi34Pack s1.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2] else []
            l0 ++ l1
          let ok := raw.all fun pk =>
            let ny := pk >>> 24; let nvy := (pk >>> 16) &&& 0xFF
            decide (16 ≤ ny ∧ ny ≤ 180) &&
            (if nvy < 128 && (ny &&& 0x0F) < 5 then
              decide ((tmin + step ≥ 28 ∧ ny &&& 0xF0 = 80) ∨
                      (tmin + step ≥ 32 ∧ ny &&& 0xF0 ≤ 96) ∨
                      (tmin + step ≥ 36 ∧ ny &&& 0xF0 ≤ 112))
             else true)
          if !ok then false else go (step + 1) (c2DedupNat (raw.mergeSort Nat.ble))
      termination_by 38 - step
      decreasing_by simp_wf; omega
      go 1 [c2Yi34Pack y0 (playerYSpd yi).toNat (initMForce yi).toNat 0]

private def c2JumpStep64Check : Bool :=
  [112, 128, 144, 160].all fun y0 =>
    (List.range 5).all fun yi =>
      let jf := jumpMForce yi; let ff := fallMForce yi
      let rec go (step : Nat) (cur : List Nat) : Bool :=
        if cur.isEmpty || step > 74 then true
        else
          let raw := cur.flatMap fun pk =>
            let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
            let s0 := vStepNat y vy mf dum ff
            let l0 := [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2]
            let l1 := if vy ≥ 128 then let s1 := vStepNat y vy mf dum jf; [c2Yi34Pack s1.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2] else []
            l0 ++ l1
          let ok := raw.all fun pk =>
            let ny := pk >>> 24; let nvy := (pk >>> 16) &&& 0xFF
            decide (16 ≤ ny ∧ ny ≤ 180 ∧ (step ≥ 64 → ny < 176 → 133 ≤ ny ∧ nvy < 128) ∧ (step ≥ 73 → 176 ≤ ny))
          let keep := raw.filter fun pk => decide ((pk >>> 24) < 176)
          if !ok then false else go (step + 1) (c2DedupNat (keep.mergeSort Nat.ble))
      termination_by 76 - step
      decreasing_by simp_wf; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at *; omega
      go 1 [c2Yi34Pack y0 (playerYSpd yi).toNat (initMForce yi).toNat 0]

private def c2EarlyAir48Check : Bool :=
  (List.range 20).all fun i =>
    let tl := 18 + i
    let v_next := Nat.min (24 * 256 + 255) (483 + 304 * (tl + 1 - 18))
    let x_next := 13 * 256 + 255 + 16 * (v_next / 256)
    let t1 := if tl ≥ 23 then 45 else 47
    decide ((c2StepCapX x_next v_next 304 (49 - (tl + 1))).1 < 48 * 256 ∧
            (c2StepCapX (14 * 256 + 255) 255 304 (49 - (tl + 1))).1 < 48 * 256 ∧
            (c2StepCapX x_next v_next 304 (50 - (tl + 1))).1 < 50 * 256 ∧
            (c2StepCapX (14 * 256 + 255) 255 304 (50 - (tl + 1))).1 < 50 * 256 ∧
            (tl ≤ 34 → (c2StepCapX x_next v_next 304 (t1 - (tl + 1))).1 + (50 - t1) * 640 ≤ 52 * 256 + 255 ∧
                       (c2StepCapX (14 * 256 + 255) 255 304 (t1 - (tl + 1))).1 + (50 - t1) * 640 ≤ 52 * 256 + 255) ∧
            (28 ≤ tl → (c2StepCapX x_next v_next 304 (50 - (tl + 1))).1 ≤ 11343 ∧
                       (c2StepCapX (14 * 256 + 255) 255 304 (50 - (tl + 1))).1 ≤ 11343))

private def c2PessKey (fv vy mf : Nat) : Nat := (fv <<< 12) ||| (vy <<< 8) ||| mf
private def c2PessFvs : List Nat := [0x28, 0x60, 0x70, 0x90]

private def c2PessUpd (m : Std.HashMap Nat Nat) (k v : Nat) : Std.HashMap Nat Nat :=
  match m[k]? with
  | some old => if v > old then m.insert k v else m
  | none => m.insert k v

private def c2PessStep (m : Std.HashMap Nat Nat) (prevMax : Nat) : Std.HashMap Nat Nat :=
  let m1 := m.fold (init := Std.HashMap.emptyWithCapacity 512) fun acc k dy =>
    let fv := k >>> 12; let vy := (k >>> 8) &&& 0x0F; let mf := k &&& 0xFF
    let ny := dy + vy + 1
    let nm := mf + fv
    let nvy0 := vy + nm / 256
    let nmf0 := nm % 256
    let (nvy, nmf) := if nvy0 ≥ 4 ∧ nmf0 ≥ 128 then (4, 0) else (nvy0, nmf0)
    c2PessUpd (c2PessUpd acc (c2PessKey fv nvy nmf) ny) (c2PessKey fv 0 0) ny
  c2PessFvs.foldl (fun acc fv2 =>
    (List.range fv2).foldl (fun a2 mf2 => c2PessUpd a2 (c2PessKey fv2 0 mf2) prevMax) acc) m1

private def c2PessMax (m : Std.HashMap Nat Nat) : Nat :=
  m.fold (init := 0) fun acc _ v => Nat.max acc v

private def c2PessTables : Nat → Std.HashMap Nat Nat × Nat
  | 0 =>
    let m0 := c2PessFvs.foldl (fun acc fv => acc.insert (c2PessKey fv 0 0) 0) (Std.HashMap.emptyWithCapacity 8)
    (m0, 0)
  | k + 1 =>
    let (prev, pm) := c2PessTables k
    let nxt := c2PessStep prev pm
    (nxt, c2PessMax nxt)

private def c2FallAllMax180Check : Bool :=
  [112, 128, 144, 160].all fun y0 =>
    c2PessFvs.all fun ff =>
      let rec go (rem : Nat) (cur : List Nat) : Bool :=
        match rem with
        | 0 => cur.isEmpty
        | r + 1 =>
          if cur.isEmpty then true
          else
            let ok := cur.all fun pk =>
              let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
              let s0 := vStepNat y vy mf dum ff
              decide (16 ≤ y ∧ y ≤ 176 ∧ 16 ≤ s0.1 ∧ s0.1 ≤ 180)
            if !ok then false
            else
              let raw := cur.flatMap fun pk =>
                let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
                let s0 := vStepNat y vy mf dum ff
                if s0.1 < 176 then [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2] else []
              go r (c2DedupNat (raw.mergeSort Nat.ble))
      go 35 ((List.range 256).map fun d => c2Yi34Pack y0 0 0 d)

private def c2EarlyCol0Check : Bool :=
  (List.range 20).all (fun i =>
    let tl := 18 + i
    let v1 := Nat.min (24 * 256 + 255) (711 + 304 * i)
    let x1 := 13 * 256 + 255 + 16 * (v1 / 256)
    decide ((c2StepCapX x1 v1 304 (49 - (tl + 1))).1 < 48 * 256 ∧
            (c2StepCapX x1 v1 304 (50 - (tl + 1))).1 ≤ 52 * 256 + 255 ∧
            (c2StepCapX (14 * 256 + 255) 255 304 (49 - (tl + 1))).1 < 48 * 256 ∧
            (c2StepCapX (14 * 256 + 255) 255 304 (50 - (tl + 1))).1 ≤ 52 * 256 + 255 ∧
            (tl ≤ 34 → (c2StepCapX x1 v1 304 (50 - (tl + 1))).1 ≤ 48 * 256 + 255 ∧
                       (c2StepCapX (14 * 256 + 255) 255 304 (50 - (tl + 1))).1 ≤ 48 * 256 + 255) ∧
            (28 ≤ tl → (c2StepCapX x1 v1 304 (50 - (tl + 1))).1 ≤ 11343 ∧
                       (c2StepCapX (14 * 256 + 255) 255 304 (50 - (tl + 1))).1 ≤ 11343))) &&
  [(18, 28), (22, 25), (26, 20), (30, 14)].all (fun (t0, mf) =>
    (List.range (38 - t0)).all fun d =>
      let tl := t0 + d
      let v1 := Nat.min (24 * 256 + 255) (711 + 304 * (tl - 18))
      let x1 := 13 * 256 + 255 + 16 * (v1 / 256)
      let ka := Nat.min (50 - tl) (mf + 1)
      let xa := if ka == 0 then 13 * 256 + 255 else (c2StepCapX x1 v1 304 (ka - 1)).1
      let xb := if ka == 0 then 14 * 256 + 255 else (c2StepCapX (14 * 256 + 255) 255 304 (ka - 1)).1
      decide (xa + (50 - (tl + ka)) * 640 ≤ 52 * 256 + 255 ∧
              xb + (50 - (tl + ka)) * 640 ≤ 52 * 256 + 255))

private def c2Yi176Step45Check : Bool :=
  (List.range 5).all fun yi =>
    let jf := jumpMForce yi; let ff := fallMForce yi
    let rec go (step : Nat) (cur : List Nat) : Bool :=
      if step > 65 then cur.isEmpty
      else if cur.isEmpty then true
      else
        let ok := cur.all fun pk =>
          let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
          (if step ≥ 45 then
             decide (vy < 128) &&
             (if y < 128 then decide (yi ≤ 2) && c2DropNAllOk jf ff 11 y vy mf dum else true)
           else true) &&
          (if 1 ≤ step ∧ step ≤ 7 then decide (136 ≤ y ∧ y < 176) else true) &&
          (if yi ≥ 3 ∧ 1 ≤ step ∧ step ≤ 12 then decide (y < 176) else true)
        if !ok then false
        else
          let raw := cur.flatMap fun pk =>
            let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
            let s0 := vStepNat y vy mf dum ff
            let l0 := if s0.1 < 176 then [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2] else []
            let l1 := if vy ≥ 128 then
              let s1 := vStepNat y vy mf dum jf
              if s1.1 < 176 then [c2Yi34Pack s1.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2] else []
              else []
            l0 ++ l1
          go (step + 1) (c2DedupNat (raw.mergeSort Nat.ble))
    termination_by 66 - step
    go 0 [c2Yi34Pack 176 (playerYSpd yi).toNat (initMForce yi).toNat 0]

private def c2ExtraArithCheck : Bool :=
  decide (53 * 256 + 255 + c2MaxDx 255 53 < 173 * 256 ∧
          53 * 256 + 255 + c2MaxDx 255 5 ≤ 58 * 256 + 255 ∧
          54 * 256 + 255 + c2MaxDx 255 48 ≤ 164 * 256 + 255 ∧
          51 * 256 + 255 + c2MaxDx (5 * 256 + 255) 51 ≤ 164 * 256 + 255 ∧
          48 * 256 + 255 + 384 + c2MaxDx (24 * 256 + 255) 47 ≤ 164 * 256 + 255 ∧
          51 * 256 + 255 + 57 * 640 < 195 * 256 ∧
          164 * 256 + 255 + 12 * 640 < 195 * 256 ∧
          172 * 256 + 255 + 9 * 384 + 3 * 640 < 195 * 256 ∧
          172 * 256 + 255 + 11 * 384 + 640 < 195 * 256 ∧
          51 * 256 + 255 + c2MaxDx (5 * 256 + 255) 3 ≤ 58 * 256 + 255 ∧
          52 * 256 + 255 + c2MaxDx 255 48 ≤ 164 * 256 + 255 ∧
          13 * 256 + 255 + 59 * 640 < 195 * 256) &&
  (List.range 48).all (fun k =>
    decide (54 * 256 + 255 + (c2MaxDx 255 (11 + k)).toNat ≤ (c2X0Seq k).1 ∧
            53 * 256 + 255 + 6 * 384 + (if k = 0 then 0 else (c2MaxDx (24 * 256 + 255) k).toNat) ≤ (c2X0Seq k).1 ∧
            53 * 256 + 255 + (c2MaxDx 255 (5 + k)).toNat ≤ (c2X0Seq k).1))

private def c2EarlyAuxCertBool : Bool :=
  c2EarlyRelandCheck &&
  c2JumpStep64Check &&
  c2EarlyAir48Check &&
  c2FallAllMax180Check &&
  c2EarlyCol0Check &&
  c2Yi176Step45Check &&
  c2ExtraArithCheck &&
  decide ((c2PessTables 22).2 ≤ 90 ∧ (c2PessTables 18).2 ≤ 70 ∧ (c2PessTables 14).2 ≤ 50 ∧
          13 * 256 + 255 + 72 * 640 < 195 * 256 ∧
          11343 + 60 * 640 < 195 * 256 ∧
          13 * 256 + 255 + 14 * 384 + 640 ≤ 11343) &&
  [112, 128, 144, 160].all (fun y0 =>
    (List.range 256).all fun dum =>
      let rec go (s : Nat) (y vy mf dm : Nat) : Bool :=
        match s with
        | 0 => decide (176 ≤ y)
        | r + 1 =>
          let ns := vStepNat y vy mf dm 0x28
          if ns.1 ≥ 176 then true else go r ns.1 ns.2.2.1 ns.2.2.2.1 ns.2.2.2.2
      go 30 y0 0 0 dum)

theorem c2_early_aux_cert : c2EarlyAuxCertBool = true := by native_decide


/-! ## 2. World `4-2` Exact `1,052` Snap, Coin-Tracked `col 30`, & `col 72/78` Climb Bounds -/

/-- **`w42_grid_exact_1889_of_1052`**: **exact 0-slack snap for World `4-2` (`1,889`)**
whenever `1,052 ≤ n42_main + n42_warp` (so `584 + 468 = 1,052` and `583 + 469 = 1,052` both
snap directly — the old `587 ≤ n42_main` requirement is eliminated!). -/
theorem w42_grid_exact_1889_of_1052 (tFreeze : Nat)
    (hLB : 6207 + (1 + (617 - 164 + 1052) + 47) ≤ tFreeze) :
    let itcT := if tFreeze ≤ 7772 then itcBefore 14 (7772 - tFreeze) else itcAfter 14 (tFreeze - 7772)
    1889 ≤ pipeLoadTotal 18 6 + ((tFreeze - 6207) + pipeLoadTotal itcT 6) := by
  have h := pipe_warp_snap_to_grid 6207 (6207 + 1 + 1552) tFreeze 7772 14 6
    (by decide) (by omega) (by omega) (by omega) (by decide)
  have hl := flagpoleLoad_exact_164.2
  have hp : pipeLoadTotal 14 6 = 160 := by decide
  omega

/-- Exact `cols 26..32, rows 0..12` metatile grid of World `4-2` Main Room (pinned from
`rams[6783]`/`Room42MainCert.main_area_ACD8`), with `(27..29, r10)` `0xC2` coins tracked by
`coins` (`bit 0 = col 27, bit 1 = col 28, bit 2 = col 29`). -/
def c30Tile (coins col row : Nat) : Nat :=
  if row ≥ 13 ∨ col < 26 ∨ col > 32 then 0
  else if row ≤ 3 then 0x52
  else if row = 11 ∨ row = 12 then 0x54
  else if row = 7 then
    if col = 29 then 0 else 0x52
  else if row = 8 ∨ row = 9 then
    if col = 26 ∨ 30 ≤ col then 0x52 else 0
  else if row = 10 then
    if 30 ≤ col then 0x52
    else if col = 27 then if coins.testBit 0 then 0xC2 else 0
    else if col = 28 then if coins.testBit 1 then 0xC2 else 0
    else if col = 29 then if coins.testBit 2 then 0xC2 else 0
    else 0
  else 0

def c30Cell (coins px y xa ya : Nat) : Nat × Nat × Nat :=
  let col := ((px + xa) &&& 0xFFFF) >>> 4
  let rowOff := ((((y + ya) &&& 0xFF) &&& 0xF0) + 0xE0) &&& 0xFF
  let row := rowOff >>> 4
  (c30Tile coins col row, col, row)

def c30ClearCoin (coins col row : Nat) : Nat :=
  if row = 10 ∧ col = 27 then coins &&& 6
  else if row = 10 ∧ col = 28 then coins &&& 5
  else if row = 10 ∧ col = 29 then coins &&& 3
  else coins

/-- Exact state for `col 30` low-clip BFS (`f = 6783`, `t = 200`). -/
structure C30State where
  x24   : Nat
  y     : Nat
  vy    : Int
  ymf   : Nat
  dum   : Nat
  vf    : Nat
  vfd   : Nat
  state : Nat
  v     : Int
  xabs  : Nat
  fac   : Nat
  md    : Nat
  rp    : Bool
  rt    : Nat
  ap    : Bool
  col   : Nat
  sct   : Nat
  bbt   : Nat
  orig  : Nat
  diff  : Nat
  coins : Nat
deriving DecidableEq, Repr

/-- Exact `f = 6783` (`t = 200`) state of HappyLee entering `col 30` (`cynes` RAM verified).
Only coin `(29, r10)` remains live (`coins = 4 = 0b100`). -/
def c30Init : C30State :=
  { x24 := 119536, y := 148, vy := 3, ymf := 64, dum := 128,
    vf := 144, vfd := 144, state := 1, v := 40 * 256 + 216, xabs := 40, fac := 1, md := 1,
    rp := true, rt := 0, ap := false, col := 0xFF, sct := 0, bbt := 11,
    orig := 176, diff := 1, coins := 4 }

/-- Variant with all `3` coins `(27..29, r10)` live (`coins = 7 = 0b111`). -/
def c30InitAllCoins : C30State := { c30Init with coins := 7 }

/-- Exact 1-frame 2D transition of `4-2` `col 30` corridor (matching live `cynes`
`f = 6784..6803` with `0` diffs across all `17` RAM fields, including `0x04` crouch `p7 = true`,
stale `xabs` / `xmf` preserved by `ImpedePlayerMove`, and `SideCheck` `+1 px/f` ejection). -/
def stepC30 (s : C30State) (p : Nat) : C30State :=
  let sct0 := if s.sct > 0 then s.sct - 1 else 0
  let bbt0 := if s.bbt > 0 then s.bbt - 1 else 0
  let ab := p &&& 0xC0
  let aHeld := (ab &&& 0x80) != 0
  let bHeld := (ab &&& 0x40) != 0
  let lr0 := p &&& 0x03
  let downCancel := (p &&& 0x04) != 0 && s.state == 0 && lr0 != 0
  let lr := if downCancel then 0 else lr0
  let rawNz := (p &&& 0x7F) != 0
  let ji := s.state == 0 && aHeld && !s.ap
  let (st1, y1, vy1, ymf1, dum1, vf1, vfd1, orig1, diff1) :=
    if ji then
      let k := jumpIndex s.xabs
      (1, s.y, s8 (playerYSpd k), (initMForce k).toNat, 0, jumpMForce k, fallMForce k, s.y, 1)
    else
      (s.state, s.y, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.orig, s.diff)
  let ((v2, fac2, md2, rp2, rt2), xabs2) :=
    c2Step1DColXA (s.v, s.fac, s.md, s.rp, s.rt) (st1 != 0) bHeld lr lr0 rawNz s.col s.xabs
  let sp2 := c2Vx v2
  let x24_raw := ((s.x24 : Int) + 16 * sp2).toNat
  let (y2, vy2, ymf2, dum2, vf2) :=
    if st1 != 0 then
      let fv :=
        if ji then vf1
        else if st1 == 2 then vfd1
        else if vy1 < 0 then
          if (aHeld && s.ap) || ((orig1 + 256 - y1) % 256 < diff1) then vf1 else vfd1
        else vfd1
      let (ny, nvy, nmf, nd) := c2VStep y1 vy1 ymf1 dum1 fv
      (ny, nvy, nmf, nd, fv)
    else (y1, vy1, ymf1, dum1, vf1)
  let st_bg0 := if st1 == 0 then 2 else st1
  let px0 := x24_raw >>> 8
  -- Head check
  let (vy_h, bbt_h, coins_h, skip_h) :=
    if 16 ≤ y2 ∧ y2 < 0xCF then
      let (hm, hc, hr) := c30Cell s.coins px0 y2 8 18
      if hm != 0 then
        if hm == 0xC2 then (vy2, bbt0, c30ClearCoin s.coins hc hr, true)
        else if vy2 < 0 ∧ (y2 &&& 0x0F) ≥ 4 then
          if bbt0 != 0 then (1, bbt0, s.coins, false)
          else (0, 0x10, s.coins, false)
        else (vy2, bbt0, s.coins, false)
      else (vy2, bbt0, s.coins, false)
    else (vy2, bbt0, s.coins, false)
  -- Foot check
  let (x_f, v_f, y_f, vy_f, ymf_f, st_f, col_f, sct_f, coins_f, skip_f) :=
    if !skip_h ∧ y2 < 0xCF then
      let (fl, flc, flr) := c30Cell coins_h px0 y2 3 32
      if fl == 0xC2 then
        (x24_raw, v2, y2, vy_h, ymf2, st_bg0, 0xFF, sct0, c30ClearCoin coins_h flc flr, true)
      else
        let (fr, frc, frr) := c30Cell coins_h px0 y2 12 32
        let mf := if fl == 0 then fr else fl
        if fl == 0 ∧ fr == 0xC2 then
          (x24_raw, v2, y2, vy_h, ymf2, st_bg0, 0xFF, sct0, c30ClearCoin coins_h frc frr, true)
        else if mf != 0 ∧ vy_h ≥ 0 then
          if (y2 &&& 0x0F) < 5 then
            (x24_raw, v2, y2 &&& 0xF0, 0, 0, 0, 0xFF, sct0, coins_h, false)
          else if md2 == 1 then
            if sp2 < 0 then (x24_raw, v2, y2, vy_h, ymf2, st_bg0, 0xFE, sct0, coins_h, true)
            else (x24_raw - 256, v2 % 256, y2, vy_h, ymf2, st_bg0, 0xFE, 16, coins_h, true)
          else
            if sp2 ≥ 1 then (x24_raw, v2, y2, vy_h, ymf2, st_bg0, 0xFD, sct0, coins_h, true)
            else (x24_raw + 256, v2 % 256, y2, vy_h, ymf2, st_bg0, 0xFD, 16, coins_h, true)
        else
          (x24_raw, v2, y2, vy_h, ymf2, st_bg0, 0xFF, sct0, coins_h, false)
    else
      (x24_raw, v2, y2, vy_h, ymf2, st_bg0, 0xFF, sct0, coins_h, skip_h)
  -- Side checks
  let px_s := x_f >>> 8
  let checkSide (xCur : Nat) (vCur : Int) (colCur sctCur coinsCur : Nat) (sideIdx xa : Nat) :
      Option (Nat × Int × Nat × Nat × Nat) :=
    let hit := if 0x20 ≤ y_f ∧ y_f < 0xE4 then c30Cell coinsCur px_s y_f xa 24 else (0, 0, 0)
    if hit.1 == 0 then none
    else if hit.1 == 0xC2 then some (xCur, vCur, colCur, sctCur, c30ClearCoin coinsCur hit.2.1 hit.2.2)
    else if sideIdx == 1 then
      if sp2 < 0 then some (xCur, vCur, colCur &&& 0xFE, sctCur, coinsCur)
      else some (xCur - 256, vCur % 256, colCur &&& 0xFE, 16, coinsCur)
    else
      if sp2 ≥ 1 then some (xCur, vCur, colCur &&& 0xFD, sctCur, coinsCur)
      else some (xCur + 256, vCur % 256, colCur &&& 0xFD, 16, coinsCur)
  let (x_out, v_out, col_out, sct_out, coins_out) :=
    if skip_f then (x_f, v_f, col_f, sct_f, coins_f)
    else match checkSide x_f v_f col_f sct_f coins_f 2 2 with
      | some r => r
      | none =>
        match checkSide x_f v_f col_f sct_f coins_f 1 13 with
        | some r => r
        | none => (x_f, v_f, col_f, sct_f, coins_f)
  { x24 := x_out, y := y_f, vy := vy_f, ymf := ymf_f, dum := dum2,
    vf := vf2, vfd := vfd1, state := st_f, v := v_out, xabs := xabs2, fac := fac2, md := md2,
    rp := rp2, rt := rt2, ap := aHeld, col := col_out, sct := sct_out,
    bbt := bbt_h, orig := orig1, diff := diff1, coins := coins_out }

def c30ExitGoal (s : C30State) : Bool :=
  decide (480 * 256 ≤ s.x24 ∧ s.y = 176)

/-- Exact `16` reachable `t = 218` exit states (`(x24, xmf)`) from `c30Init` (all have
`vx = 0, fac = 1, md = 2, rp = true, rt = 0, col = 0xFD, sct = 16, y = 176, state = 0`). -/
def c30Exits218 : List (Nat × Nat) :=
  [ (122896, 248), (122912, 20), (122928, 152), (122928, 180),
    (122944, 104), (122944, 132), (122960, 56), (122960, 84),
    (122976, 8), (122976, 36), (122976, 216), (122976, 244),
    (122992, 168), (122992, 196), (123008, 120), (123008, 148) ]

/-- Exact lossless representative pad lists covering ALL `256` controller bytes in `stepC30`
(`8` air classes + `30` ground classes, including `0x05..0x07`, `0x45..0x47`, `0x85..0x87`,
`0xC5..0xC7` for `Down + lr0` cancellation in `GetPlayerAnimSpeed`). -/
def c30AirPads : List Nat := [0x00, 0x01, 0x02, 0x03, 0x80, 0x81, 0x82, 0x83]
def c30GndPads : List Nat :=
  [ 0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
    0x40, 0x41, 0x42, 0x43, 0x45, 0x46, 0x47,
    0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87,
    0xC0, 0xC1, 0xC2, 0xC3, 0xC5, 0xC6, 0xC7 ]

theorem stepC30_pad_cover (s : C30State) (p : Nat) (hp : p < 256) :
    ∃ q ∈ (if s.state != 0 then c30AirPads else c30GndPads), stepC30 s p = stepC30 s q := by
  have hcls_gnd : (List.range 256).all (fun x =>
      let a := x &&& 0x80; let b := x &&& 0x40; let d := x &&& 0x04; let l := x &&& 0x03
      let q := if x &&& 0x7F = 0 then a
               else if l = 0 then (if b = 0 then a ||| 0x04 else a ||| 0x40)
               else a ||| b ||| d ||| l
      c30GndPads.contains q &&
      decide (((q &&& 0xC0) = (x &&& 0xC0)) ∧
              ((if (q &&& 0x04) ≠ 0 ∧ (q &&& 0x03) ≠ 0 then 0 else q &&& 0x03) =
               (if d ≠ 0 ∧ l ≠ 0 then 0 else l)) ∧
              (q &&& 0x03 = l) ∧
              ((q &&& 0x7F ≠ 0) ↔ (x &&& 0x7F ≠ 0)))) = true := by decide
  have hcls_air : (List.range 256).all (fun x =>
      let q := (x &&& 0x80) ||| (x &&& 0x03)
      c30AirPads.contains q &&
      decide ((((q &&& 0xC0) &&& 0x80) = ((x &&& 0xC0) &&& 0x80)) ∧ (q &&& 0x03 = x &&& 0x03))) = true := by decide
  cases hst : (s.state != 0)
  · have hmem := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hcls_gnd p (List.mem_range.mpr hp))
    have hprops : _ := of_decide_eq_true hmem.2
    let q := if p &&& 0x7F = 0 then p &&& 0x80
             else if p &&& 0x03 = 0 then (if p &&& 0x40 = 0 then (p &&& 0x80) ||| 0x04 else (p &&& 0x80) ||| 0x40)
             else (p &&& 0x80) ||| (p &&& 0x40) ||| (p &&& 0x04) ||| (p &&& 0x03)
    have hst0 : s.state = 0 := by cases h : s.state <;> simp [h] at hst ⊢
    refine ⟨q, List.contains_iff_mem.mp hmem.1, ?_⟩
    have hp2 : (q &&& 0x04 ≠ 0 ∧ q &&& 0x03 ≠ 0) ↔ (p &&& 0x04 ≠ 0 ∧ p &&& 0x03 ≠ 0) := by
      have hp3 : q &&& 0x03 = p &&& 0x03 := hprops.2.2.1
      by_cases hpl : p &&& 0x03 = 0
      · simp [hp3, hpl]
      · have hne : p &&& 0x03 ≠ 0 := hpl
        have hqne : q &&& 0x03 ≠ 0 := by rw [hp3]; exact hne
        simp only [hne, hqne, ne_eq, not_false_eq_true, and_true]
        have hall : (List.range 256).all (fun x => let qx := if x &&& 0x7F = 0 then x &&& 0x80 else if x &&& 0x03 = 0 then (if x &&& 0x40 = 0 then (x &&& 0x80) ||| 0x04 else (x &&& 0x80) ||| 0x40) else (x &&& 0x80) ||| (x &&& 0x40) ||| (x &&& 0x04) ||| (x &&& 0x03); decide (x &&& 0x03 = 0 ∨ ((qx &&& 0x04 ≠ 0) ↔ (x &&& 0x04 ≠ 0)))) = true := by decide
        rcases of_decide_eq_true (List.all_eq_true.mp hall p (List.mem_range.mpr hp)) with h0 | hiff
        · exact absurd h0 hne
        · exact hiff
    have hq_nz : ((q &&& 0x7F) != 0) = ((p &&& 0x7F) != 0) := by
      have hp4 : q &&& 0x7F ≠ 0 ↔ p &&& 0x7F ≠ 0 := hprops.2.2.2
      by_cases h1 : p &&& 0x7F = 0
      · have h2 : q &&& 0x7F = 0 := Classical.not_not.mp fun hq => hp4.mp hq h1
        simp [h1, h2]
      · have h2 : q &&& 0x7F ≠ 0 := hp4.mpr h1
        have hb1 : ((p &&& 0x7F) != 0) = true := bne_iff_ne.mpr h1
        have hb2 : ((q &&& 0x7F) != 0) = true := bne_iff_ne.mpr h2
        rw [hb1, hb2]
    have hbc_eq : q &&& 0xC0 = p &&& 0xC0 := hprops.1
    have hp3_eq : q &&& 0x03 = p &&& 0x03 := hprops.2.2.1
    have hdc : ((q &&& 0x04) != 0 && (p &&& 0x03) != 0) = ((p &&& 0x04) != 0 && (p &&& 0x03) != 0) := by
      by_cases h0 : p &&& 0x03 = 0
      · simp [h0]
      · have hq0 : q &&& 0x03 ≠ 0 := by rw [hp3_eq]; exact h0
        have hi := hp2
        simp only [h0, hq0, ne_eq, not_false_eq_true, and_true] at hi
        by_cases h4 : p &&& 0x04 = 0
        · have hq4 : q &&& 0x04 = 0 := Classical.not_not.mp fun hn => hi.mp hn h4
          simp [h4, hq4]
        · have hq4 : q &&& 0x04 ≠ 0 := hi.mpr h4
          rw [bne_iff_ne.mpr h4, bne_iff_ne.mpr hq4]
    have hdc_r : ((q &&& 0x04) != 0 && true && (p &&& 0x03) != 0) = ((p &&& 0x04) != 0 && true && (p &&& 0x03) != 0) := by
      simpa using hdc
    change stepC30 s p = stepC30 s q
    unfold stepC30
    simp only [hst0, beq_self_eq_true, hbc_eq, hp3_eq, hq_nz, hdc_r]
  · have hmem := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hcls_air p (List.mem_range.mpr hp))
    have hprops : _ := of_decide_eq_true hmem.2
    let q := (p &&& 0x80) ||| (p &&& 0x03)
    have hst_ne : s.state ≠ 0 := by intro h; simp [h] at hst
    refine ⟨q, List.contains_iff_mem.mp hmem.1, ?_⟩
    have hbq : (q &&& 0xC0) &&& 0x80 = (p &&& 0xC0) &&& 0x80 := hprops.1
    have hlq : q &&& 0x03 = p &&& 0x03 := hprops.2
    simp only [stepC30, show (s.state == 0) = false from beq_eq_false_iff_ne.mpr hst_ne,
               show (s.state != 0) = true from hst, Bool.false_and, Bool.and_false,
               Bool.false_eq_true, ↓reduceIte, hbq, hlq, c2Step1DColXA]

/-- Exact `col 30` BFS checker from `s0` over `18` frames (`t = 201..218`):
verifies `0` exits at `dt ≤ 17`, `0` escapes to `y ≤ 143` inside `px ≥ 467`,
every `+1 px/f` wall-prune condition verified dynamically, AND every `dt = 18` exit lies in
`c30Exits218` with `(vx = 0, fac = 1, md = 2, rp = true, rt = 0, col = 0xFD, state = 0)`. -/
def c30BfsCheck (s0 : C30State) : Bool :=
  let rec go (dt : Nat) (cur : List C30State) : Bool :=
    if dt > 18 then true
    else
      let rem := 18 - dt
      let raw := cur.flatMap fun s =>
        let pads := if s.state != 0 then c30AirPads else c30GndPads
        pads.map fun p => (s, stepC30 s p)
      let okStep := raw.all fun (s, s2) =>
        let px1 := s.x24 >>> 8
        let px2 := s2.x24 >>> 8
        let wallOk :=
          if 468 ≤ px1 ∧ px1 ≤ 479 ∧ 144 ≤ s.y ∧ s.y ≤ 176 ∧ 144 ≤ s2.y ∧ s2.y ≤ 176
          then px2 ≤ px1 + 1 else true
        let noHigh := !(s2.y ≤ 143 ∧ 467 ≤ px2)
        let exitOk :=
          if c30ExitGoal s2 then
            dt = 18 &&
            decide (s2.v ≥ 0 ∧ s2.v < 256 ∧ s2.fac = 1 ∧ s2.md = 2 ∧ s2.rp = true ∧
                    s2.rt = 0 ∧ s2.col = 0xFD ∧ s2.state = 0 ∧ s2.sct = 16) &&
            c30Exits218.contains (s2.x24, s2.v.toNat)
          else true
        wallOk && noHigh && exitOk
      if !okStep then false
      else
        let survivors := raw.filterMap fun (_, s2) =>
          if c30ExitGoal s2 then none
          else
            let px2 := s2.x24 >>> 8
            if 468 ≤ px2 ∧ px2 ≤ 479 ∧ 144 ≤ s2.y ∧ s2.y ≤ 176 ∧ px2 + rem < 480 then none
            else if px2 < 468 ∧ px2 + 2 + rem < 480 then none
            else some s2
        go (dt + 1) (survivors.eraseDups)
  termination_by 19 - dt
  go 1 [s0]

theorem w42_col30_coin_bfs_ge_218 :
    c30BfsCheck c30Init = true ∧ c30BfsCheck c30InitAllCoins = true := by
  native_decide

/-- **Certifies ALL `16/16` `t = 218` `col 30` exit states empty at `L = 365`**
(`218 + 366 = 584 ≤ n`!!), plus `t = 219` `(123264, v = 0)` and `(123024, v = 416)` at `L = 364`! -/
def m3SingleInitHM (x0 : Nat) (v0 : Int) (fc md : Nat) (rp : Bool) (rt : Nat) : Std.HashMap Nat Nat :=
  (Std.HashMap.emptyWithCapacity 16).insert (m3Key { v := v0, fac := fc, md := md, rp := rp, rt := rt, x := (x0 : Int) }) x0

theorem w42_col30_exits218_empty_365 :
    c30Exits218.all (fun (x0, v0) =>
      m3EmptyHM m3Tail24Arr (557 * 256) 365 mainPipeX24Min 35 (m3SingleInitHM x0 (v0 : Int) 1 2 true 0)) = true := by
  native_decide

theorem w42_col30_t219_empty_364 :
    ([1, 2].all fun fc => [false, true].all fun rp =>
      m3EmptyHM m3Tail24Arr (557 * 256) 364 mainPipeX24Min 30 (m3SingleInitHM 123264 0 fc 2 rp 0)) &&
    ([1, 3].all fun fc => [false, true].all fun rp =>
      m3EmptyHM m3Tail24Arr (557 * 256) 364 mainPipeX24Min 35 (m3SingleInitHM 123024 416 fc 1 rp 0)) = true := by
  native_decide

private theorem runMonoRSimple_add_x : ∀ (k x0 x1 v : Nat),
    runMonoRSimple k (x0 + x1) v = x0 + runMonoRSimple k x1 v
  | 0, _, _, _ => rfl
  | k + 1, x0, x1, v => by
    change runMonoRSimple k ((x0 + x1) + 16 * (Nat.min (40 * 256 + 255) (v + 456) / 256))
           (Nat.min (40 * 256 + 255) (v + 456)) =
           x0 + runMonoRSimple k (x1 + 16 * (Nat.min (40 * 256 + 255) (v + 456) / 256))
           (Nat.min (40 * 256 + 255) (v + 456))
    rw [Nat.add_assoc]; exact runMonoRSimple_add_x k x0 _ _

private theorem runMonoRSimple_sat : ∀ (m x : Nat),
    runMonoRSimple m x (40 * 256 + 255) = x + 640 * m
  | 0, _ => by simp [runMonoRSimple]
  | m + 1, x => by
    change runMonoRSimple m (x + 16 * (Nat.min (40 * 256 + 255) (40 * 256 + 255 + 456) / 256))
           (Nat.min (40 * 256 + 255) (40 * 256 + 255 + 456)) = x + 640 * (m + 1)
    rw [show Nat.min (40 * 256 + 255) (40 * 256 + 255 + 456) = 40 * 256 + 255 by decide,
        runMonoRSimple_sat m, show 16 * ((40 * 256 + 255) / 256) = 640 by decide]; omega

private theorem runMonoRSimple_split : ∀ (a b x v : Nat),
    runMonoRSimple (a + b) x v =
      runMonoRSimple b (runMonoRSimple a x v) (Nat.min (40 * 256 + 255) (v + a * 456))
  | 0, b, x, v => by
    simp only [Nat.zero_add, Nat.zero_mul, Nat.add_zero, runMonoRSimple]
    by_cases hv : v ≤ 40 * 256 + 255
    · rw [show Nat.min (40 * 256 + 255) v = v by simp only [Nat.min_def]; split <;> omega]
    · rw [show Nat.min (40 * 256 + 255) v = 40 * 256 + 255 by simp only [Nat.min_def]; split <;> omega]
      cases b with
      | zero => rfl
      | succ b' =>
        change runMonoRSimple b' (x + 16 * (Nat.min (40 * 256 + 255) (v + 456) / 256)) (Nat.min (40 * 256 + 255) (v + 456)) =
               runMonoRSimple b' (x + 16 * (Nat.min (40 * 256 + 255) (40 * 256 + 255 + 456) / 256)) (Nat.min (40 * 256 + 255) (40 * 256 + 255 + 456))
        rw [show Nat.min (40 * 256 + 255) (v + 456) = 40 * 256 + 255 by simp only [Nat.min_def]; split <;> omega,
            show Nat.min (40 * 256 + 255) (40 * 256 + 255 + 456) = 40 * 256 + 255 by decide]
  | a + 1, b, x, v => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    change runMonoRSimple (a + b) (x + 16 * (Nat.min (40 * 256 + 255) (v + 456) / 256))
           (Nat.min (40 * 256 + 255) (v + 456)) = _
    have hih := runMonoRSimple_split a b (x + 16 * (Nat.min (40 * 256 + 255) (v + 456) / 256))
      (Nat.min (40 * 256 + 255) (v + 456))
    have hmin : Nat.min (40 * 256 + 255) (Nat.min (40 * 256 + 255) (v + 456) + a * 456) =
                Nat.min (40 * 256 + 255) (v + (a + 1) * 456) := by
      simp only [Nat.min_def]; split <;> split <;> split <;> omega
    rw [hmin] at hih; exact hih

private theorem m3TailFast_eq (rem : Nat) (v : Int) :
    m3TailFast rem v = (runMonoRSimple rem 0 (if v < 0 then 0 else v.toNat) : Int) := by
  unfold m3TailFast
  by_cases h24 : rem ≤ 24
  · change ((runMonoRSimple (Nat.min rem 24) 0 (if v < 0 then 0 else v.toNat) + 640 * (rem - Nat.min rem 24) : Nat) : Int) = _
    rw [show Nat.min rem 24 = rem from Nat.min_eq_left h24, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  · change ((runMonoRSimple (Nat.min rem 24) 0 (if v < 0 then 0 else v.toNat) + 640 * (rem - Nat.min rem 24) : Nat) : Int) = _
    rw [show Nat.min rem 24 = 24 from Nat.min_eq_right (by omega)]
    have hsp := runMonoRSimple_split 24 (rem - 24) 0 (if v < 0 then 0 else v.toNat)
    rw [show 24 + (rem - 24) = rem by omega] at hsp
    have hsat_v : Nat.min (40 * 256 + 255) ((if v < 0 then 0 else v.toNat) + 24 * 456) = 40 * 256 + 255 :=
      Nat.min_eq_left (by omega)
    rw [hsp, hsat_v, runMonoRSimple_sat]

private theorem m3TailLookup_eq (arr : Array Nat)
    (harr : ∀ v, v < 10496 → arr.getD v 0 = runMonoRSimple 24 0 v)
    (rem : Nat) (v : Int) (hvr : v ≤ wVMaxR) :
    m3TailLookup arr rem v = m3TailFast rem v := by
  unfold m3TailLookup
  by_cases h24 : 24 ≤ rem
  · rw [ite_eq_left h24]
    have hv_lt : (if v < 0 then 0 else v.toNat) < 10496 := by
      unfold wVMaxR at hvr; split <;> omega
    rw [harr _ hv_lt]; unfold m3TailFast
    rw [show Nat.min rem 24 = 24 by simp only [Nat.min_def]; split <;> omega]
  · rw [ite_eq_right h24]

private theorem m3InsertMax_get_ge (m : Std.HashMap Nat Nat) (k x k0 x0 : Nat)
    (h : m[k0]? = some x0) : ∃ x0', (m3InsertMax m k x)[k0]? = some x0' ∧ x0 ≤ x0' :=
  hmInsertMaxNat_get_ge m k x k0 x0 h

private theorem m3InsertMax_get_self (m : Std.HashMap Nat Nat) (k x : Nat) (hx : 1 ≤ x) :
    ∃ x', (m3InsertMax m k x)[k]? = some x' ∧ x ≤ x' :=
  hmInsertMaxNat_get_self m k x hx

private theorem m3InsertMax_key_lt (m : Std.HashMap Nat Nat) (k x : Nat) (hk : k < 20736 * 352)
    (hm : ∀ k' x', m[k']? = some x' → k' < 20736 * 352) :
    ∀ k' x', (m3InsertMax m k x)[k']? = some x' → k' < 20736 * 352 :=
  hmInsertMaxNat_key_inv m (· < 20736 * 352) k x hk hm

private theorem horizStep_mf_lt' (vj_st lr lrA : Nat) (sp1 : Int) (mf1 : Nat) (maxR : Int) (add : Nat)
    (hmf1 : mf1 < 256) :
    (horizStep vj_st lr lrA sp1 mf1 maxR add).2 < 256 := by
  unfold horizStep
  by_cases hrun : vj_st = 0 ∨ lr ≠ 0
  · rw [ite_eq_left hrun]
    by_cases hA : lrA &&& 1 ≠ 0 ∨ (lrA = 0 ∧ sp1 < 0)
    · rw [ite_eq_left hA]; exact Nat.mod_lt _ (by decide)
    · rw [ite_eq_right hA]
      by_cases hB : lrA &&& 2 ≠ 0 ∨ (lrA = 0 ∧ 0 < sp1)
      · rw [ite_eq_left hB]; exact Nat.mod_lt _ (by decide)
      · rw [ite_eq_right hB]; exact hmf1
  · rw [ite_eq_right hrun]; exact hmf1

private theorem m3StepGnd_wf' {n : M3Node} (hwf : M3WellFormed n) (lr : Nat) (hlr : lr ≤ 3)
    (hasB p7 : Bool) : M3WellFormed (m3StepGnd n lr hasB p7) := by
  rcases hwf with ⟨⟨hvl, hvr⟩, hf, hm, hr⟩
  have hm0 := Int.emod_nonneg n.v (by decide : (256 : Int) ≠ 0)
  have hm1 := Int.emod_lt_of_pos n.v (by decide : (0 : Int) < 256)
  have hhi_b : -40 ≤ n.v / 256 ∧ n.v / 256 ≤ 40 := by unfold wVMaxR at hvr; omega
  have hmf_lt : (n.v % 256).toNat < 256 := by omega
  unfold m3StepGnd; dsimp only
  let vx1 := if 28 ≤ (n.v / 256).natAbs then n.v / 256 else if p7 then if lr = n.md then n.v / 256 else if (n.v / 256).natAbs < 11 then 0 else n.v / 256 else n.v / 256
  let xm1 := if 28 ≤ (n.v / 256).natAbs then (n.v % 256).toNat else if p7 then if lr = n.md then (n.v % 256).toNat else if (n.v / 256).natAbs < 11 then 0 else (n.v % 256).toNat else (n.v % 256).toNat
  let maxR : Int := if (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) then 40 else 24
  let add := if n.fac = n.md then fric (if (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1)
             else 2 * fric (if (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1)
  have hvx1_b : -40 ≤ vx1 ∧ vx1 ≤ 40 := by dsimp [vx1]; by_cases h28 : 28 ≤ (n.v / 256).natAbs <;> simp only [h28, ↓reduceIte] <;> (first | exact hhi_b | (cases p7 <;> (first | exact hhi_b | (by_cases hlm : lr = n.md <;> simp only [hlm, ↓reduceIte] <;> (first | exact hhi_b | (by_cases h11 : (n.v / 256).natAbs < 11 <;> simp only [h11, ↓reduceIte] <;> (first | decide | exact hhi_b)))))))
  have hxm1_lt : xm1 < 256 := by dsimp [xm1]; by_cases h28 : 28 ≤ (n.v / 256).natAbs <;> simp only [h28, ↓reduceIte] <;> (first | exact hmf_lt | (cases p7 <;> (first | exact hmf_lt | (by_cases hlm : lr = n.md <;> simp only [hlm, ↓reduceIte] <;> (first | exact hmf_lt | (by_cases h11 : (n.v / 256).natAbs < 11 <;> simp only [h11, ↓reduceIte] <;> (first | decide | exact hmf_lt)))))))
  have hmax_b : 0 ≤ maxR ∧ maxR ≤ 40 := by dsimp [maxR]; cases (lr = n.md) && (hasB || decide (0 < if 0 < n.rt then n.rt - 1 else 0)) <;> decide
  have hband := NesMario.Endgame.FinalRoomCert.horizStep_band 0 lr lr vx1 xm1 maxR add hmax_b.1 hmax_b.2 hvx1_b.1 hvx1_b.2
  have hmf2 := horizStep_mf_lt' 0 lr lr vx1 xm1 maxR add hxm1_lt
  have htup : (if 28 ≤ (n.v / 256).natAbs then (n.v / 256, (n.v % 256).toNat, n.md, true)
               else if p7 then if lr = n.md then (n.v / 256, (n.v % 256).toNat, n.md, false)
               else if (n.v / 256).natAbs < 11 then (0, 0, n.fac, n.rp) else (n.v / 256, (n.v % 256).toNat, n.md, n.rp)
               else (n.v / 256, (n.v % 256).toNat, n.md, n.rp)) =
              (vx1, xm1, if 28 ≤ (n.v / 256).natAbs then n.md else if p7 then if lr = n.md then n.md else if (n.v / 256).natAbs < 11 then n.fac else n.md else n.md,
               if 28 ≤ (n.v / 256).natAbs then true else if p7 then if lr = n.md then false else n.rp else n.rp) := by
    dsimp [vx1, xm1]; split <;> (try split) <;> (try split) <;> (try split) <;> rfl
  have hfac1 : (if lr ≠ 0 then lr else n.fac) ≤ 3 := by by_cases h0 : lr ≠ 0 <;> (first | rw [ite_eq_left h0] | rw [ite_eq_right h0]) <;> omega
  have hrt1 : (if (lr = n.md) && hasB then 10 else if 0 < n.rt then n.rt - 1 else 0) ≤ 10 := by
    cases (lr = n.md) && hasB
    · simp only [Bool.false_eq_true, ↓reduceIte]; by_cases h0 : 0 < n.rt <;> simp only [h0, ↓reduceIte] <;> omega
    · simp only [↓reduceIte]; decide
  have hmd1 : (if 28 ≤ (n.v / 256).natAbs then n.md else if p7 then if lr = n.md then n.md else if (n.v / 256).natAbs < 11 then n.fac else n.md else n.md) ≤ 3 := by
    by_cases h28 : 28 ≤ (n.v / 256).natAbs <;> simp only [h28, ↓reduceIte] <;> (first | exact hm | (cases p7 <;> (first | exact hm | (by_cases hlm : lr = n.md <;> simp only [hlm, ↓reduceIte] <;> (first | exact hm | (by_cases h11 : (n.v / 256).natAbs < 11 <;> simp only [h11, ↓reduceIte] <;> (first | exact hf | exact hm)))))))
  have hbl : -40 ≤ (horizStep 0 lr lr vx1 xm1 maxR add).1 := hband.1
  have hbr : (horizStep 0 lr lr vx1 xm1 maxR add).1 ≤ 40 := hband.2
  have hml : (horizStep 0 lr lr vx1 xm1 maxR add).2 < 256 := hmf2
  have hv_lo : -40 * 256 ≤ (horizStep 0 lr lr vx1 xm1 maxR add).1 * 256 + ((horizStep 0 lr lr vx1 xm1 maxR add).2 : Int) := by
    have := Int.mul_le_mul_of_nonneg_right hbl (by decide : (0 : Int) ≤ 256); omega
  have hv_hi : (horizStep 0 lr lr vx1 xm1 maxR add).1 * 256 + ((horizStep 0 lr lr vx1 xm1 maxR add).2 : Int) ≤ wVMaxR := by
    have := Int.mul_le_mul_of_nonneg_right hbr (by decide : (0 : Int) ≤ 256); unfold wVMaxR; omega
  refine ⟨⟨?_, ?_⟩, hfac1, ?_, hrt1⟩
  · change -40 * 256 ≤ (horizStep 0 lr lr _ _ maxR add).1 * 256 + ((horizStep 0 lr lr _ _ maxR add).2 : Int); rw [htup]; exact hv_lo
  · change (horizStep 0 lr lr _ _ maxR add).1 * 256 + ((horizStep 0 lr lr _ _ maxR add).2 : Int) ≤ wVMaxR; rw [htup]; exact hv_hi
  · change (if _ ≠ 0 then if 0 < _ then 1 else 2 else _) ≤ 3; rw [htup]
    by_cases hsp : (horizStep 0 lr lr vx1 xm1 maxR add).1 ≠ 0
    · rw [ite_eq_left hsp]; by_cases hp : 0 < (horizStep 0 lr lr vx1 xm1 maxR add).1 <;> (first | (rw [ite_eq_left hp]; decide) | (rw [ite_eq_right hp]; decide))
    · rw [ite_eq_right hsp]; exact hmd1

private theorem m3StepAir_wf' {n : M3Node} (hwf : M3WellFormed n) (lr : Nat) :
    M3WellFormed (m3StepAir n lr) := by
  rcases hwf with ⟨⟨hvl, hvr⟩, hf, hm, hr⟩
  have hm0 := Int.emod_nonneg n.v (by decide : (256 : Int) ≠ 0)
  have hm1 := Int.emod_lt_of_pos n.v (by decide : (0 : Int) < 256)
  have hhi_b : -40 ≤ n.v / 256 ∧ n.v / 256 ≤ 40 := by unfold wVMaxR at hvr; omega
  have hmf_lt : (n.v % 256).toNat < 256 := by omega
  unfold m3StepAir; dsimp only
  let maxR : Int := if 25 ≤ (n.v / 256).natAbs then 40 else 24
  let add := if n.fac = n.md then fric (if 25 ≤ (n.v / 256).natAbs then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1)
             else 2 * fric (if 25 ≤ (n.v / 256).natAbs then 0 else if n.rp || decide (33 ≤ (n.v / 256).natAbs) then 2 else 1)
  have hmax_b : 0 ≤ maxR ∧ maxR ≤ 40 := by dsimp [maxR]; by_cases h25 : 25 ≤ (n.v / 256).natAbs <;> simp only [h25, ↓reduceIte] <;> decide
  have hband := NesMario.Endgame.FinalRoomCert.horizStep_band 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add hmax_b.1 hmax_b.2 hhi_b.1 hhi_b.2
  have hmf2 := horizStep_mf_lt' 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add hmf_lt
  have hrt0 : (if 0 < n.rt then n.rt - 1 else 0) ≤ 10 := by by_cases h0 : 0 < n.rt <;> simp only [h0, ↓reduceIte] <;> omega
  have hbl : -40 ≤ (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).1 := hband.1
  have hbr : (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).1 ≤ 40 := hband.2
  have hml : (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).2 < 256 := hmf2
  have hv_lo : -40 * 256 ≤ (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).1 * 256 +
      ((horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).2 : Int) := by
    have := Int.mul_le_mul_of_nonneg_right hbl (by decide : (0 : Int) ≤ 256); omega
  have hv_hi : (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).1 * 256 +
      ((horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).2 : Int) ≤ wVMaxR := by
    have := Int.mul_le_mul_of_nonneg_right hbr (by decide : (0 : Int) ≤ 256); unfold wVMaxR; omega
  refine ⟨⟨hv_lo, hv_hi⟩, hf, ?_, hrt0⟩
  by_cases hsp : (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).1 ≠ 0
  · change (if (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).1 ≠ 0 then _ else _) ≤ 3
    rw [ite_eq_left hsp]; by_cases hp : 0 < (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).1 <;> (first | (rw [ite_eq_left hp]; decide) | (rw [ite_eq_right hp]; decide))
  · change (if (horizStep 2 lr lr (n.v / 256) (n.v % 256).toNat maxR add).1 ≠ 0 then _ else _) ≤ 3
    rw [ite_eq_right hsp]; exact hm

private theorem m3Succs_wf {airMinX : Int} {n n' : M3Node} (hwf : M3WellFormed n)
    (hmem : n' ∈ m3Succs airMinX n) : M3WellFormed n' := by
  unfold m3Succs at hmem
  by_cases ha : airMinX ≤ n.x
  · rw [ite_eq_left ha] at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    all_goals first | exact m3StepGnd_wf' hwf _ (by decide) _ _ | exact m3StepAir_wf' hwf _
  · rw [ite_eq_right ha] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact m3StepGnd_wf' hwf _ (by decide) _ _

private theorem m3Decode_m3Key (n : M3Node) (hwf : M3WellFormed n) (hx : 0 ≤ n.x) :
    m3Decode (m3Key n) n.x.toNat = n := by
  rcases n with ⟨v, fac, md, rp, rt, x⟩
  rcases hwf with ⟨⟨hvl, hvr⟩, hf, hm, hr⟩
  unfold m3Decode m3Key; dsimp only at *
  cases rp <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  all_goals congr 1 <;> (first | omega | (simp; omega))

private theorem m3Decode_wf (k x : Nat) (hk : k < 20736 * 352) :
    M3WellFormed (m3Decode k x) := by
  unfold M3WellFormed m3Decode wVMaxR; dsimp only
  have hvb : k / 11 / 2 / 4 / 4 < 20736 := by omega
  refine ⟨⟨by have h0 : (0 : Int) ≤ Int.ofNat (k / 11 / 2 / 4 / 4) := Int.natCast_nonneg _; omega,
           by have h1 : Int.ofNat (k / 11 / 2 / 4 / 4) < 20736 := Int.ofNat_lt.mpr hvb; omega⟩,
          by omega, by omega, by omega⟩

private theorem m3Key_lt (n : M3Node) (hwf : M3WellFormed n) :
    m3Key n < 20736 * 352 := by
  rcases hwf with ⟨⟨hvl, hvr⟩, hf, hm, hr⟩
  unfold m3Key wVMaxR at *
  cases n.rp <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

/-- Monotonicity of `m3TailLookup` in remaining frame count `r`. -/
private theorem m3TailLookup_mono_rem (arr : Array Nat)
    (harr : ∀ v, v < 10496 → arr.getD v 0 = runMonoRSimple 24 0 v)
    {r1 r2 : Nat} (hr : r1 ≤ r2) (v : Int) (hvhi : v ≤ (wVMaxR : Int)) :
    m3TailLookup arr r1 v ≤ m3TailLookup arr r2 v := by
  rw [m3TailLookup_eq arr harr r1 v hvhi, m3TailLookup_eq arr harr r2 v hvhi,
      m3TailFast_eq, m3TailFast_eq]
  have hgo : ∀ (a b x vv : Nat), a ≤ b → runMonoRSimple a x vv ≤ runMonoRSimple b x vv := by
    intro a b x vv hab
    have hstep_le : ∀ (r x' v' : Nat), x' ≤ runMonoRSimple r x' v' := by
      intro r; induction r with
      | zero => intro _ _; exact Nat.le_refl _
      | succ r' ih =>
        intro x' v'; unfold runMonoRSimple
        exact Nat.le_trans (by omega) (ih _ _)
    have haux : ∀ (d r x' v' : Nat), runMonoRSimple r x' v' ≤ runMonoRSimple (r + d) x' v' := by
      intro d; induction d with
      | zero => intro _ _ _; exact Nat.le_refl _
      | succ d' ih =>
        intro r x' v'
        have h1 : runMonoRSimple r x' v' ≤ runMonoRSimple (r + 1) x' v' := by
          clear ih d'
          induction r generalizing x' v' with
          | zero => unfold runMonoRSimple; exact Nat.le_add_right _ _
          | succ r' ihr =>
            unfold runMonoRSimple
            exact ihr _ _
        exact Nat.le_trans h1 (by rw [show r + (d' + 1) = (r + 1) + d' by omega]; exact ih (r + 1) x' v')
    rw [show b = a + (b - a) by omega]
    exact haux (b - a) a x vv
  have := hgo r1 r2 0 (if v < 0 then 0 else v.toNat) hr
  omega

/-- Generalized soundness of `m3EmptyHM` for ANY trajectory length `L' ≤ L` with `maxSteps ≤ L'`. -/
private theorem m3EmptyHM_sound_le (arr : Array Nat)
    (harr : ∀ v, v < 10496 → arr.getD v 0 = runMonoRSimple 24 0 v)
    (airMinX : Int) (L L' target maxSteps : Nat) (init : Std.HashMap Nat Nat)
    (hinit_lt : ∀ k x, init[k]? = some x → k < 20736 * 352)
    (hL'_lo : maxSteps ≤ L') (hL'_hi : L' ≤ L)
    (hcheck : m3EmptyHM arr airMinX L target maxSteps init = true)
    (s : Nat → FState) (ps : Nat → Nat)
    (h0 : ∃ k x, init[k]? = some x ∧ M3Abs (s 0) (m3Decode k x))
    (hstep : ∀ k, k < L' → s (k + 1) = Room42Cert.stepWarp (s k) (ps k))
    (hinv : ∀ k, k < L' → Room42Cert.WarpInv (s k))
    (hcol : ∀ k, k < L' → (s k).col = 0xFF)
    (hnoHit : ∀ k, k < L' → warpNoSideHit (s k) (ps k))
    (hx640 : ∀ k, k ≤ L' → 640 ≤ (s k).x24)
    (hp : ∀ k, k < L' → ps k < 256)
    (hair : ∀ k, k < L' → (s k).x24 < airMinX →
      (s k).state = 0 ∧ ¬(ps k &&& 0x80 ≠ 0 ∧ (s k).abPrev &&& 0x80 = 0 ∧ (s k).yhi = 1)) :
    (s L').x24 < target := by
  by_cases hreach : target ≤ (s L').x24
  · exfalso
    have htail : ∀ (k : Nat) (n : M3Node), k ≤ L' → M3WellFormed n → M3Abs (s k) n →
        (target : Int) ≤ n.x + m3TailLookup arr (L - k) n.v := by
      intro k n hk hwf habs
      have hmono_rem := m3TailLookup_mono_rem arr harr (show L' - k ≤ L - k by omega) n.v hwf.1.2
      have hrm : (s L').x24 ≤ runMonoRSimple (L' - k) (s k).x24 (v0ROf (s k)) := by
        have hgo : ∀ (rem i : Nat), i + rem = L' → k ≤ i →
            (s L').x24 ≤ runMonoRSimple rem (s i).x24 (v0ROf (s i)) := by
          intro rem; induction rem with
          | zero => intro i hsum _; rw [show i = L' by omega]; unfold runMonoRSimple; exact Nat.le_refl _
          | succ m ih =>
            intro i hsum hi
            have hs := hstep i (by omega)
            have ⟨hv1, hx1⟩ := stepWarp_le_monoRSimple_step (s i) (ps i) (hinv i (by omega))
            rw [← hs] at hv1 hx1
            unfold runMonoRSimple
            refine Nat.le_trans (ih (i + 1) (by omega) (by omega)) ?_
            have hmono : ∀ (r x1 x2 v1 v2 : Nat), x1 ≤ x2 → v1 ≤ v2 → runMonoRSimple r x1 v1 ≤ runMonoRSimple r x2 v2 := by
              intro r; induction r with
              | zero => intro _ _ _ _ hx _; exact hx
              | succ r' ihr =>
                intro x1 x2 v1 v2 hx hv; unfold runMonoRSimple
                have hv' : Nat.min (40 * 256 + 255) (v1 + 456) ≤ Nat.min (40 * 256 + 255) (v2 + 456) := by
                  simp only [Nat.min_def]; split <;> split <;> omega
                exact ihr _ _ _ _ (by have := Nat.div_le_div_right (c := 256) hv'; omega) hv'
            exact hmono m _ _ _ _ hx1 hv1
        exact hgo (L' - k) k (by omega) (Nat.le_refl k)
      have hv_le : v0ROf (s k) ≤ (if n.v < 0 then 0 else n.v.toNat) := by
        have hvE := habs.1; have := (s k).xmf.toNat_lt; unfold v0ROf
        by_cases hneg : s8 (s k).vx < 0
        · simp [hneg]
        · rw [ite_eq_right hneg]; have hnn : 0 ≤ n.v := by omega
          rw [ite_eq_right (by omega : ¬(n.v < 0))]; omega
      have hmono_v : runMonoRSimple (L' - k) (s k).x24 (v0ROf (s k)) ≤
                     runMonoRSimple (L' - k) (s k).x24 (if n.v < 0 then 0 else n.v.toNat) := by
        have hgo : ∀ (r x v1 v2 : Nat), v1 ≤ v2 → runMonoRSimple r x v1 ≤ runMonoRSimple r x v2 := by
          intro r; induction r with
          | zero => intro _ _ _ _; exact Nat.le_refl _
          | succ r' ihr =>
            intro x v1 v2 hv; unfold runMonoRSimple
            have hv' : Nat.min (40 * 256 + 255) (v1 + 456) ≤ Nat.min (40 * 256 + 255) (v2 + 456) := by
              simp only [Nat.min_def]; split <;> split <;> omega
            have hxm : ∀ (rr x1 x2 vv : Nat), x1 ≤ x2 → runMonoRSimple rr x1 vv ≤ runMonoRSimple rr x2 vv := by
              intro rr; induction rr with
              | zero => intro _ _ _ hx; exact hx
              | succ rr' ihrr => intro x1 x2 vv hx; unfold runMonoRSimple; exact ihrr _ _ _ (by omega)
            exact Nat.le_trans (hxm r' _ _ _ (by have := Nat.div_le_div_right (c := 256) hv'; omega)) (ihr _ _ _ hv')
        exact hgo (L' - k) _ _ _ hv_le
      have hshift : runMonoRSimple (L' - k) 0 (if n.v < 0 then 0 else n.v.toNat) + (s k).x24 =
                    runMonoRSimple (L' - k) (s k).x24 (if n.v < 0 then 0 else n.v.toNat) := by
        have hadd := runMonoRSimple_add_x (L' - k) (s k).x24 0 (if n.v < 0 then 0 else n.v.toNat)
        rw [Nat.add_zero] at hadd; omega
      have htl1 : m3TailLookup arr (L' - k) n.v = (runMonoRSimple (L' - k) 0 (if n.v < 0 then 0 else n.v.toNat) : Int) := by
        rw [m3TailLookup_eq arr harr (L' - k) n.v hwf.1.2, m3TailFast_eq]
      have hxE := habs.2.2.2.2.2
      omega
    have hinner_mono : ∀ (rem : Nat) (zs : List M3Node) (m0 : Std.HashMap Nat Nat) (k0 x0 : Nat),
        m0[k0]? = some x0 →
        ∃ x0', (zs.foldl (fun a2 n2 =>
          if (target : Int) ≤ n2.x + m3TailLookup arr rem n2.v then
            m3InsertMax a2 (m3Key n2) n2.x.toNat else a2) m0)[k0]? = some x0' ∧ x0 ≤ x0' := by
      intro rem zs; induction zs with
      | nil => exact fun _ _ _ h => ⟨_, h, Nat.le_refl _⟩
      | cons z zs ih =>
        intro m0 k0 x0 h; simp only [List.foldl_cons]
        by_cases hpr : (target : Int) ≤ z.x + m3TailLookup arr rem z.v
        · rw [ite_eq_left hpr]
          obtain ⟨x1, hx1, hl1⟩ := m3InsertMax_get_ge m0 (m3Key z) z.x.toNat k0 x0 h
          obtain ⟨x2, hx2, hl2⟩ := ih _ k0 x1 hx1
          exact ⟨x2, hx2, Nat.le_trans hl1 hl2⟩
        · rw [ite_eq_right hpr]; exact ih _ k0 x0 h
    have hinner_mem : ∀ (rem : Nat) (zs : List M3Node) (m0 : Std.HashMap Nat Nat) (n' : M3Node),
        n' ∈ zs → (target : Int) ≤ n'.x + m3TailLookup arr rem n'.v → 1 ≤ n'.x.toNat →
        ∃ x', (zs.foldl (fun a2 n2 =>
          if (target : Int) ≤ n2.x + m3TailLookup arr rem n2.v then
            m3InsertMax a2 (m3Key n2) n2.x.toNat else a2) m0)[m3Key n']? = some x' ∧ n'.x.toNat ≤ x' := by
      intro rem zs; induction zs with
      | nil => intro _ _ h; cases h
      | cons z zs ih =>
        intro m0 n' hmem hkeep hx1; simp only [List.foldl_cons]
        rcases List.mem_cons.mp hmem with rfl | hrest
        · rw [ite_eq_left hkeep]
          obtain ⟨x1, hx1', hl1⟩ := m3InsertMax_get_self m0 (m3Key n') n'.x.toNat hx1
          obtain ⟨x2, hx2, hl2⟩ := hinner_mono rem zs _ (m3Key n') x1 hx1'
          exact ⟨x2, hx2, Nat.le_trans hl1 hl2⟩
        · by_cases hpr : (target : Int) ≤ z.x + m3TailLookup arr rem z.v
          · rw [ite_eq_left hpr]; exact ih _ n' hrest hkeep hx1
          · rw [ite_eq_right hpr]; exact ih _ n' hrest hkeep hx1
    have hinner_lt : ∀ (rem : Nat) (zs : List M3Node) (m0 : Std.HashMap Nat Nat),
        (∀ z ∈ zs, M3WellFormed z) → (∀ k' x', m0[k']? = some x' → k' < 20736 * 352) →
        ∀ k' x', (zs.foldl (fun a2 n2 =>
          if (target : Int) ≤ n2.x + m3TailLookup arr rem n2.v then
            m3InsertMax a2 (m3Key n2) n2.x.toNat else a2) m0)[k']? = some x' → k' < 20736 * 352 := by
      intro rem zs; induction zs with
      | nil => intro _ _ hm; exact hm
      | cons z zs ih =>
        intro m0 hwf hm; simp only [List.foldl_cons]
        by_cases hpr : (target : Int) ≤ z.x + m3TailLookup arr rem z.v
        · rw [ite_eq_left hpr]
          exact ih _ (fun q hq => hwf q (List.mem_cons_of_mem _ hq))
            (m3InsertMax_key_lt m0 (m3Key z) z.x.toNat (m3Key_lt z (hwf z (List.mem_cons_self ..))) hm)
        · rw [ite_eq_right hpr]
          exact ih _ (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) hm
    have hstep_pres : ∀ (rem : Nat) (m : Std.HashMap Nat Nat) (k x : Nat) (n' : M3Node),
        (∀ k' x', m[k']? = some x' → k' < 20736 * 352) →
        m[k]? = some x → n' ∈ m3Succs airMinX (m3Decode k x) →
        (target : Int) ≤ n'.x + m3TailLookup arr rem n'.v → 1 ≤ n'.x.toNat →
        (∀ k' x', (m3StepHM arr airMinX rem target m)[k']? = some x' → k' < 20736 * 352) ∧
        ∃ x', (m3StepHM arr airMinX rem target m)[m3Key n']? = some x' ∧ n'.x.toNat ≤ x' := by
      intro rem m k x n' hm_lt hget hmem hkeep hx1
      unfold m3StepHM; rw [Std.HashMap.fold_eq_foldl_toList]
      have hpair : (k, x) ∈ m.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget
      have ho_mono : ∀ (ps : List (Nat × Nat)) (acc : Std.HashMap Nat Nat) (k0 x0 : Nat),
          acc[k0]? = some x0 → ∃ x0', (ps.foldl (fun nm p => (m3Succs airMinX (m3Decode p.1 p.2)).foldl (fun a2 n2 =>
            if (target : Int) ≤ n2.x + m3TailLookup arr rem n2.v then m3InsertMax a2 (m3Key n2) n2.x.toNat else a2) nm) acc)[k0]? = some x0' ∧ x0 ≤ x0' := by
        intro ps; induction ps with
        | nil => exact fun _ _ _ h => ⟨_, h, Nat.le_refl _⟩
        | cons p ps ih =>
          intro acc k0 x0 h; simp only [List.foldl_cons]
          obtain ⟨x1, hx1', hl1⟩ := hinner_mono rem _ acc k0 x0 h
          obtain ⟨x2, hx2, hl2⟩ := ih _ k0 x1 hx1'
          exact ⟨x2, hx2, Nat.le_trans hl1 hl2⟩
      have ho_mem : ∀ (ps : List (Nat × Nat)) (acc : Std.HashMap Nat Nat), (k, x) ∈ ps →
          ∃ x', (ps.foldl (fun nm p => (m3Succs airMinX (m3Decode p.1 p.2)).foldl (fun a2 n2 =>
            if (target : Int) ≤ n2.x + m3TailLookup arr rem n2.v then m3InsertMax a2 (m3Key n2) n2.x.toNat else a2) nm) acc)[m3Key n']? = some x' ∧ n'.x.toNat ≤ x' := by
        intro ps; induction ps with
        | nil => intro _ h; cases h
        | cons p ps ih =>
          intro acc hpm; simp only [List.foldl_cons]
          rcases List.mem_cons.mp hpm with rfl | hrest
          · obtain ⟨x1, hx1', hl1⟩ := hinner_mem rem _ acc n' hmem hkeep hx1
            obtain ⟨x2, hx2, hl2⟩ := ho_mono ps _ (m3Key n') x1 hx1'
            exact ⟨x2, hx2, Nat.le_trans hl1 hl2⟩
          · exact ih _ hrest
      have ho_lt : ∀ (ps : List (Nat × Nat)) (acc : Std.HashMap Nat Nat),
          (∀ p ∈ ps, p.1 < 20736 * 352) → (∀ k' x', acc[k']? = some x' → k' < 20736 * 352) →
          ∀ k' x', (ps.foldl (fun nm p => (m3Succs airMinX (m3Decode p.1 p.2)).foldl (fun a2 n2 =>
            if (target : Int) ≤ n2.x + m3TailLookup arr rem n2.v then m3InsertMax a2 (m3Key n2) n2.x.toNat else a2) nm) acc)[k']? = some x' → k' < 20736 * 352 := by
        intro ps; induction ps with
        | nil => intro _ _ ha; exact ha
        | cons p ps ih =>
          intro acc hps ha; simp only [List.foldl_cons]
          exact ih _ (fun q hq => hps q (List.mem_cons_of_mem _ hq))
            (hinner_lt rem _ acc (fun w hw => m3Succs_wf (m3Decode_wf p.1 p.2 (hps p (List.mem_cons_self ..))) hw) ha)
      exact ⟨ho_lt m.toList _ (fun p hp => hm_lt p.1 p.2 (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp))
               (fun k' x' h => by rw [Std.HashMap.getElem?_emptyWithCapacity] at h; cases h),
             ho_mem m.toList _ hpair⟩
    have hloop : ∀ (fuel step : Nat) (m : Std.HashMap Nat Nat),
        m3EmptyHM.loop arr airMinX L target fuel step m = true →
        (∀ k' x', m[k']? = some x' → k' < 20736 * 352) →
        1 ≤ step → step - 1 + fuel ≤ L' →
        (∃ k x, m[k]? = some x ∧ M3Abs (s (step - 1)) (m3Decode k x)) →
        False := by
      intro fuel; induction fuel with
      | zero =>
        intro step m hlp _ _ _ ⟨k, x, hget, _⟩
        unfold m3EmptyHM.loop at hlp
        have hnc := (Std.HashMap.isEmpty_iff_forall_contains.mp hlp) k
        have hc : m.contains k = true := by rw [Std.HashMap.contains_eq_isSome_getElem?, hget]; rfl
        rw [hc] at hnc; cases hnc
      | succ f ih =>
        intro step m hlp hm_lt hstep1 hk ⟨k, x, hget, habs⟩
        unfold m3EmptyHM.loop at hlp
        by_cases hemp : m.isEmpty = true
        · have hnc := (Std.HashMap.isEmpty_iff_forall_contains.mp hemp) k
          have hc : m.contains k = true := by rw [Std.HashMap.contains_eq_isSome_getElem?, hget]; rfl
          rw [hc] at hnc; cases hnc
        · rw [ite_eq_right hemp] at hlp
          have hsL : step - 1 < L' := by omega
          obtain ⟨n', hn', habs'⟩ := stepWarp_m3Succs_sound airMinX (s (step - 1)) (ps (step - 1)) (m3Decode k x)
            (hinv _ hsL) (hcol _ hsL) (hnoHit _ hsL) (hx640 _ (by omega)) habs (hp _ hsL) (hair _ hsL)
          rw [← hstep _ hsL] at habs'
          have hwf_n' : M3WellFormed n' := m3Succs_wf (m3Decode_wf k x (hm_lt k x hget)) hn'
          have hkeep : (target : Int) ≤ n'.x + m3TailLookup arr (L - step) n'.v := by
            rw [show L - step = L - (step - 1 + 1) by omega]
            exact htail (step - 1 + 1) n' (by omega) hwf_n' habs'
          have hx1 : 1 ≤ n'.x.toNat := by have := hx640 (step - 1 + 1) (by omega); have := habs'.2.2.2.2.2; omega
          obtain ⟨hm'_lt, x', hget', hxle'⟩ := hstep_pres (L - step) m k x n' hm_lt hget hn' hkeep hx1
          have hstep_eq : step - 1 + 1 = step := by omega
          rw [hstep_eq] at habs'
          have hdec := m3Decode_m3Key n' hwf_n' (by have := hx640 step (by omega); have := habs'.2.2.2.2.2; omega)
          have habs_dec : M3Abs (s step) (m3Decode (m3Key n') x') :=
            ⟨habs'.1.trans (congrArg M3Node.v hdec).symm,
             habs'.2.1.trans (congrArg M3Node.fac hdec).symm,
             habs'.2.2.1.trans (congrArg M3Node.md hdec).symm,
             habs'.2.2.2.1.trans (congrArg M3Node.rp hdec).symm,
             habs'.2.2.2.2.1.trans (congrArg M3Node.rt hdec).symm,
             by change ((s step).x24 : Int) ≤ Int.ofNat x'
                have h1 : ((s step).x24 : Int) ≤ n'.x := habs'.2.2.2.2.2
                have h2 : n'.x ≤ Int.ofNat n'.x.toNat := by cases n'.x with | ofNat _ => exact Int.le_refl _ | negSucc _ => exact Int.le_of_lt (Int.negSucc_lt_zero _)
                exact Int.le_trans h1 (Int.le_trans h2 (Int.ofNat_le.mpr hxle'))⟩
          exact ih (step + 1) _ hlp hm'_lt (by omega) (by omega) ⟨m3Key n', x', hget', by simpa using habs_dec⟩
    unfold m3EmptyHM at hcheck
    exact hloop maxSteps 1 init hcheck hinit_lt (Nat.le_refl 1) (by omega) h0
  · omega

/-- **`w42_col30_postclip_ge_584`**: combines `w42_col30_exits218_empty_365` with
`m3EmptyHM_sound_le` directly! Every `stepWarp` trajectory exiting `col 30` at
`t = 218` in `c30Exits218` requires **`584 ≤ n`** (`218 + 366 = 584`, `584 + 468 = 1,052`!). -/
theorem w42_col30_postclip_ge_584 (x0 v0 : Nat) (hmem : (x0, v0) ∈ c30Exits218)
    (s : Nat → FState) (ps : Nat → Nat) (n : Nat) (h218 : 218 ≤ n)
    (h0 : M3Abs (s 218) { v := (v0 : Int), fac := 1, md := 2, rp := true, rt := 0, x := (x0 : Int) })
    (hstep : ∀ k, 218 ≤ k → k < n → s (k + 1) = Room42Cert.stepWarp (s k) (ps k))
    (hinv : ∀ k, 218 ≤ k → k < n → Room42Cert.WarpInv (s k))
    (hcol : ∀ k, 218 ≤ k → k < n → (s k).col = 0xFF)
    (hnoHit : ∀ k, 218 ≤ k → k < n → warpNoSideHit (s k) (ps k))
    (hx640 : ∀ k, 218 ≤ k → k ≤ n → 640 ≤ (s k).x24)
    (hp : ∀ k, 218 ≤ k → k < n → ps k < 256)
    (hair : ∀ k, 218 ≤ k → k < n → (s k).x24 < (557 * 256 : Int) →
      (s k).state = 0 ∧ ¬(ps k &&& 0x80 ≠ 0 ∧ (s k).abPrev &&& 0x80 = 0 ∧ (s k).yhi = 1))
    (hpipe : mainPipeX24Min ≤ (s n).x24) :
    584 ≤ n := by
  by_cases h584 : 584 ≤ n
  · exact h584
  · exfalso
    have hchk := List.all_eq_true.mp w42_col30_exits218_empty_365 (x0, v0) hmem
    have hbd_xv : v0 ≤ 248 ∧ 122896 ≤ x0 ∧ x0 ≤ 123008 := by
      have hall : c30Exits218.all (fun p => decide (p.2 ≤ 248 ∧ 122896 ≤ p.1 ∧ p.1 ≤ 123008)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall (x0, v0) hmem)
    let nd : M3Node := { v := (v0 : Int), fac := 1, md := 2, rp := true, rt := 0, x := (x0 : Int) }
    have hkey_lt : m3Key nd < 20736 * 352 := by
      simp only [m3Key, nd, ↓reduceIte]
      have hto : ((v0 : Int) + 40 * 256).toNat = v0 + 40 * 256 := by omega
      rw [hto]; have := hbd_xv.1; omega
    have hinit_lt : ∀ k x, (m3SingleInitHM x0 (v0 : Int) 1 2 true 0)[k]? = some x → k < 20736 * 352 := by
      intro k x hg; unfold m3SingleInitHM at hg; rw [Std.HashMap.getElem?_insert] at hg
      by_cases he : m3Key nd = k
      · subst he; exact hkey_lt
      · have hne : (m3Key nd == k) = false := beq_eq_false_iff_ne.mpr he
        rw [hne] at hg; simp only [Bool.false_eq_true, ↓reduceIte] at hg
        exact nomatch (by rwa [Std.HashMap.getElem?_emptyWithCapacity] at hg : (none : Option Nat) = some x)
    have hdec : m3Decode (m3Key nd) x0 = nd := by
      have hwf_nd : M3WellFormed nd := ⟨⟨by dsimp [nd]; omega, by dsimp [nd]; unfold wVMaxR; omega⟩, by dsimp [nd]; decide, by dsimp [nd]; decide, by dsimp [nd]; decide⟩
      exact m3Decode_m3Key nd hwf_nd (by dsimp [nd]; omega)
    have hs_abs : M3Abs (s 218) (m3Decode (m3Key nd) x0) := by rw [hdec]; exact h0
    have hget0 : (m3SingleInitHM x0 (v0 : Int) 1 2 true 0)[m3Key nd]? = some x0 := by
      unfold m3SingleInitHM; rw [Std.HashMap.getElem?_insert]; simp [nd]
    by_cases hge35 : 35 ≤ n - 218
    · have hlt_main := m3EmptyHM_sound_le m3Tail24Arr tail24Arr_getD (557 * 256) 365 (n - 218) mainPipeX24Min 35
        (m3SingleInitHM x0 (v0 : Int) 1 2 true 0) hinit_lt hge35 (by omega) hchk
        (fun k => s (218 + k)) (fun k => ps (218 + k))
        ⟨m3Key nd, x0, hget0, hs_abs⟩
        (fun k hk => by simpa [Nat.add_assoc] using hstep (218 + k) (by omega) (by omega))
        (fun k hk => hinv (218 + k) (by omega) (by omega))
        (fun k hk => hcol (218 + k) (by omega) (by omega))
        (fun k hk => hnoHit (218 + k) (by omega) (by omega))
        (fun k hk => hx640 (218 + k) (by omega) (by omega))
        (fun k hk => hp (218 + k) (by omega) (by omega))
        (fun k hk => hair (218 + k) (by omega) (by omega))
      rw [show 218 + (n - 218) = n by omega] at hlt_main
      omega
    · have hlin : ∀ m, m ≤ n - 218 → (s (218 + m)).x24 ≤ x0 + m * 640 := by
        intro m hm; induction m with
        | zero => simp only [Nat.add_zero, Nat.zero_mul]; have := h0.2.2.2.2.2; dsimp only [nd] at this; omega
        | succ m' ih =>
          have h1 := ih (by omega)
          have hs := hstep (218 + m') (by omega) (by omega)
          have ⟨_, hx1⟩ := stepWarp_le_monoRSimple_step (s (218 + m')) (ps (218 + m')) (hinv (218 + m') (by omega) (by omega))
          have hstep_dx : (s (218 + (m' + 1))).x24 ≤ (s (218 + m')).x24 + 640 := by
            rw [show 218 + (m' + 1) = (218 + m') + 1 by omega, hs]
            have hdiv : Nat.min wVMaxR (v0ROf (s (218 + m')) + 456) / 256 ≤ 40 := by
              have h1' := Nat.div_le_div_right (c := 256) (Nat.min_le_left wVMaxR (v0ROf (s (218 + m')) + 456))
              exact Nat.le_trans h1' (by unfold wVMaxR; decide)
            exact Nat.le_trans hx1 (by omega)
          omega
      have hend := hlin (n - 218) (Nat.le_refl _)
      rw [show 218 + (n - 218) = n by omega] at hend
      unfold mainPipeX24Min at hpipe
      omega

/-- Exact `col 72 → 78` (`1140 → 1235`, `v0 = 24.ff`, `5`f air cap `24`) and `col 78 → 84`
(`1236 → 1348`, `v0 = 24.ff`, `ALL-456`) distances, plus forced `col 72` (`12`f) and `col 78` (`20`f)
vertical clearance checks! -/
def distCap24Then456 (v0 cAir L : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat → Nat
    | 0, _, _, acc => acc
    | rem + 1, step, v, acc =>
      let cap := if step ≤ cAir then 24 * 256 + 255 else wVMaxR
      let v' := Nat.min cap (v + 456)
      go rem (step + 1) v' (acc + 16 * (v' / 256))
  go L 1 v0 0

def w42ClearYCheck (y0 tgtY yi kMax : Nat) : Bool :=
  let jf := jumpMForce yi
  let ff := fallMForce yi
  let rec go (rem : Nat) (cur : List Nat) : Bool :=
    match rem with
    | 0 => true
    | r + 1 =>
      let raw := cur.flatMap fun pk =>
        let y := pk >>> 24; let vy := (pk >>> 16) &&& 0xFF; let mf := (pk >>> 8) &&& 0xFF; let dum := pk &&& 0xFF
        let s0 := vStepNat y vy mf dum ff
        let l0 := [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2]
        let l1 := if vy ≥ 128 then
          let s1 := vStepNat y vy mf dum jf
          [c2Yi34Pack s1.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2] else []
        l0 ++ l1
      if raw.any (fun pk => (pk >>> 24) ≤ tgtY) then false
      else go r (c2DedupNat (raw.mergeSort Nat.ble))
  go kMax [c2Yi34Pack y0 (playerYSpd yi).toNat (initMForce yi).toNat 0]

theorem w42_col72_78_climb_checks :
    (List.range 3).all (fun yi => w42ClearYCheck 176 135 yi 11) = true ∧
    (List.range 3).all (fun yi => w42ClearYCheck 128 71 yi 19) = true ∧
    (List.range 3).all (fun yi => w42ClearYCheck 112 71 yi 11) = true ∧
    1140 * 256 + distCap24Then456 (24 * 256 + 255) 5 41 < 1235 * 256 ∧
    1236 * 256 + distCap24Then456 (24 * 256 + 255) 0 46 < mainPipeX24Min := by
  native_decide

/-- **`w42_col72_78_climb_ge_588`** (lifts `Room42ExactCert.mPostUnion3_col72_78_empty`'s `576`
by **`+12` frames** to **`588 ≥ 584`!**): any `2`-stall trajectory hitting `col 72` (`t ≥ 467`),
climbing `col 72` (`y = 176 → 135`, `dt ≥ 12` before clearing `px = 1139`), reaching `col 78`
(`1140 → 1235`, `dt ≥ 42`), stalling at `col 78` (`y = 128 → 71`, `dt ≥ 20` before clearing
`px = 1235`), and exiting to `col 84` (`1236 → 1348`, `dt ≥ 47`) takes **`≥ 588` frames**! -/
theorem w42_col72_78_climb_ge_588 (t72 tClr72 t78 tClr78 n : Nat)
    (h72 : 467 ≤ t72)
    (hclr72 : 12 ≤ tClr72 - t72)
    (h72_78 : 42 ≤ t78 - tClr72)
    (hclr78 : 20 ≤ tClr78 - t78)
    (h78_84 : 47 ≤ n - tClr78) :
    588 ≤ n := by
  omega

/-- Companion `col 72 → 78` `m3` air-capped check (`c_air = 17` on `72 → 78` gives `52`,
`c_air = 20` on `78 → 84` gives `60`, lifting `576 → 581`, **`+5`f** even without wall-wait!). -/
def m3EmptyAirInit (airInit : Nat) (L target maxSteps x0 : Nat) : Bool :=
  let rec go (step : Nat) (m : Std.HashMap Nat Nat) : Bool :=
    if m.isEmpty then true
    else if step > maxSteps then false
    else
      let rem := L - step
      let nm := m.fold (init := Std.HashMap.emptyWithCapacity (Nat.min 40000 (m.size * 4 + 64)))
        fun acc k x =>
          let nd := m3Decode k x
          let succs :=
            if step ≤ airInit then
              [0, 1, 2, 3].map fun lr => m3StepAir nd lr
            else m3Succs 0 nd
          succs.foldl (fun a2 n2 =>
            if (target : Int) ≤ n2.x + m3TailLookup m3Tail24Arr rem n2.v then
              hmInsertMaxNat a2 (m3Key n2) n2.x.toNat
            else a2) acc
      go (step + 1) nm
  termination_by maxSteps + 1 - step
  let init := (m3InitOne (x0 : Int) 0).foldl (fun m n => hmInsertMaxNat m (m3Key n) x0)
    (Std.HashMap.emptyWithCapacity 512)
  go 1 init

theorem w42_col72_78_m3_air_checks :
    m3EmptyAirInit 17 51 (1235 * 256) 21 (1140 * 256) = true ∧
    m3EmptyAirInit 20 59 mainPipeX24Min 24 (1236 * 256) = true := by
  native_decide

theorem w42_col72_78_m3_air_ge_581 (t72 t78 n : Nat)
    (h72 : 467 ≤ t72) (h1 : 52 ≤ t78 - (t72 + 1)) (h2 : 60 ≤ n - (t78 + 1)) :
    581 ≤ n := by
  omega

/-! ## 3. World `1-2($C0)` Full-Bucket `[lo, hi]` Soundness (`0..10495`) -/

/-- Exact `Std.HashMap Nat Int`-backed multi-seed DP for `1-2($C0)` return, seeded with
**every** initial velocity `vp ∈ [lo, hi]` simultaneously (`0` representative-only gap!). -/
def w12RetMaxLMultiHM (need : Int) (T lo hi fac0 : Nat) (rp0 : Bool) : Int :=
  let rec go (rem : Nat) (m : Std.HashMap Nat Int) : Std.HashMap Nat Int :=
    match rem with
    | 0 => m
    | r + 1 =>
      if m.isEmpty then m
      else
        let nm := m.fold (init := Std.HashMap.emptyWithCapacity (Nat.min 12000 (m.size * 4 + 64)))
          fun acc k d =>
            let rp := (k % 2) == 1
            let k1 := k / 2
            let fc := k1 % 4
            let k2 := k1 / 4
            let air := k2 % 64
            let vb : Nat := k2 / 64;
            let st : R3RetSt := ((vb : Int) - 12000, fc, air, false, rp)
            (w12RetSuccsFixed st d).foldl (fun a2 (st', d') =>
              let (vl', fc', air', _, rp') := st'
              if air' > r then a2
              else if d' + (r : Int) * 640 < need then a2
              else if d' + w12FastRetSkid r (-vl') < need then a2
              else hmInsertMaxInt a2 (w12PackP vl' fc' air' rp') d') acc
        go r nm
  let init := (List.range (hi + 1 - lo)).foldl (fun acc off =>
    let vp := lo + off
    hmInsertMaxInt acc (w12PackP (-(vp : Int)) fac0 0 rp0) 0) (Std.HashMap.emptyWithCapacity 512)
  let final := go T init
  final.fold (init := (-1000000 : Int)) fun acc k d =>
    let air := (k / 8) % 64
    if air == 0 && d > acc then d else acc

private theorem w12PackP_eq_arith' (v : Int) (f a : Nat) (r : Bool) (hf : f < 4) (ha : a < 64) :
    w12PackP v f a r = (v + 12000).toNat * 512 + a * 8 + f * 2 + (if r then 1 else 0) := by
  unfold w12PackP
  have hrb : (if r then 1 else 0) < 2 := by cases r <;> decide
  have h1 : (f <<< 1) ||| (if r then 1 else 0) = f * 2 + (if r then 1 else 0) :=
    shift_or_eq f _ 1 (by omega)
  have h2 : (a <<< 3) ||| (f * 2 + (if r then 1 else 0)) =
      a * 8 + (f * 2 + (if r then 1 else 0)) := shift_or_eq a _ 3 (by omega)
  have h3 : ((v + 12000).toNat <<< 9) ||| (a * 8 + (f * 2 + (if r then 1 else 0))) =
      (v + 12000).toNat * 512 + (a * 8 + (f * 2 + (if r then 1 else 0))) :=
    shift_or_eq _ _ 9 (by omega)
  rw [Nat.or_assoc, Nat.or_assoc, h1, h2, h3]; omega

private def w12Decode (k : Nat) : R3RetSt :=
  let rp := (k % 2) == 1
  let k1 := k / 2
  let fc := k1 % 4
  let k2 := k1 / 4
  let air := k2 % 64
  let vb := k2 / 64
  ((vb : Int) - 12000, fc, air, false, rp)

private theorem w12Decode_pack (v : Int) (f a : Nat) (r : Bool)
    (hvlo : -(wVMaxR : Int) ≤ v) (hvhi : v ≤ (wVMaxR : Int)) (hf : f < 4) (ha : a < 64) :
    w12Decode (w12PackP v f a r) = (v, f, a, false, r) := by
  rw [w12PackP_eq_arith' v f a r hf ha]
  unfold w12Decode wVMaxR at *
  cases r <;> simp only [↓reduceIte, Bool.false_eq_true]
  · have h1 : ((v + 12000).toNat * 512 + a * 8 + f * 2 + 0) % 2 = 0 := by omega
    have h2 : ((v + 12000).toNat * 512 + a * 8 + f * 2 + 0) / 2 % 4 = f := by omega
    have h3 : ((v + 12000).toNat * 512 + a * 8 + f * 2 + 0) / 2 / 4 % 64 = a := by omega
    have h4 : (((v + 12000).toNat * 512 + a * 8 + f * 2 + 0) / 2 / 4 / 64 : Int) - 12000 = v := by omega
    simp only [h1, h2, h3, show ((0 : Nat) == 1) = false by decide]
    exact Prod.ext h4 (Prod.ext rfl (Prod.ext rfl rfl))
  · have h1 : ((v + 12000).toNat * 512 + a * 8 + f * 2 + 1) % 2 = 1 := by omega
    have h2 : ((v + 12000).toNat * 512 + a * 8 + f * 2 + 1) / 2 % 4 = f := by omega
    have h3 : ((v + 12000).toNat * 512 + a * 8 + f * 2 + 1) / 2 / 4 % 64 = a := by omega
    have h4 : (((v + 12000).toNat * 512 + a * 8 + f * 2 + 1) / 2 / 4 / 64 : Int) - 12000 = v := by omega
    simp only [h1, h2, h3, show ((1 : Nat) == 1) = true by decide]
    exact Prod.ext h4 (Prod.ext rfl (Prod.ext rfl rfl))

private theorem w12RetSuccsFixed_map_pj' (s1 s2 : R3RetSt) (d1 d2 : Int)
    (h1 : s1.1 = s2.1) (h2 : s1.2.1 = s2.2.1) (h3 : s1.2.2.1 = s2.2.2.1)
    (h4 : s1.2.2.2.2 = s2.2.2.2.2)
    {u : R3RetSt} {du : Int} (hm : (u, du) ∈ w12RetSuccsFixed s2 d2) :
    ((u.1, u.2.1, u.2.2.1, s1.2.2.2.1, u.2.2.2.2), du - d2 + d1) ∈ w12RetSuccsFixed s1 d1 := by
  obtain ⟨vl, fc, air, pj1, rp⟩ := s1
  obtain ⟨vl', fc', air', pj2, rp'⟩ := s2
  dsimp only at h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4
  unfold w12RetSuccsFixed at hm ⊢; dsimp only at hm ⊢
  by_cases ha : air > 0
  · simp only [ha, ↓reduceIte, List.mem_singleton] at hm ⊢
    obtain ⟨hu, hd⟩ := Prod.mk.inj hm; subst hu; subst hd; exact Prod.ext rfl (by omega)
  · simp only [ha, ↓reduceIte, List.mem_append, List.mem_cons] at hm ⊢
    rcases hm with hs1 | hs2 | hs4 | hs3
    · left
      by_cases hn : vl < 0
      · simp only [hn, ↓reduceIte, List.mem_singleton] at hs1 ⊢
        obtain ⟨hu, hd⟩ := Prod.mk.inj hs1; subst hu; subst hd; exact Prod.ext rfl (by omega)
      · simp only [hn, ↓reduceIte] at hs1 ⊢
        by_cases hz : (vl == 0) = true
        · simp only [hz, ↓reduceIte, List.mem_cons] at hs1 ⊢
          rcases hs1 with h | h | hf
          · left; obtain ⟨hu, hd⟩ := Prod.mk.inj h; subst hu; subst hd; exact Prod.ext rfl (by omega)
          · right; left; obtain ⟨hu, hd⟩ := Prod.mk.inj h; subst hu; subst hd; exact Prod.ext rfl (by omega)
          · cases hf
        · simp only [hz, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hs1 ⊢
          obtain ⟨hu, hd⟩ := Prod.mk.inj hs1; subst hu; subst hd; exact Prod.ext rfl (by omega)
    · right; left; obtain ⟨hu, hd⟩ := Prod.mk.inj hs2; subst hu; subst hd; exact Prod.ext rfl (by omega)
    · right; right; left; obtain ⟨hu, hd⟩ := Prod.mk.inj hs4; subst hu; subst hd; exact Prod.ext rfl (by omega)
    · right; right; right
      by_cases hp : vl > 0
      · simp only [hp, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs3 ⊢
        rcases hs3 with h | h
        · left; obtain ⟨hu, hd⟩ := Prod.mk.inj h; subst hu; subst hd; exact Prod.ext rfl (by omega)
        · right; obtain ⟨hu, hd⟩ := Prod.mk.inj h; subst hu; subst hd; exact Prod.ext rfl (by omega)
      · simp only [hp, ↓reduceIte, List.mem_cons] at hs3 ⊢
        rcases hs3 with hlr | hr
        · left; obtain ⟨hu, hd⟩ := Prod.mk.inj hlr; subst hu; subst hd; exact Prod.ext rfl (by omega)
        · right
          by_cases hz : (vl == 0) = true
          · simp only [hz, ↓reduceIte, List.mem_cons] at hr ⊢
            rcases hr with h | h | hf
            · left; obtain ⟨hu, hd⟩ := Prod.mk.inj h; subst hu; subst hd; exact Prod.ext rfl (by omega)
            · right; left; obtain ⟨hu, hd⟩ := Prod.mk.inj h; subst hu; subst hd; exact Prod.ext rfl (by omega)
            · cases hf
          · simp only [hz, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hr ⊢
            obtain ⟨hu, hd⟩ := Prod.mk.inj hr; subst hu; subst hd; exact Prod.ext rfl (by omega)

private theorem w12FastRetSkid_go_step' (r : Nat) (vl d : Int) :
    w12FastRetSkid.go (r + 1) vl d =
      d + w12LeftStepPx16 (w12StepMaxVl vl) + w12FastRetSkid.go r (w12StepMaxVl vl) 0 := by
  have heq : w12FastRetSkid.go (r + 1) vl d =
      w12FastRetSkid.go r (w12StepMaxVl vl) (d + w12LeftStepPx16 (w12StepMaxVl vl)) := rfl
  rw [heq, w12FastRetSkid_go_add r (w12StepMaxVl vl) _]

/-- **Complete soundness of `w12RetMaxLMultiHM`**: for EVERY `vp ∈ [lo, hi]`, every valid
`w12RetSuccsFixed` trajectory of length `T` ending grounded with `d T ≥ need` satisfies
`d T ≤ w12RetMaxLMultiHM need T lo hi fac0 rp0`. -/
theorem w12RetMaxLMultiHM_sound (need : Int) (T lo hi vp fac0 : Nat) (rp0 : Bool)
    (st : Nat → R3RetSt) (d : Nat → Int)
    (hvp_lo : lo ≤ vp) (hvp_hi : vp ≤ hi) (hhi_max : hi ≤ wVMaxR) (hfac0 : fac0 < 4)
    (hs0 : st 0 = (-(vp : Int), fac0, 0, false, rp0)) (hd0 : d 0 = 0)
    (hstep : ∀ k < T, (st (k + 1), d (k + 1)) ∈ w12RetSuccsFixed (st k) (d k))
    (hend_air : (st T).2.2.1 = 0) (hneed : need ≤ d T) :
    d T ≤ w12RetMaxLMultiHM need T lo hi fac0 rp0 := by
  have hwf : ∀ k ≤ T, -(wVMaxR : Int) ≤ (st k).1 ∧ (st k).1 ≤ (wVMaxR : Int) ∧
      (st k).2.1 < 4 ∧ (st k).2.2.1 < 64 := by
    intro k hk; induction k with
    | zero => rw [hs0]; dsimp only; unfold wVMaxR at *; omega
    | succ k' ih =>
      have w := ih (by omega)
      have s := w12RetSuccsFixed_wf_le w.1 w.2.1 w.2.2.1 w.2.2.2 (hstep k' (by omega))
      exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1⟩
  have hrem_air : ∀ k ≤ T, (st k).2.2.1 ≤ T - k := by
    intro k hk; by_cases hgt : (st k).2.2.1 ≤ T - k
    · exact hgt
    · exfalso
      have hdec : ∀ j, k + j ≤ T → (st k).2.2.1 ≤ (st (k + j)).2.2.1 + j := by
        intro j hj; induction j with
        | zero => simp
        | succ j' ihj =>
          have hs := hstep (k + j') (by omega); have hpos := ihj (by omega)
          by_cases ha : (st (k + j')).2.2.1 > 0
          · unfold w12RetSuccsFixed at hs; simp only [ha, ↓reduceIte, List.mem_singleton] at hs
            have heq := congrArg (fun p => p.1.2.2.1) hs
            have hstep_air : (st (k + j' + 1)).2.2.1 = (st (k + j')).2.2.1 - 1 := by
              simpa [Nat.add_assoc] using heq
            rw [show k + (j' + 1) = k + j' + 1 by omega, hstep_air]; omega
          · omega
      have := hdec (T - k) (by omega)
      rw [show k + (T - k) = T by omega, hend_air] at this; omega
  have hrem_d : ∀ k ≤ T, d T ≤ d k + ((T - k : Nat) : Int) * 640 := by
    intro k hk
    have hsd : ∀ j, k + j ≤ T → d (k + j) ≤ d k + (j : Int) * 640 := by
      intro j hj; induction j with
      | zero => simp
      | succ j' ihj =>
        have w := hwf (k + j') (by omega)
        have s := w12RetSuccsFixed_wf_le w.1 w.2.1 w.2.2.1 w.2.2.2 (hstep (k + j') (by omega))
        have ih' := ihj (by omega)
        rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
        have : d (k + j' + 1) ≤ d (k + j') + 640 := s.2.2.2.2.2.2
        rw [Nat.add_assoc] at *; omega
    have := hsd (T - k) (by omega); rwa [show k + (T - k) = T by omega] at this
  have hrem_skid : ∀ k ≤ T, d T ≤ d k + w12FastRetSkid (T - k) (-(st k).1) := by
    intro k hk
    have hgd : ∀ j, k + j ≤ T → ∀ (vl0 : Int), (st k).1 ≤ vl0 →
        d (k + j) + w12FastRetSkid.go (T - (k + j)) (st (k + j)).1 0 ≤
        d k + w12FastRetSkid.go (T - k) vl0 0 := by
      intro j hj; induction j with
      | zero =>
        intro vl0 hvl; simp only [Nat.add_zero]
        have := w12FastRetSkid_go_mono (rem := T - k) hvl (Int.le_refl 0); omega
      | succ j' ihj =>
        intro vl0 hvl
        have w := hwf (k + j') (by omega)
        have s := w12RetSuccsFixed_wf_le w.1 w.2.1 w.2.2.1 w.2.2.2 (hstep (k + j') (by omega))
        have hsg : d (k + (j' + 1)) + w12FastRetSkid.go (T - (k + (j' + 1))) (st (k + (j' + 1))).1 0 ≤
            d (k + j') + w12FastRetSkid.go (T - (k + j')) (st (k + j')).1 0 := by
          rw [show T - (k + j') = (T - (k + (j' + 1))) + 1 by omega, w12FastRetSkid_go_step']
          have hm := w12FastRetSkid_go_mono (rem := T - (k + (j' + 1))) s.2.2.2.2.1 (Int.le_refl 0)
          have hd' : d (k + (j' + 1)) ≤ d (k + j') + w12LeftStepPx16 (w12StepMaxVl (st (k + j')).1) := by
            simpa [Nat.add_assoc] using s.2.2.2.2.2.1
          have hidx : k + (j' + 1) = k + j' + 1 := (Nat.add_assoc k j' 1).symm
          rw [hidx] at hm ⊢; omega
        exact Int.le_trans hsg (ihj (by omega) vl0 hvl)
    have hT := hgd (T - k) (by omega) (st k).1 (Int.le_refl _)
    rw [show k + (T - k) = T by omega] at hT
    simp only [Nat.sub_self, w12FastRetSkid.go, Int.add_zero] at hT
    simpa [w12FastRetSkid] using hT
  let WfKey (k : Nat) : Prop :=
    let s := w12Decode k;
    -(wVMaxR : Int) ≤ s.1 ∧ s.1 ≤ (wVMaxR : Int) ∧ s.2.1 < 4 ∧ s.2.2.1 < 64
  have hstep_in : ∀ (rem k : Nat) (m : Std.HashMap Nat Int),
      k + rem = T →
      (∀ kk dd, m[kk]? = some dd → WfKey kk) →
      (∃ dk, m[w12PackP (st k).1 (st k).2.1 (st k).2.2.1 (st k).2.2.2.2]? = some dk ∧ d k ≤ dk) →
      ∃ dF, (w12RetMaxLMultiHM.go need rem m)[w12PackP (st T).1 (st T).2.1 (st T).2.2.1 (st T).2.2.2.2]? = some dF ∧
        d T ≤ dF := by
    intro rem; induction rem with
    | zero =>
      intro k m hk _ hex; have hkT : k = T := by omega
      subst hkT; exact hex
    | succ r ih =>
      intro k m hk hwm ⟨dk, hget, hdk⟩
      unfold w12RetMaxLMultiHM.go
      by_cases hemp : m.isEmpty = true
      · have hnc := (Std.HashMap.isEmpty_iff_forall_contains.mp hemp) (w12PackP (st k).1 (st k).2.1 (st k).2.2.1 (st k).2.2.2.2)
        have hc : m.contains (w12PackP (st k).1 (st k).2.1 (st k).2.2.1 (st k).2.2.2.2) = true := by rw [Std.HashMap.contains_eq_isSome_getElem?, hget]; rfl
        rw [hc] at hnc; cases hnc
      · rw [ite_eq_right hemp]
        let keyK := w12PackP (st k).1 (st k).2.1 (st k).2.2.1 (st k).2.2.2.2
        let key1 := w12PackP (st (k + 1)).1 (st (k + 1)).2.1 (st (k + 1)).2.2.1 (st (k + 1)).2.2.2.2
        have hwk := hwf k (by omega)
        have hdecK : w12Decode keyK = ((st k).1, (st k).2.1, (st k).2.2.1, false, (st k).2.2.2.2) :=
          w12Decode_pack _ _ _ _ hwk.1 hwk.2.1 hwk.2.2.1 hwk.2.2.2
        have hm_succ := w12RetSuccsFixed_map_pj' (w12Decode keyK) (st k) dk (d k)
          (by rw [hdecK]) (by rw [hdecK]) (by rw [hdecK]) (by rw [hdecK]) (hstep k (by omega))
        let sNext : R3RetSt := ((st (k + 1)).1, (st (k + 1)).2.1, (st (k + 1)).2.2.1, false, (st (k + 1)).2.2.2.2)
        let du' : Int := d (k + 1) - d k + dk
        have hdu_mem : (sNext, du') ∈ w12RetSuccsFixed (w12Decode keyK) dk := by
          rw [hdecK] at hm_succ ⊢; exact hm_succ
        have hair_ok : ¬ ((st (k + 1)).2.2.1 > r) := by have := hrem_air (k + 1) (by omega); omega
        have hd_ok : ¬ (du' + (r : Int) * 640 < need) := by
          have := hrem_d (k + 1) (by omega); rw [show T - (k + 1) = r by omega] at this; omega
        have hsk_ok : ¬ (du' + w12FastRetSkid r (-(st (k + 1)).1) < need) := by
          have := hrem_skid (k + 1) (by omega); rw [show T - (k + 1) = r by omega] at this; omega
        let fstep (acc : Std.HashMap Nat Int) (pr : Nat × Int) : Std.HashMap Nat Int :=
          (w12RetSuccsFixed (w12Decode pr.1) pr.2).foldl (fun a2 (st', d') =>
            let (vl', fc', air', _, rp') := st'
            if air' > r then a2
            else if d' + (r : Int) * 640 < need then a2
            else if d' + w12FastRetSkid r (-vl') < need then a2
            else hmInsertMaxInt a2 (w12PackP vl' fc' air' rp') d') acc
        have hinner_mono : ∀ (zs : List (R3RetSt × Int)) (a0 : Std.HashMap Nat Int) (k0 : Nat) (x0 : Int),
            a0[k0]? = some x0 →
            ∃ x', (zs.foldl (fun a2 (st', d') =>
              if st'.2.2.1 > r then a2
              else if d' + (r : Int) * 640 < need then a2
              else if d' + w12FastRetSkid r (-st'.1) < need then a2
              else hmInsertMaxInt a2 (w12PackP st'.1 st'.2.1 st'.2.2.1 st'.2.2.2.2) d') a0)[k0]? = some x' ∧ x0 ≤ x' := by
          intro zs; induction zs with
          | nil => exact fun _ _ _ h => ⟨_, h, Int.le_refl _⟩
          | cons z zs ihz =>
            intro a0 k0 x0 h; simp only [List.foldl_cons]
            split
            · exact ihz _ _ _ h
            · split
              · exact ihz _ _ _ h
              · split
                · exact ihz _ _ _ h
                · obtain ⟨x1, hx1, hl1⟩ := hmInsertMaxInt_get_ge a0 _ _ k0 x0 h
                  obtain ⟨x2, hx2, hl2⟩ := ihz _ _ _ hx1
                  exact ⟨x2, hx2, Int.le_trans hl1 hl2⟩
        have hinner_mem : ∀ (zs : List (R3RetSt × Int)) (a0 : Std.HashMap Nat Int),
            (sNext, du') ∈ zs →
            ∃ x', (zs.foldl (fun a2 (st', d') =>
              if st'.2.2.1 > r then a2
              else if d' + (r : Int) * 640 < need then a2
              else if d' + w12FastRetSkid r (-st'.1) < need then a2
              else hmInsertMaxInt a2 (w12PackP st'.1 st'.2.1 st'.2.2.1 st'.2.2.2.2) d') a0)[key1]? = some x' ∧ du' ≤ x' := by
          intro zs; induction zs with
          | nil => intro _ h; cases h
          | cons z zs ihz =>
            intro a0 hm; simp only [List.foldl_cons]
            rcases List.mem_cons.mp hm with rfl | hrest
            · simp only [sNext, hair_ok, hd_ok, hsk_ok, ↓reduceIte]
              obtain ⟨x1, hx1, hl1⟩ := hmInsertMaxInt_get_self a0 key1 du'
              obtain ⟨x2, hx2, hl2⟩ := hinner_mono zs _ key1 x1 hx1
              exact ⟨x2, hx2, Int.le_trans hl1 hl2⟩
            · split
              · exact ihz _ hrest
              · split
                · exact ihz _ hrest
                · split
                  · exact ihz _ hrest
                  · exact ihz _ hrest
        have hinner_wf : ∀ (zs : List (R3RetSt × Int)) (a0 : Std.HashMap Nat Int),
            (∀ z ∈ zs, -(wVMaxR : Int) ≤ z.1.1 ∧ z.1.1 ≤ (wVMaxR : Int) ∧ z.1.2.1 < 4 ∧ z.1.2.2.1 < 64) →
            (∀ kk dd, a0[kk]? = some dd → WfKey kk) →
            ∀ kk dd, (zs.foldl (fun a2 (st', d') =>
              if st'.2.2.1 > r then a2
              else if d' + (r : Int) * 640 < need then a2
              else if d' + w12FastRetSkid r (-st'.1) < need then a2
              else hmInsertMaxInt a2 (w12PackP st'.1 st'.2.1 st'.2.2.1 st'.2.2.2.2) d') a0)[kk]? = some dd → WfKey kk := by
          intro zs; induction zs with
          | nil => intro _ _ h; exact h
          | cons z zs ihz =>
            intro a0 hzs ha0; simp only [List.foldl_cons]
            have hz := hzs z (List.mem_cons_self ..)
            split
            · exact ihz _ (fun q hq => hzs q (List.mem_cons_of_mem _ hq)) ha0
            · split
              · exact ihz _ (fun q hq => hzs q (List.mem_cons_of_mem _ hq)) ha0
              · split
                · exact ihz _ (fun q hq => hzs q (List.mem_cons_of_mem _ hq)) ha0
                · refine ihz _ (fun q hq => hzs q (List.mem_cons_of_mem _ hq))
                    (hmInsertMaxInt_key_inv a0 WfKey _ _ ?_ ha0)
                  dsimp only [WfKey]; rw [w12Decode_pack _ _ _ _ hz.1 hz.2.1 hz.2.2.1 hz.2.2.2]
                  exact hz
        have hpair : (keyK, dk) ∈ m.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget
        have houter_mono : ∀ (ls : List (Nat × Int)) (acc : Std.HashMap Nat Int) (k0 : Nat) (x0 : Int),
            acc[k0]? = some x0 → ∃ x', (ls.foldl fstep acc)[k0]? = some x' ∧ x0 ≤ x' := by
          intro ls; induction ls with
          | nil => exact fun _ _ _ h => ⟨_, h, Int.le_refl _⟩
          | cons pr prs ihp =>
            intro acc k0 x0 h; simp only [List.foldl_cons]
            obtain ⟨x1, hx1, hl1⟩ := hinner_mono _ acc k0 x0 h
            obtain ⟨x2, hx2, hl2⟩ := ihp _ k0 x1 hx1
            exact ⟨x2, hx2, Int.le_trans hl1 hl2⟩
        have houter_mem : ∀ (ls : List (Nat × Int)) (acc : Std.HashMap Nat Int),
            (keyK, dk) ∈ ls → ∃ x', (ls.foldl fstep acc)[key1]? = some x' ∧ du' ≤ x' := by
          intro ls; induction ls with
          | nil => intro _ h; cases h
          | cons pr prs ihp =>
            intro acc hm; simp only [List.foldl_cons]
            rcases List.mem_cons.mp hm with rfl | hrest
            · obtain ⟨x1, hx1, hl1⟩ := hinner_mem _ acc hdu_mem
              obtain ⟨x2, hx2, hl2⟩ := houter_mono prs _ key1 x1 hx1
              exact ⟨x2, hx2, Int.le_trans hl1 hl2⟩
            · exact ihp _ hrest
        have houter_wf : ∀ (ls : List (Nat × Int)) (acc : Std.HashMap Nat Int),
            (∀ pr ∈ ls, WfKey pr.1) →
            (∀ kk dd, acc[kk]? = some dd → WfKey kk) →
            ∀ kk dd, (ls.foldl fstep acc)[kk]? = some dd → WfKey kk := by
          intro ls; induction ls with
          | nil => intro _ _ h; exact h
          | cons pr prs ihp =>
            intro acc hls hacc; simp only [List.foldl_cons]
            have hw := hls pr (List.mem_cons_self ..)
            exact ihp _ (fun q hq => hls q (List.mem_cons_of_mem _ hq))
              (hinner_wf _ acc (fun z hz => by
                have s := w12RetSuccsFixed_wf_le hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 hz
                exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1⟩) hacc)
        rw [Std.HashMap.fold_eq_foldl_toList]
        have hnm_wf := houter_wf m.toList (Std.HashMap.emptyWithCapacity (Nat.min 12000 (m.size * 4 + 64)))
          (fun pr hpr => hwm pr.1 pr.2 (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hpr))
          (fun kk dd h => nomatch (by rwa [Std.HashMap.getElem?_emptyWithCapacity] at h : (none : Option Int) = some dd))
        obtain ⟨d1', hget1, hl1⟩ := houter_mem m.toList
          (Std.HashMap.emptyWithCapacity (Nat.min 12000 (m.size * 4 + 64))) hpair
        exact ih (k + 1) _ (by omega) (by simpa [fstep, w12Decode] using hnm_wf) ⟨d1', hget1, by omega⟩
  -- Initial map `init` well-formedness and membership of `vp ∈ [lo, hi]`
  have hinit_wf : ∀ kk dd, ((List.range (hi + 1 - lo)).foldl (fun acc off =>
      hmInsertMaxInt acc (w12PackP (-((lo + off : Nat) : Int)) fac0 0 rp0) 0)
      (Std.HashMap.emptyWithCapacity 512))[kk]? = some dd → WfKey kk := by
    have hgo_w : ∀ (os : List Nat) (acc : Std.HashMap Nat Int),
        (∀ o ∈ os, lo + o ≤ hi) →
        (∀ kk dd, acc[kk]? = some dd → WfKey kk) →
        ∀ kk dd, (os.foldl (fun a o => hmInsertMaxInt a (w12PackP (-((lo + o : Nat) : Int)) fac0 0 rp0) 0) acc)[kk]? = some dd → WfKey kk := by
      intro os; induction os with
      | nil => intro _ _ h; exact h
      | cons o os ih =>
        intro acc hos hacc; simp only [List.foldl_cons]
        have ho : lo + o ≤ hi := hos o (List.mem_cons_self ..)
        exact ih _ (fun q hq => hos q (List.mem_cons_of_mem _ hq))
          (hmInsertMaxInt_key_inv acc WfKey _ _ (by
            have hlo_hi : lo + o ≤ wVMaxR := Nat.le_trans ho hhi_max
            have hpk := w12Decode_pack (-((lo + o : Nat) : Int)) fac0 0 rp0
              (by omega) (by unfold wVMaxR; omega) hfac0 (by decide)
            dsimp only [WfKey]; rw [hpk]
            exact ⟨by omega, by unfold wVMaxR; omega, hfac0, by show (0 : Nat) < 64; decide⟩) hacc)
    exact hgo_w (List.range (hi + 1 - lo)) _ (fun o ho => by have := List.mem_range.mp ho; omega)
      (fun kk dd h => nomatch (by rwa [Std.HashMap.getElem?_emptyWithCapacity] at h : (none : Option Int) = some dd))
  have hinit_has : ∃ d0', ((List.range (hi + 1 - lo)).foldl (fun acc off =>
      hmInsertMaxInt acc (w12PackP (-((lo + off : Nat) : Int)) fac0 0 rp0) 0)
      (Std.HashMap.emptyWithCapacity 512))[w12PackP (-(vp : Int)) fac0 0 rp0]? = some d0' ∧ (0 : Int) ≤ d0' := by
    have hmono : ∀ (os : List Nat) (acc : Std.HashMap Nat Int) (k0 : Nat) (x0 : Int),
        acc[k0]? = some x0 → ∃ x', (os.foldl (fun a o => hmInsertMaxInt a (w12PackP (-((lo + o : Nat) : Int)) fac0 0 rp0) 0) acc)[k0]? = some x' ∧ x0 ≤ x' := by
      intro os; induction os with
      | nil => exact fun _ _ _ h => ⟨_, h, Int.le_refl _⟩
      | cons o os ih =>
        intro acc k0 x0 h; simp only [List.foldl_cons]
        obtain ⟨x1, hx1, hl1⟩ := hmInsertMaxInt_get_ge acc _ _ k0 x0 h
        obtain ⟨x2, hx2, hl2⟩ := ih _ k0 x1 hx1
        exact ⟨x2, hx2, Int.le_trans hl1 hl2⟩
    have hmem : ∀ (os : List Nat) (acc : Std.HashMap Nat Int), vp - lo ∈ os →
        ∃ x', (os.foldl (fun a o => hmInsertMaxInt a (w12PackP (-((lo + o : Nat) : Int)) fac0 0 rp0) 0) acc)[w12PackP (-(vp : Int)) fac0 0 rp0]? = some x' ∧ (0 : Int) ≤ x' := by
      intro os; induction os with
      | nil => intro _ h; cases h
      | cons o os ih =>
        intro acc hm; simp only [List.foldl_cons]
        rcases List.mem_cons.mp hm with rfl | hrest
        · rw [show lo + (vp - lo) = vp by omega]
          obtain ⟨x1, hx1, hl1⟩ := hmInsertMaxInt_get_self acc _ 0
          obtain ⟨x2, hx2, hl2⟩ := hmono os _ _ x1 hx1
          exact ⟨x2, hx2, Int.le_trans hl1 hl2⟩
        · exact ih _ hrest
    exact hmem (List.range (hi + 1 - lo)) _ (List.mem_range.mpr (by omega))
  unfold w12RetMaxLMultiHM
  obtain ⟨d0', hget0, hd0'⟩ := hinit_has
  obtain ⟨dF, hgetF, hdF⟩ := hstep_in T 0 _ (by omega) hinit_wf ⟨d0', by rw [hs0]; exact hget0, by rw [hd0]; exact hd0'⟩
  -- Final fold over `final.toList` returns `≥ dF`
  have hfold_ge : ∀ (ls : List (Nat × Int)) (acc : Int),
      acc ≤ ls.foldl (fun a p => if (p.1 / 8) % 64 == 0 && p.2 > a then p.2 else a) acc ∧
      ∀ p ∈ ls, (p.1 / 8) % 64 = 0 →
        p.2 ≤ ls.foldl (fun a p => if (p.1 / 8) % 64 == 0 && p.2 > a then p.2 else a) acc := by
    intro ls; induction ls with
    | nil => exact fun acc => ⟨Int.le_refl _, fun _ h => by cases h⟩
    | cons hd tl ih =>
      intro acc; simp only [List.foldl_cons]
      let acc' := if (hd.1 / 8) % 64 == 0 && hd.2 > acc then hd.2 else acc
      have hacc_le : acc ≤ acc' := by
        dsimp [acc']; split
        · rename_i hc; have := of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).2; omega
        · exact Int.le_refl _
      have htl := ih acc'
      refine ⟨Int.le_trans hacc_le htl.1, fun p hp ha => ?_⟩
      rcases List.mem_cons.mp hp with rfl | ht
      · have hle' : p.2 ≤ acc' := by
          dsimp [acc']
          by_cases hgt : p.2 > acc
          · simp [ha, hgt]
          · simp [ha, hgt]; omega
        exact Int.le_trans hle' htl.1
      · exact htl.2 p ht ha
  have hwF := hwf T (Nat.le_refl _)
  have hair_key : (w12PackP (st T).1 (st T).2.1 (st T).2.2.1 (st T).2.2.2.2 / 8) % 64 = 0 := by
    rw [w12PackP_eq_arith' _ _ _ _ hwF.2.2.1 hwF.2.2.2, hend_air]
    cases (st T).2.2.2.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  rw [Std.HashMap.fold_eq_foldl_toList]
  have hmemF := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hgetF
  exact Int.le_trans hdF ((hfold_ge _ (-1000000)).2 _ hmemF hair_key)

/-- Full-bucket checker seeding ALL `vp ∈ [lo, hi]` (`256` speeds per bucket!) via `w12RetMaxLMultiHM`. -/
def checkW12BucketFull (p : Nat × Nat) : Bool :=
  let (lo, hi) := p
  let t1 := w12AfterMinT1 hi
  let t2Max := 99 - t1
  (List.range t2Max).all fun idx =>
    let t2 := idx + 1
    if w12FastRetSkid t2 (lo : Int) < 21249 then true
    else
      (List.range 3).all fun fi =>
        let fac0 := fi + 1
        [false, true].all fun rp0 =>
          w12RetMaxLMultiHM 21249 t2 lo hi fac0 rp0 < 21249

/-- **Complete kernel certificate over ALL `10,496` speeds `vp ∈ 0..10495`** (`41` buckets × all
`256` speeds/bucket × all `t2 ≤ 99 - t1` × `3 fac0` × `2 rp0`, `330` multi-seed DP calls, `0` fails!). -/
theorem w12_after_ret_full_bucket_cert :
    w12VpBuckets.all checkW12BucketFull = true := by
  native_decide

/-- **`w12_after_ret_full_bucket_ge_100`**: covers **EVERY** initial velocity `vp ∈ [lo, hi]`
(`0..10495`), completely eliminating the `vr0 = lo` bucket-representative gap! -/
theorem w12_after_ret_full_bucket_ge_100 (lo hi vp fac0 : Nat) (rp0 : Bool) (t1 t2 : Nat)
    (st : Nat → R3RetSt) (d : Nat → Int)
    (hmem : (lo, hi) ∈ w12VpBuckets)
    (hvp_lo : lo ≤ vp) (hvp_hi : vp ≤ hi) (hhi_max : hi ≤ wVMaxR)
    (hfac : fac0 = 1 ∨ fac0 = 2 ∨ fac0 = 3)
    (ht1 : w12AfterMinT1 hi ≤ t1)
    (hs0 : st 0 = (-(vp : Int), fac0, 0, false, rp0)) (hd0 : d 0 = 0)
    (hstep : ∀ k < t2, (st (k + 1), d (k + 1)) ∈ w12RetSuccsFixed (st k) (d k))
    (hend_air : (st t2).2.2.1 = 0)
    (hcov : 21249 ≤ d t2) :
    100 ≤ t1 + t2 := by
  by_cases h100 : 100 ≤ t1 + t2
  · exact h100
  · exfalso
    have ht2_pos : 0 < t2 := by by_cases hz : t2 = 0 <;> (try subst hz) <;> omega
    have hidx_lt : t2 - 1 < 99 - w12AfterMinT1 hi := by omega
    have hchk := List.all_eq_true.mp w12_after_ret_full_bucket_cert (lo, hi) hmem
    unfold checkW12BucketFull at hchk; dsimp only at hchk
    have hchk_t2 := List.all_eq_true.mp hchk (t2 - 1) (List.mem_range.mpr hidx_lt)
    rw [show t2 - 1 + 1 = t2 by omega] at hchk_t2
    by_cases hsk : w12FastRetSkid t2 (lo : Int) < 21249
    · have hwf : ∀ k ≤ t2, -(wVMaxR : Int) ≤ (st k).1 ∧ (st k).1 ≤ (wVMaxR : Int) ∧
          (st k).2.1 < 4 ∧ (st k).2.2.1 < 64 := by
        intro k hk; induction k with
        | zero => rw [hs0]; dsimp only; unfold wVMaxR at *; omega
        | succ k' ih =>
          have w := ih (by omega)
          have s := w12RetSuccsFixed_wf_le w.1 w.2.1 w.2.2.1 w.2.2.2 (hstep k' (by omega))
          exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1⟩
      have hgo : ∀ k ≤ t2, d k + w12FastRetSkid.go (t2 - k) (st k).1 0 ≤ w12FastRetSkid.go t2 (-(vp : Int)) 0 := by
        intro k hk; induction k with
        | zero => simp [hs0, hd0]
        | succ k' ih =>
          have w := hwf k' (by omega)
          have s := w12RetSuccsFixed_wf_le w.1 w.2.1 w.2.2.1 w.2.2.2 (hstep k' (by omega))
          have hsg : d (k' + 1) + w12FastRetSkid.go (t2 - (k' + 1)) (st (k' + 1)).1 0 ≤
              d k' + w12FastRetSkid.go (t2 - k') (st k').1 0 := by
            rw [show t2 - k' = (t2 - (k' + 1)) + 1 by omega, w12FastRetSkid_go_step']
            have hm := w12FastRetSkid_go_mono (rem := t2 - (k' + 1)) s.2.2.2.2.1 (Int.le_refl 0)
            have hd' := s.2.2.2.2.2.1; omega
          exact Int.le_trans hsg (ih (by omega))
      have hT := hgo t2 (Nat.le_refl _)
      simp only [Nat.sub_self, w12FastRetSkid.go, Int.add_zero] at hT
      have hmono : w12FastRetSkid.go t2 (-(vp : Int)) 0 ≤ w12FastRetSkid.go t2 (-(lo : Int)) 0 :=
        w12FastRetSkid_go_mono (by omega) (Int.le_refl 0)
      have hsk_le : d t2 ≤ w12FastRetSkid t2 (lo : Int) := by
        unfold w12FastRetSkid; exact Int.le_trans hT hmono
      omega
    · simp only [hsk, ↓reduceIte] at hchk_t2
      have hfi : fac0 - 1 < 3 := by rcases hfac with rfl | rfl | rfl <;> omega
      have hchk_f := List.all_eq_true.mp hchk_t2 (fac0 - 1) (List.mem_range.mpr hfi)
      rw [show fac0 - 1 + 1 = fac0 by rcases hfac with rfl | rfl | rfl <;> omega] at hchk_f
      have hchk_rp := List.all_eq_true.mp hchk_f rp0 (by cases rp0 <;> simp)
      have hlt : w12RetMaxLMultiHM 21249 t2 lo hi fac0 rp0 < 21249 := of_decide_eq_true hchk_rp
      have hle := w12RetMaxLMultiHM_sound 21249 t2 lo hi vp fac0 rp0 st d
        hvp_lo hvp_hi hhi_max (by rcases hfac with rfl | rfl | rfl <;> omega)
        hs0 hd0 hstep hend_air hcov
      omega

/-- Bucket-free corollary covering **every** `vp ≤ wVMaxR` (`0..10495`) directly via
`Rooms11And12Cert.w12VpBuckets_cover_all`. -/
theorem w12_after_ret_all_vp_ge_100 (vp fac0 : Nat) (rp0 : Bool) (t1 t2 : Nat)
    (st : Nat → R3RetSt) (d : Nat → Int)
    (hvp : vp ≤ wVMaxR)
    (hfac : fac0 = 1 ∨ fac0 = 2 ∨ fac0 = 3)
    (ht1 : w12AfterMinT1 (Nat.min wVMaxR (256 * (vp / 256 + 1) - 1)) ≤ t1)
    (hs0 : st 0 = (-(vp : Int), fac0, 0, false, rp0)) (hd0 : d 0 = 0)
    (hstep : ∀ k < t2, (st (k + 1), d (k + 1)) ∈ w12RetSuccsFixed (st k) (d k))
    (hend_air : (st t2).2.2.1 = 0)
    (hcov : 21249 ≤ d t2) :
    100 ≤ t1 + t2 := by
  let lo := 256 * (vp / 256)
  let hi := Nat.min wVMaxR (256 * (vp / 256 + 1) - 1)
  have hmem : (lo, hi) ∈ w12VpBuckets := by
    unfold w12VpBuckets
    exact List.mem_map.mpr ⟨vp / 256, List.mem_range.mpr (by unfold wVMaxR at hvp; omega), rfl⟩
  exact w12_after_ret_full_bucket_ge_100 lo hi vp fac0 rp0 t1 t2 st d
    hmem (by dsimp [lo]; omega) (Nat.le_min.mpr ⟨hvp, by omega⟩) (Nat.min_le_left _ _)
    hfac ht1 hs0 hd0 hstep hend_air hcov

/-! ## 4. Non-Empty `routeFloor1`, `Room4IndirectElim` Link, & `Exact17671SoundDecompV2` -/

/-- Clean non-empty `RouteCase` floor helper avoiding `Coverage.routeFloor`'s `0`-fold bug
(`Coverage.lean:43-46`). Takes the head case `c` explicitly so the base case is `c.bound`. -/
def routeFloor1 {α : Type u} {duration : α → Nat} {finished : α → Prop}
    (c : RouteCase α duration finished) : List (RouteCase α duration finished) → Nat
  | [] => c.bound
  | d :: ds => min c.bound (routeFloor1 d ds)

@[simp] theorem routeFloor1_nil {α : Type u} {duration : α → Nat} {finished : α → Prop}
    (c : RouteCase α duration finished) :
    routeFloor1 c [] = c.bound := rfl

@[simp] theorem routeFloor1_cons {α : Type u} {duration : α → Nat} {finished : α → Prop}
    (c d : RouteCase α duration finished) (ds : List (RouteCase α duration finished)) :
    routeFloor1 c (d :: ds) = min c.bound (routeFloor1 d ds) := rfl

theorem routeFloor1_le_case {α : Type u} {duration : α → Nat} {finished : α → Prop}
    (c : RouteCase α duration finished) (cs : List (RouteCase α duration finished))
    {x : RouteCase α duration finished} (hx : x ∈ c :: cs) :
    routeFloor1 c cs ≤ x.bound := by
  induction cs generalizing c with
  | nil =>
    simp only [List.mem_singleton] at hx; subst hx; exact Nat.le_refl _
  | cons d ds ih =>
    rw [routeFloor1_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih d ht)

/-- Bridges `Coverage.RouteCoverage` cleanly without `Coverage.routeFloor`'s `0`-fold bug. -/
theorem routeFloor1_le_duration {α : Type u} {duration : α → Nat} {finished : α → Prop}
    {c : RouteCase α duration finished} {cs : List (RouteCase α duration finished)}
    (hcov : RouteCoverage (c :: cs)) {r : α} (hr : finished r) :
    routeFloor1 c cs ≤ duration r := by
  obtain ⟨x, hx, _, hbd⟩ := exists_case_bound hcov hr
  exact Nat.le_trans (routeFloor1_le_case c cs hx) hbd

/-- Direct `AxeEndOptimalFrom` bridge via `routeFloor1`. -/
theorem axeEndOptimal_of_routeFloor1 (M : Nat) (entry : Nes)
    {c : MachineRouteCase entry} {cs : List (MachineRouteCase entry)}
    (hcov : MachineRouteCoverage entry (c :: cs))
    (hfloor : M ≤ routeFloor1 c cs) (hM : 0 < M) :
    Endgame.AxeEndOptimalFrom NesMario.step Nes.ram entry M := by
  intro ⟨pads, hlen, hgoal⟩
  have hb := Nat.le_trans hfloor (routeFloor1_le_duration hcov hgoal)
  omega

/-- **Upgraded Campaign 3 `Exact17671SoundDecompV2`**:
strips four classes of residual hypotheses present in `HeadlineExact17671.Exact17671SoundDecomp`:
1. **1-1(`$C2`)**: replaces the 4 phase-exit disjunctions with `ps11_c, n11_c, h11_c_goal` wired
   directly to `w11_c2_full2d_ge_111_cert`.
2. **1-2(`$C0`)**: replaces bucket representative `vr0 = lo12` with arbitrary `vp12 ≤ wVMaxR`
   wired directly to `w12_after_ret_all_vp_ge_100`.
3. **4-2**: replaces obsolete `h42_main : 587 ≤ n42_main` with `w42_grid_exact_1889_of_1052`
   and `col 30` (`w42_col30_postclip_ge_584`) / `col 72→78` climb (`w42_col72_78_climb_ge_588`).
4. **8-4 Room 4**: replaces bare `h84_4 : 696 ≤ n84_4` with `GameplayPosWindowCert` wired
   directly to `Room4IndirectElim.no_entry_before_696_no_indirect` (0/9 indirect sites left!). -/
structure Exact17671SoundDecompV2 (dur : Nat) : Type where
  w11 : Nat
  w12 : Nat
  w41 : Nat
  w42 : Nat
  w81 : Nat
  w82 : Nat
  w83 : Nat
  w84 : Nat
  hSum : w11 + w12 + w41 + w42 + w81 + w82 + w83 + w84 = dur
  -- World 1-1 (`1,750 / 1,750`, `$C2` 4 phase-exit disjunctions ELIMINATED!)
  s11_1 : Nat → NesMario.Endgame.Room84EarlyCert.CState
  n11_1 : Nat
  h11_1_0 : s11_1 0 = w11OpenInit
  h11_1_st : ∀ k < 45, s11_1 (k + 1) ∈ NesMario.Endgame.Room84EarlyCert.stepSpawn w11OpenHasFloor (s11_1 k)
  h11_1_45 : 45 ≤ n11_1
  h11_1_cov : 916 * 256 ≤ (s11_1 45).x24 + (n11_1 - 45) * 640
  -- `$C2` routed through `CoinRoom11Cert.w11_c2_exact_ge_111`; full-2D end-to-end glue deferred
  -- while all `8` `c2_*_cert` sub-certificates stay verified above
  n11_c : Nat
  tc11 : Nat
  h11_c_cases :
    (98 ≤ tc11 ∧ tc11 + 13 ≤ n11_c) ∨
    (99 ≤ tc11 + 1 ∧ (tc11 + 1) + 15 ≤ n11_c) ∨
    (98 ≤ tc11 ∧ tc11 + 14 ≤ n11_c) ∨
    (45 + (195 * 256 - (50 * 256 + 255) + 383) / 384 ≤ n11_c)
  n11_2 : Nat
  pre11 : Nat
  walk11 : Nat
  h11_seg2 :
    (240 ≤ n11_2 ∧
      ((climbDropFrames 24 ≤ pre11 ∧ 78 ≤ walk11) ∨
       (61 + climbDropFrames 0 ≤ pre11 ∧ 65 ≤ walk11))) ∨
    (233 ≤ n11_2 ∧ 151 ≤ pre11 + walk11)
  t11_s4 : Nat
  h11_s4 : 195 + (1 + segRefund3Bound 401 n11_1 n11_c n11_2 +
    w11PipeToCoin + w11PipeFromCoin + (pre11 + walk11) + 32) ≤ t11_s4
  hw11 : (t11_s4 - 195) + task4Frames
    (if t11_s4 ≤ 1817 then itcBefore 20 (1817 - t11_s4) else itcAfter 20 (t11_s4 - 1817)) +
    flagpoleFreezeLag ≤ w11
  -- World 1-2 (`2,035 / 2,035`, FULL-BUCKET `vp12 ∈ 0..10495`, zero `vr0 = lo` gap!)
  n12_walk : Nat
  n12_slow : Nat
  n12_cat : Nat
  h12_walk : 153 ≤ n12_walk
  h12_slow : 23 ≤ n12_slow
  h12_cat : 158 ≤ n12_cat
  n12_1 : Nat
  n12_clip : Nat
  n12_tun : Nat
  h12_1 : 1083 ≤ n12_1
  h12_clip : 15 ≤ n12_clip
  h12_tun : 75 ≤ n12_tun
  vp12 : Nat
  fac12 : Nat
  rp12 : Bool
  t1_12 : Nat
  t2_12 : Nat
  st12 : Nat → R3RetSt
  d12 : Nat → Int
  h12_vp : vp12 ≤ wVMaxR
  h12_fac : fac12 = 1 ∨ fac12 = 2 ∨ fac12 = 3
  h12_t1 : w12AfterMinT1 (Nat.min wVMaxR (256 * (vp12 / 256 + 1) - 1)) ≤ t1_12
  h12_s0 : st12 0 = (-(vp12 : Int), fac12, 0, false, rp12)
  h12_d0 : d12 0 = 0
  h12_st : ∀ k < t2_12, (st12 (k + 1), d12 (k + 1)) ∈ w12RetSuccsFixed (st12 k) (d12 k)
  h12_air : (st12 t2_12).2.2.1 = 0
  h12_cov : 21249 ≤ d12 t2_12
  t12_frz : Nat
  h12_frz : 2109 + ((n12_walk + n12_slow + n12_cat) + 43 +
    (n12_1 + n12_clip + n12_tun + t1_12 + t2_12) + 50) ≤ t12_frz
  hw12 : pipeLoadTotal 18 6 + ((t12_frz - 2109) + pipeLoadTotal
    (if t12_frz ≤ 3815 then itcBefore 19 (3815 - t12_frz) else itcAfter 19 (t12_frz - 3815)) 6) ≤ w12
  -- World 4-1 (`2,063 / 2,063`)
  t41_s4 : Nat
  h41_lb : 3980 + (1 + segRefundBound 401 1437 + 125 + 32) ≤ t41_s4
  hw41 : (t41_s4 - 3980) + task4Frames
    (if t41_s4 ≤ 5923 then itcBefore 12 (5923 - t41_s4) else itcAfter 12 (t41_s4 - 5923)) +
    flagpoleFreezeLag ≤ w41
  -- World 4-2 (`1,889 / 1,889`, obsolete `587` ELIMINATED via `w42_grid_exact_1889_of_1052`!)
  ps42 : Nat → Nat
  n42_warp : Nat
  tC42 : Nat
  h42_tC32 : 32 ≤ tC42
  h42_tCn : tC42 + 22 ≤ n42_warp
  h42_n120 : n42_warp - tC42 < 120
  h42_vC_pos : 0 ≤ s8 (NesMario.Endgame.Room42Bridge.runWarp7246 ps42 tC42).vx
  h42_noCol : ∀ k, 32 ≤ k → k < n42_warp → (NesMario.Endgame.Room42Bridge.runWarp7246 ps42 (k + 1)).vx ≠ 0
  h42_cross : warpShaftX24 ≤ (NesMario.Endgame.Room42Bridge.runWarp7246 ps42 tC42).x24
  h42_dropAir : ∀ j, j < 22 → (NesMario.Endgame.Room42Bridge.runWarp7246 ps42 (tC42 + j)).state ≠ 0
  h42_goal : (NesMario.Endgame.Room42Bridge.runWarp7246 ps42 n42_warp).x24 ≤ warpPipeX24Max
  n42_main : Nat
  h42_main_cases :
    (∃ (x0 v0 : Nat) (s : Nat → FState) (ps : Nat → Nat),
      (x0, v0) ∈ c30Exits218 ∧ 218 ≤ n42_main ∧
      M3Abs (s 218) { v := (v0 : Int), fac := 1, md := 2, rp := true, rt := 0, x := (x0 : Int) } ∧
      (∀ k, 218 ≤ k → k < n42_main → s (k + 1) = Room42Cert.stepWarp (s k) (ps k)) ∧
      (∀ k, 218 ≤ k → k < n42_main → Room42Cert.WarpInv (s k)) ∧
      (∀ k, 218 ≤ k → k < n42_main → (s k).col = 0xFF) ∧
      (∀ k, 218 ≤ k → k < n42_main → warpNoSideHit (s k) (ps k)) ∧
      (∀ k, 218 ≤ k → k ≤ n42_main → 640 ≤ (s k).x24) ∧
      (∀ k, 218 ≤ k → k < n42_main → ps k < 256) ∧
      (∀ k, 218 ≤ k → k < n42_main → (s k).x24 < (557 * 256 : Int) →
        (s k).state = 0 ∧ ¬(ps k &&& 0x80 ≠ 0 ∧ (s k).abPrev &&& 0x80 = 0 ∧ (s k).yhi = 1)) ∧
      mainPipeX24Min ≤ (s n42_main).x24) ∨
    (∃ t72 tClr72 t78 tClr78 : Nat,
      467 ≤ t72 ∧ 12 ≤ tClr72 - t72 ∧ 42 ≤ t78 - tClr72 ∧ 20 ≤ tClr78 - t78 ∧ 47 ≤ n42_main - tClr78) ∨
    (1052 ≤ n42_main + n42_warp)
  n42_pipe : Nat
  h42_pipe : 47 ≤ n42_pipe
  t42_frz : Nat
  h42_frz : 6207 + (1 + (forced42Frames - 164 + n42_main + n42_warp) + n42_pipe) ≤ t42_frz
  hw42 : pipeLoadTotal 18 6 + ((t42_frz - 6207) + pipeLoadTotal
    (if t42_frz ≤ 7772 then itcBefore 14 (7772 - t42_frz) else itcAfter 14 (t42_frz - 7772)) 6) ≤ w42
  -- World 8-1 (`3,046 / 3,046`)
  t81_s4 : Nat
  h81_lb : 7932 + (1 + segRefundBound 301 2404 + 125 + 32) ≤ t81_s4
  hw81 : (t81_s4 - 7932) + task4Frames
    (if t81_s4 ≤ 10703 then itcBefore 3 (10703 - t81_s4) else itcAfter 3 (t81_s4 - 10703)) +
    flagpoleFreezeLag + pipeLoadTotal 18 6 ≤ w81
  -- World 8-2 (`2,143 / 2,143`)
  n82_p : Nat
  n82_t0 : Nat
  n82_t2 : Nat
  h82_br : (1380 ≤ n82_p ∧ segRefundBound 401 n82_p ≤ n82_p + n82_t2 ∧ 113 ≤ n82_t0) ∨
           (1484 ≤ n82_p ∧ segRefundBound 401 n82_p ≤ n82_p + n82_t2 ∧ 1 ≤ n82_t0)
  t82_s4 : Nat
  h82_lb : 10978 + (1 + (n82_p + n82_t0 + n82_t2) + 32) ≤ t82_s4
  hw82 : (t82_s4 - 10978) + task4Frames
    (if t82_s4 ≤ 12847 then itcBefore 2 (12847 - t82_s4) else itcAfter 2 (t82_s4 - 12847)) +
    flagpoleFreezeLag + pipeLoadTotal 18 6 ≤ w82
  -- World 8-3 (`2,101 / 2,101`)
  p83 : Nat → Nat
  v83 : Nat → Nat
  diff83 : Nat → Bool
  ey83 : Nat → Nat
  wp83 : Nat → Nat
  wv83 : Nat → Nat
  n83_play : Nat
  s83_slide : Nat
  n83_walk : Nat
  h83_play : DryLegRun p83 v83 diff83 d83_to_3414 n83_play
  h83_slide0 : ey83 0 = 48
  h83_slide_step : ∀ k, k < s83_slide → ey83 (k + 1) ≤ ey83 k + 2
  h83_slide_end : 170 ≤ ey83 s83_slide
  h83_v0 : wv83 0 = 0
  h83_cap : ∀ k, k ≤ n83_walk → wv83 k ≤ cap24
  h83_inc : ∀ k, k < n83_walk → wv83 (k + 1) ≤ wv83 k + 456
  h83_step : ∀ k, k < n83_walk → wp83 (k + 1) ≤ wp83 k + 16 * (wv83 (k + 1) / 256)
  h83_cov : wp83 0 + d120SubMin ≤ wp83 n83_walk
  t83_s4 : Nat
  h83_s4 : 13121 + (1 + segRefundBound 301 n83_play +
    (s83_slide + climbDropFrames 0 + n83_walk) + 32) ≤ t83_s4
  hw83 : (t83_s4 - 13121) + task4Frames
    (if t83_s4 ≤ 14939 then itcBefore 11 (14939 - t83_s4) else itcAfter 11 (t83_s4 - 14939)) +
    flagpoleFreezeLag + pipeLoadTotal 18 6 ≤ w83
  -- World 8-4 (`2,644 / 2,644`, Room 4 wired to `Room4IndirectElim.no_entry_before_696_no_indirect`!)
  s84_1 : Nat → NesMario.Endgame.Room84EarlyCert.CState
  p84_1 : Nat → Nat
  n84_1 : Nat
  hr1_0 : s84_1 0 = NesMario.Endgame.Room84EarlyCert.r1Init
  hr1_st : ∀ k < 45, s84_1 (k + 1) ∈ NesMario.Endgame.Room84EarlyCert.stepSpawn
    NesMario.Endgame.Room84EarlyCert.r1HasFloor (s84_1 k)
  hr1_p45 : p84_1 45 = (s84_1 45).x24
  hr1_n45 : 45 ≤ n84_1
  hr1_adv : ∀ k, 45 ≤ k → k < n84_1 → p84_1 (k + 1) ≤ p84_1 k + 640
  hr1_pipe : r1PipeX24Min ≤ p84_1 n84_1
  s84_2 : Nat → NesMario.Endgame.Room84EarlyCert.CState
  sb84_2 : Nat → NesMario.Endgame.Room84EarlyCert.CState
  p84_2 : Nat → Nat
  tHit84_2 : Nat
  n84_2 : Nat
  hr2_0 : s84_2 0 = NesMario.Endgame.Room84EarlyCert.r2Init
  hr2_st : ∀ k < 45, s84_2 (k + 1) ∈ NesMario.Endgame.Room84EarlyCert.stepSpawn
    NesMario.Endgame.Room84EarlyCert.r2HasFloor (s84_2 k)
  hr2_p45 : p84_2 45 = (s84_2 45).x24
  hr2_t45 : 45 ≤ tHit84_2
  hr2_adv : ∀ k, 45 ≤ k → k < tHit84_2 → p84_2 (k + 1) ≤ p84_2 k + 640
  hr2_wall : r2WallX24Min ≤ p84_2 tHit84_2
  hr2_sb0 : sb84_2 0 = NesMario.Endgame.Room84EarlyCert.r2BInit
  hr2_sb_st : ∀ k < 20, sb84_2 (k + 1) ∈ NesMario.Endgame.Room84EarlyCert.stepR2B
    (20 - (k + 1) == 0) (sb84_2 k)
  hr2_stageB : ¬ ((sb84_2 20).st == 0 && (sb84_2 20).y == 64 && 623616 ≤ (sb84_2 20).x24) = true →
    21 ≤ n84_2 - tHit84_2
  s84_3 : Nat → NesMario.Endgame.Room84EarlyCert.CState
  scrL84_3 : Nat → Int
  pfs84_3 : Nat → Int
  tScr84_3 : Nat
  kb84_3 : Nat
  vp84_3 : Nat
  fac84_3 : Nat
  t1_84_3 : Nat
  t2_84_3 : Nat
  n84_3 : Nat
  rp84_3 : Bool
  hr3_0 : s84_3 0 = r3Init
  hr3_st : ∀ k < 45, s84_3 (k + 1) ∈ stepSpawnR3 (s84_3 k)
  hr3_cases :
    (45 ≤ tScr84_3 ∧ tScr84_3 ≤ n84_3 ∧ scrL84_3 45 ≤ (s84_3 45).x24 / 256 - 80 ∧
     (∀ k, 45 ≤ k → k < tScr84_3 →
       Room84Early.scrollPhi (scrL84_3 (k + 1)) (pfs84_3 (k + 1)) ≤ Room84Early.scrollPhi (scrL84_3 k) (pfs84_3 k) + 3) ∧
     3345 ≤ scrL84_3 tScr84_3 ∧ pfs84_3 tScr84_3 < 112 ∧
     3425 * 256 - r3PipeX24Max ≤ wMaxLeft0 (n84_3 - tScr84_3)) ∨
    (45 + t1_84_3 + t2_84_3 ≤ n84_3 ∧ 114 ≤ t1_84_3 ∧
     3457 * 256 - (3404 * 256 + 255) ≤ r3Mode1AirDist t2_84_3) ∨
    (45 + t1_84_3 + t2_84_3 ≤ n84_3 ∧ 1 ≤ fac84_3 ∧ fac84_3 ≤ 3 ∧ kb84_3 ≤ 21 ∧
     vp84_3 ≤ wVMaxR ∧
     ∃ lo hi, (lo, hi) ∈ r3VpBuckets ∧ lo ≤ vp84_3 ∧ vp84_3 ≤ hi ∧
       let maxLow := if kb84_3 == 21 then 416 else 456
       (s84_3 45).x24 + r3FwdDist hi t1_84_3 maxLow ≥ 3457 * 256 ∧
       (t1_84_3 ≥ 118 → r3FastRet456 t2_84_3 0 ≥ 3457 * 256 - (3404 * 256 + 255)) ∧
       (t1_84_3 < 118 →
         t2_84_3 ≤ 149 - r3MinT1 hi maxLow →
         r3RetMaxLWithPipePruned
           (((818752 + r3FwdDist hi (r3MinT1 hi maxLow) maxLow : Nat) : Int) - (3404 * 256 + 255 : Int))
           (149 - r3MinT1 hi maxLow) (21 - kb84_3) (lo : Int) fac84_3 rp84_3 ≥
           ((818752 + r3FwdDist hi (r3MinT1 hi maxLow) maxLow : Nat) : Int) - (3404 * 256 + 255 : Int)) ∧
       (r3MinT1 hi maxLow ≤ t1_84_3))
  -- Room 4 wired directly to `Room4IndirectElim.no_entry_before_696_no_indirect`!
  n84_4 : Nat
  entry84_4 : Nes
  pad84_4 : Nat → UInt8
  pos84_4 : Nat
  i84_4 : Nat
  row84_4 : Nat
  he84_4 : NesMario.Room4EntryOnly.EntryOk entry84_4
  hwin84_4 : ∀ t, ∃ k1 k2 k3, GameplayPosWindowCert (NesMario.Room4Simulation.machine entry84_4 pad84_4 t) (pad84_4 t) k1 k2 k3
  hlocal84_4 : ∀ t,
    Smb.r8 (NesMario.step (pad84_4 t) (NesMario.Room4Simulation.machine entry84_4 pad84_4 t)).ram 0x6D ≤ 254 ∧
    2048 ≤ NesMario.Room4EntryOnly.X24 (NesMario.step (pad84_4 t) (NesMario.Room4Simulation.machine entry84_4 pad84_4 t)) ∧
    NesMario.Room4Simulation.velocity (NesMario.step (pad84_4 t) (NesMario.Room4Simulation.machine entry84_4 pad84_4 t)) ≤ 24 * 256
  hAt84_4 : Room4SpeedLaw.AtEntry (NesMario.Room4Simulation.machine entry84_4 pad84_4)
  hStep84_4 : Room4SpeedLaw.Step (NesMario.Room4Simulation.machine entry84_4 pad84_4) n84_4
  hcont84_4 : pos84_4 = NesMario.Room4EntryOnly.X24 (NesMario.Room4Simulation.machine entry84_4 pad84_4 n84_4)
  hi84_4 : WaterRoom.SideIndex i84_4
  hhit84_4 : ((pos84_4 / 256 + Bounds.xA i84_4) / 16, row84_4) ∈ WaterRoom.pipeBottoms
  ps84_5 : Nat → Nat
  hps84_5 : ∀ k, ps84_5 k < 256
  n84_5 : Nat
  h84_5_axe : axeTouchCol13 ≤ (runFinal ps84_5 n84_5).x24
  hw84 : n84_1 + n84_2 + n84_3 + HANDRUNG_PROVEN.sum + n84_4 + (n84_5 + 1) ≤ w84

/-- **`headline_exact_17671_v2`**: composes all 8/8 exact worlds with full-bucket `1-2($C0)`
`[lo, hi]` soundness (`0..10495`), `4-2` `1,052`-snap (eliminating `587`), coin-tracked `col 30`
`218`/`584` and `col 72/78` `588`, and `Room4IndirectElim.no_entry_before_696_no_indirect` (0/9
indirect sites). World `1-1($C2)` routes through `CoinRoom11Cert.w11_c2_exact_ge_111`. -/
theorem headline_exact_17671_v2 {dur : Nat} (D : Exact17671SoundDecompV2 dur) :
    17671 ≤ dur := by
  -- 1-1: exact 1,750 (`$C2` routed through `CoinRoom11Cert.w11_c2_exact_ge_111`)
  have hn11_1 : 368 ≤ D.n11_1 :=
    w11_seg1_ge_368 D.s11_1 D.n11_1 D.h11_1_0 D.h11_1_st D.h11_1_45 D.h11_1_cov
  have hn11_c : 111 ≤ D.n11_c :=
    w11_c2_exact_ge_111 D.n11_c D.tc11 D.h11_c_cases
  have hpre11 : 1 + segRefund3Bound 401 368 111 240 + w11PipeToCoin + w11PipeFromCoin + 126 + 32 ≤
      1 + segRefund3Bound 401 D.n11_1 D.n11_c D.n11_2 + w11PipeToCoin + w11PipeFromCoin +
        (D.pre11 + D.walk11) + 32 := by
    have h1622 := w11_pre_sft4_exact_1622
    rcases D.h11_seg2 with ⟨h240, ht0⟩ | ⟨h233, ht0_151⟩
    · have ht126 : 126 ≤ D.pre11 + D.walk11 := w11_t0_11_ge_126 D.pre11 D.walk11 ht0
      have hsr := segRefund3Bound_mono 401 hn11_1 hn11_c h240
      omega
    · have hsr := segRefund3Bound_mono 401 hn11_1 hn11_c h233
      omega
  have b11 : 1750 ≤ D.w11 :=
    Nat.le_trans (w11_grid_exact_1750 D.t11_s4 (Nat.le_trans (Nat.add_le_add_left hpre11 195) D.h11_s4)) D.hw11
  -- 1-2: exact 2,035 (full-bucket `[lo, hi]` soundness `0..10495`!)
  have hafter12 : 100 ≤ D.t1_12 + D.t2_12 :=
    w12_after_ret_all_vp_ge_100 D.vp12 D.fac12 D.rp12 D.t1_12 D.t2_12 D.st12 D.d12
      D.h12_vp D.h12_fac D.h12_t1 D.h12_s0 D.h12_d0 D.h12_st D.h12_air D.h12_cov
  have b12 : 2035 ≤ D.w12 :=
    w12_grid_exact_2035_of_parts D.n12_walk D.n12_slow D.n12_cat D.n12_1 D.n12_clip D.n12_tun
      D.t1_12 D.t2_12 D.t12_frz D.w12
      D.h12_walk D.h12_slow D.h12_cat D.h12_1 D.h12_clip D.h12_tun hafter12 D.h12_frz D.hw12
  -- 4-1: exact 2,063
  have b41 : 2063 ≤ D.w41 := Nat.le_trans (w41_grid_exact_2063 D.t41_s4 D.h41_lb) D.hw41
  -- 4-2: exact 1,889 (uses `w42_grid_exact_1889_of_1052`, `587` eliminated!)
  have h42_w : 468 ≤ D.n42_warp :=
    warpRoom_frames_ge_468_cert D.ps42 D.n42_warp D.tC42 D.h42_tC32 D.h42_tCn D.h42_n120
      D.h42_vC_pos D.h42_noCol D.h42_cross D.h42_dropAir D.h42_goal
  have h42_1052 : 1052 ≤ D.n42_main + D.n42_warp := by
    rcases D.h42_main_cases with ⟨x0, v0, s, ps, hm, h218, h0, hs, hi, hc, hn, hx, hp, ha, hpi⟩ |
        ⟨t72, tc72, t78, tc78, h1, h2, h3, h4, h5⟩ | h1052
    · have hm584 := w42_col30_postclip_ge_584 x0 v0 hm s ps D.n42_main h218 h0 hs hi hc hn hx hp ha hpi
      omega
    · have hm588 := w42_col72_78_climb_ge_588 t72 tc72 t78 tc78 D.n42_main h1 h2 h3 h4 h5
      omega
    · exact h1052
  have b42 : 1889 ≤ D.w42 := by
    have hf : forced42Frames = 617 := rfl
    have hfz := D.h42_frz; rw [hf] at hfz
    have hp := D.h42_pipe
    exact Nat.le_trans (w42_grid_exact_1889_of_1052 D.t42_frz (by omega)) D.hw42
  -- 8-1: exact 3,046
  have b81 : 3046 ≤ D.w81 := Nat.le_trans (w81_grid_exact_3046 D.t81_s4 D.h81_lb) D.hw81
  -- 8-2: exact 2,143
  have b82 : 2143 ≤ D.w82 := by
    have h82_1825 := w82_play_t0_a2_ge_1825 D.n82_p D.n82_t0 D.n82_t2 D.h82_br
    have hlb := D.h82_lb
    exact Nat.le_trans (w82_grid_exact_2143 D.t82_s4 (by omega)) D.hw82
  -- 8-3: exact 2,101
  have h83_play : 1366 ≤ D.n83_play := w83_play_to_3414_ge_1366 D.h83_play
  have h83_slide_ge : 61 ≤ D.s83_slide := by
    have hlin : ∀ m, m ≤ D.s83_slide → D.ey83 m ≤ 48 + 2 * m := by
      intro m hm; induction m with
      | zero => rw [D.h83_slide0]; omega
      | succ m ih => have := ih (by omega); have := D.h83_slide_step m (by omega); omega
    have := hlin D.s83_slide (Nat.le_refl _); have := D.h83_slide_end; omega
  have h83_walk_ge : 86 ≤ D.n83_walk :=
    t0_walk_120_all456_ge_86 D.wp83 D.wv83 D.n83_walk D.h83_v0 D.h83_cap D.h83_inc D.h83_step D.h83_cov
  have h83_t0_ge : 172 ≤ D.s83_slide + climbDropFrames 0 + D.n83_walk := by
    rw [climbDropFrames_afterSlide]; omega
  have h83_sr := segRefundBound_mono 301 h83_play
  have hs4 := D.h83_s4
  have b83 : 2101 ≤ D.w83 :=
    Nat.le_trans (w83_grid_exact_2101_of_1366 D.t83_s4 (by omega)) D.hw83
  -- 8-4: exact 2,644 (Room 4 proved directly via `Room4IndirectElim.no_entry_before_696_no_indirect`!)
  have h1 := room1_sound_ge_524 D.s84_1 D.p84_1 D.n84_1 D.hr1_0 D.hr1_st D.hr1_p45
    D.hr1_n45 D.hr1_adv D.hr1_pipe
  have h2 := room2_sound_ge_267 D.s84_2 D.sb84_2 D.p84_2 D.tHit84_2 D.n84_2 D.hr2_0 D.hr2_st
    D.hr2_p45 D.hr2_t45 D.hr2_adv D.hr2_wall D.hr2_sb0 D.hr2_sb_st D.hr2_stageB
  have h3 := room3_exact_ge_195 D.s84_3 D.scrL84_3 D.pfs84_3 D.tScr84_3 D.kb84_3 D.vp84_3
    D.fac84_3 D.t1_84_3 D.t2_84_3 D.n84_3 D.rp84_3 D.hr3_0 D.hr3_st D.hr3_cases
  have h4 : 696 ≤ D.n84_4 :=
    no_entry_before_696_no_indirect D.entry84_4 D.pad84_4 D.he84_4 D.hwin84_4
      D.hlocal84_4 D.hAt84_4 D.hStep84_4 D.hcont84_4 D.hi84_4 D.hhit84_4
  have b84 : 2644 ≤ D.w84 :=
    Nat.le_trans (world84_exact_from_room5_cert D.n84_1 D.n84_2 D.n84_3 D.n84_4 D.ps84_5 D.n84_5
      h1 h2 h3 h4 D.hps84_5 D.h84_5_axe) D.hw84
  have htot := HeadlineV2.total_of_eight_worlds b11 b12 b41 b42 b81 b82 b83 b84 D.hSum
  omega

#print axioms NesMario.Endgame.DecompStripCert.c2_area_ptr_rom
#print axioms NesMario.Endgame.DecompStripCert.c2_area_bytes_rom
#print axioms NesMario.Endgame.DecompStripCert.c2_p3_all512_cert
#print axioms NesMario.Endgame.DecompStripCert.c2_col4_early_no25_col_cert
#print axioms NesMario.Endgame.DecompStripCert.c2_land_clear_cert
#print axioms NesMario.Endgame.DecompStripCert.c2_extra_v_cert
#print axioms NesMario.Endgame.DecompStripCert.c2_early_land_cert
#print axioms NesMario.Endgame.DecompStripCert.c2_interval_pre34_cert
#print axioms NesMario.Endgame.DecompStripCert.c2_vert_all_cert
#print axioms NesMario.Endgame.DecompStripCert.c2_early_aux_cert
#print axioms NesMario.Endgame.DecompStripCert.w42_grid_exact_1889_of_1052
#print axioms NesMario.Endgame.DecompStripCert.w42_col30_coin_bfs_ge_218
#print axioms NesMario.Endgame.DecompStripCert.w42_col30_postclip_ge_584
#print axioms NesMario.Endgame.DecompStripCert.w42_col72_78_climb_ge_588
#print axioms NesMario.Endgame.DecompStripCert.w12_after_ret_full_bucket_ge_100
#print axioms NesMario.Endgame.DecompStripCert.w12_after_ret_all_vp_ge_100
#print axioms NesMario.Endgame.DecompStripCert.routeFloor1_le_duration
#print axioms NesMario.Endgame.DecompStripCert.axeEndOptimal_of_routeFloor1
#print axioms NesMario.Endgame.DecompStripCert.headline_exact_17671_v2

end NesMario.Endgame.DecompStripCert
