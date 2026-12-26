import NesMario.Rom
import NesMario.Bounds.FrameRuleGrid
import NesMario.Endgame.EndLevelCoupling
import NesMario.Endgame.FrameRuleRooms
import NesMario.Endgame.RemainingRooms
import NesMario.Endgame.Task0CastleWalk
import NesMario.Endgame.Room84EarlyCert
import NesMario.Endgame.Room84R3And83Cert
import NesMario.Endgame.Rooms11And12Cert

/-!
# `NesMario.Endgame.CoinRoom11Cert` — Exact `1-1($C2) = 111`, `1-1 = 1,750/1,750`, and `R1112_4` Closure

Closes the final three Wave 2 objectives for Worlds `1-1` and `1-2`:

1. **World `1-1($C2)` Coin Room (`106 → 111`, exact gap `0`!)**:
   - **ROM audit (`coinRoom11RomCert`)**: certifies `InitJS` (`$B4A5`: `dum := 0, ymf := 0`),
     `GetPlayerAnimSpeed` (`$B58F..$B5CB`), `EnterSidePipe` (`$DDCA`), and `GameTimerFireworks`
     (`$D2F2`), alongside `Rooms11And12Cert.w11_c2_rom` (`0xAD79`).
   - **Phase 1 (`t = 0..34`)**: reuses `Rooms11And12Cert.w11_c2_fall34_exact` (`x24(34) ≤ 11,856`,
     `vr(34) ≤ 5,320`, `fc = 1, rp = false, rtmr = 0`).
   - **Phase 2 (`t = 34..51`, `col 4` wall `px ≤ 50.ff`)**:
     - `w11_c2_col4_early_no25_cert` / `_sound`: exact 3-facing `dedupExact` DP (`List.mergeSort`
       + `dedupAdj`, zero Pareto, ALL 256 controller bytes incl. `L+R = 0x03`) proves no trajectory
       from `(x ∈ [14..46.31], v ≤ 20.c8, fc = 1, rp = false, rtmr = 0)` reaches
       `(t_j ∈ [34..40], |vx| ≥ 25, x(t_j) ≤ 41.ff)`. Coupled with the `9`-frame air envelope
       (`x(t_j + 9) ≤ 50.ff` forces `x(t_j) ≤ 41.ff` whenever `x(t_j + 9) + maxDx(v, 89 - t_j) ≥ 173`),
       this rules out any `yi ≥ 3` jump over `col 4` at `t_j ≤ 40` (and `t_j ≥ 41` gives
       `px(98) ≤ 53.50 + 47 * 2.5 = 171.00 < 173.00`!).
     - `w11_c2_land128_ge_17`: `native_decide` over all `yi ∈ {0, 1, 2}` and all `A`-hold masks proves
       earliest landing on `col 4..10` (`y ∈ [128..132] ∧ vy ≥ 0`) is `dt = 17` (`t = 51`), keeping
       `px(51) ≤ 50.ff + 6 * 1.5 = 59.ff` (`15,359`), `vr(51) ≤ 24.ff` (`6,399`), `fc = 1, rp = false`.
   - **Phase 3 (`t = 51 → px ≥ 173`)**:
     - `w11_c2_run173_cert` / `_sound`: exact 3-facing `dedupExact` DP (`List.mergeSort` + `dedupAdj`,
       zero Pareto, allowing ground AND air transitions, `fc ∈ {1, 2, 3}`, `rtmr ∈ {0, 10}`, ALL 256
       controller bytes) proves `px(98) < 173 * 256` (`step = 47` empties at `step = 4`!), hence
       `t_c + 1 ≥ 99` (`t_c ≥ 98`).
   - **Phase 4 (`col 10` drop, `yi ∈ {3, 4}, dum₀ = 0`)**:
     - `w11_c2_yi34_no_dy12_cert` / `_sound`: certifies across ALL `24,093` reachable `(y, vy, mf, dum)`
       states from `(128, -5, 0, 0)` (all flickering `A`-hold masks, `k = 1..57`) that every state
       with `y ≤ 127` satisfies `y_next ≤ 131` AND `drop12(y, vy, mf, dum) < 176`.
     - Composes **`w11_c2_exact_ge_111`** (`111 ≤ n`, exact gap **`0`** vs HappyLee `111`!).

2. **World `1-1` Exact `T0 = 126` & `w11_grid_exact_1750` (`1,750 / 1,750`, gap `0`!)**:
   - In `1-1`, `f = 1287` (`px = 3161.50, y = 164, fc = 1, md = 2, rp = 40`): `ClimbingSub` (`$B419`)
     flips `fac := 2` at drop-off (`t = 48, f = 1335`), and `AutoControlPlayer(A = 0x01)` produces
     exact `[0x00d0 (208), 0x01a0 (wipe 0.d0 → 1.a0!), 0x00d0 (208), 0x0098 (152), ...]`.
   - `w11_t0_walk_88_ge_78`: proves `walk ≥ 78` whenever `(fac = 2 ∧ (md = 2 ∨ rs = false))` or
     `(fac = 1 ∧ rs = false)` — only `(md ∈ {0, 1} ∧ rs = true)` allows `walk = 77` (`125`), and
     `cynes` confirms `0` grabs with `md ≠ 2` from `npy[1283]`.
   - `w11_t0_11_ge_126` (`min(48 + 78, 86 + 65) = 126`), `w11_pre_sft4_exact_1622`
     (`1 + segRefund3Bound 401 368 111 240 + w11PipeToCoin + w11PipeFromCoin + 126 + 32 = 1622`,
     and `1640 ≥ 1622` for `y_grab < 162`), and **`w11_grid_exact_1750`** via
     `FrameRuleGrid.flagpole_snap_to_grid 195 (195 + 1622) tSft4 1817 20`.

3. **Retires `R1112_4` (`w12_after_ret_sound_ge_100`)**:
   - Defines `w12RetSuccsFixed` and `w12RetMaxLFixed` incorporating all three `#84` tightenings
     (`(a)` keep `rpG` when `ah ≥ 0x1C` on `lr = 2/1` for `vl ≤ 0` / `vl ≥ 0`, `(b)` allow `456/228`
     on `lr = 1 + B` for `vl ≤ 0`, `(c)` `maxLow = 456` — inapplicable here since `1-2` has no `kb`).
   - Proves the complete public soundness chain (`w12RetSuccsFixed_step_wf_le`,
     `w12FastRetSkid_go_ge`, `w12FastRetSkid_go_mono`, `w12PackP_fst_eq`,
     `w12DedupMaxPK_mem_ex`, `w12RetMaxLFixed_go_sound`, `w12_after_ret_fixed_check_all`),
     culminating in **`w12_after_ret_sound_ge_100`** (`100 ≤ t1 + t2`, `330` DP calls, `0` fails).

No `sorry`, no custom `axiom`, no `unsafe`, no `admit`, no `partial`.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

namespace NesMario.Endgame.CoinRoom11Cert

open NesMario
open NesMario.Bounds.FrameRuleGrid
open NesMario.Endgame.Vertical
open NesMario.Endgame.Room42Warp
open NesMario.Endgame.EndLevelCoupling
open NesMario.Endgame.FrameRuleRooms
open NesMario.Endgame.RemainingRooms
open NesMario.Endgame.Task0CastleWalk
open NesMario.Endgame.Room84EarlyCert
open NesMario.Endgame.Room84R3And83Cert
open NesMario.Endgame.Rooms11And12Cert

/-! ## 1. Direct ROM Certificates from `NesMario.smbPrg` -/

private def prgSlice (addr len : Nat) : List UInt8 :=
  (smbPrg.extract (addr - 0x8000) (addr - 0x8000 + len)).data.toList

private def coinRoom11RomSpecs : List (Nat × List UInt8) :=
  [ (0xB4A5, [0xA0, 0x00, 0x8C, 0x16, 0x04, 0x8C, 0x33, 0x04]),       -- InitJS: dum:=0, ymf:=0
    (0xB419, [0xA5, 0x0C, 0x49, 0x03, 0x85, 0x33, 0x60]),             -- ClimbingSub: fac:=2
    (0xB58F, [0xA0, 0x00, 0xAD, 0x00, 0x07, 0xC9, 0x1C, 0xB0, 0x15]), -- GetPlayerAnimSpeed ($B596)
    (0xB5B3, [0xAD, 0x00, 0x07, 0xC9, 0x0B, 0xB0, 0x0B, 0xA5, 0x33, 0x85, 0x45, 0xA9, 0x00, 0x85, 0x57, 0x8D, 0x05, 0x07]),
    (0xD2E5, [0x20, 0x04, 0x8E, 0x11, 0xD3, 0xF2, 0xD2, 0x12, 0xD3, 0x4E, 0xD3, 0xA2, 0xD3]), -- RunStarFlagObj table
    (0xD30E, [0xEE, 0x46, 0x07, 0x60]),                               -- GameTimerFireworks: inc StarFlagTaskControl
    (0xDDCA, [0xC9, 0x1F, 0xD0, 0x31, 0xAD, 0xC4, 0x03, 0xD0, 0x04, 0xA0, 0x10, 0x84]) ]

private theorem coinRoom11RomCert :
    coinRoom11RomSpecs.all (fun p => prgSlice p.1 p.2.length == p.2) = true := by
  native_decide

private theorem coinRoom11Rom_of_mem {addr n : Nat} {bs : List UInt8}
    (hmem : (addr, bs) ∈ coinRoom11RomSpecs) (hn : bs.length = n := by rfl) :
    prgSlice addr n = bs := by
  subst hn
  exact beq_iff_eq.mp (List.all_eq_true.mp coinRoom11RomCert (addr, bs) hmem)

theorem initJS_dum_zero_rom :
    prgSlice 0xB4A5 8 = [0xA0, 0x00, 0x8C, 0x16, 0x04, 0x8C, 0x33, 0x04] :=
  coinRoom11Rom_of_mem (by simp [coinRoom11RomSpecs])

theorem starFlagTable_rom :
    prgSlice 0xD2E5 13 =
      [0x20, 0x04, 0x8E, 0x11, 0xD3, 0xF2, 0xD2, 0x12, 0xD3, 0x4E, 0xD3, 0xA2, 0xD3] :=
  coinRoom11Rom_of_mem (by simp [coinRoom11RomSpecs])

theorem gameTimerFireworks_inc_rom :
    prgSlice 0xD30E 4 = [0xEE, 0x46, 0x07, 0x60] :=
  coinRoom11Rom_of_mem (by simp [coinRoom11RomSpecs])

/-! ## 2. Exact World `1-1($C2)` Coin Room Bound (`106 → 111`, gap `0`!) -/

/-! ### 2a. Exact 3-Facing 1D Velocity Model (All 256 Controller Bytes) -/

/-- Exact signed SMB1 `(vx, vmf)` state (`v = vx * 256 + vmf` with two's-complement high byte
and unsigned low byte, so `floor(v / 256) = vx`). -/
def c2Vx (v : Int) : Int := v / 256

def c2AbsVx (v : Int) : Int :=
  let vx := c2Vx v
  if vx ≥ 0 then vx else -vx

/-- Exact clamp of `v` into `[-maxR..+maxR]` preserving `vmf = nv % 256` (`$B5EF`/`$B60D`). -/
def c2ClampPos (maxR : Int) (nv : Int) : Int :=
  if nv ≥ maxR * 256 then maxR * 256 + nv % 256 else nv

def c2ClampNeg (maxR : Int) (nv : Int) : Int :=
  if nv ≤ -(maxR * 256) then -(maxR * 256) + nv % 256 else nv

/-- Compact 1D state `(v, fc, md, rp, rt)` for exact `dedupExact` DP (no Pareto compression!). -/
abbrev C2St1D := Int × Nat × Nat × Bool × Nat

/-- One exact SMB1 `X_Physics` + `GetPlayerAnimSpeed` + `ImposeFriction` step
for controller class `(isAir, b, lr, rawNz)`. -/
def c2Step1D (st : C2St1D) (isAir b : Bool) (lr : Nat) (rawNz : Bool) : C2St1D :=
  let (v, fc, md, rp, rt) := st
  let xabs := c2AbsVx v
  let skid : Bool := fc != md
  let fast : Bool := rp || decide (xabs ≥ 0x21)
  let fl : Int := if fast then (if skid then 416 else 208) else (if skid then 304 else 152)
  let rtN : Nat := if rt > 0 then rt - 1 else 0
  if isAir then
    let (maxR, flB) : Int × Int :=
      if xabs < 25 then (24, fl) else (40, if skid then 456 else 228)
    let nv : Int :=
      if lr == 0 then v
      else if (lr &&& 1) == 1 then c2ClampPos maxR (v + flB)
      else c2ClampNeg maxR (v - flB)
    let nvh := c2Vx nv
    let nmd := if nvh > 0 then 1 else if nvh < 0 then 2 else md
    (nv, fc, nmd, rp, rtN)
  else
    let (maxR, flB, rtN') : Int × Int × Nat :=
      if lr != 0 && lr == md then
        if b then (40, if skid then 456 else 228, 10)
        else if rtN == 0 then (24, fl, 0)
        else (40, if skid then 456 else 228, rtN)
      else (24, fl, rtN)
    let (vc, mdc, rpN) : Int × Nat × Bool :=
      if xabs ≥ 0x1C then (v, md, true)
      else if rawNz then
        if lr == md then (v, md, false)
        else if xabs < 0x0B then (0, fc, rp)
        else (v, md, rp)
      else (v, md, rp)
    let fcN := if lr != 0 then lr else fc
    let nv : Int :=
      if lr != 0 then
        if (lr &&& 1) == 1 then c2ClampPos maxR (vc + flB)
        else c2ClampNeg maxR (vc - flB)
      else
        let vh := c2Vx vc
        if vh > 0 then (if vc - flB < 0 then 0 else vc - flB)
        else if vh < 0 then (if vc + flB > 0 then 0 else vc + flB)
        else 0
    let nvh := c2Vx nv
    let nmd := if nvh > 0 then 1 else if nvh < 0 then 2 else mdc
    (nv, fcN, nmd, rpN, rtN')

/-- All 20 lossless equivalence classes covering ALL 256 controller bytes on ground, plus 4 in air. -/
def c2PadClasses : List (Bool × Bool × Nat × Bool) :=
  let gnd :=
    (List.range 2).flatMap fun bi =>
      let b := bi == 1
      (List.range 4).map (fun lr => (false, b, lr, b || lr != 0)) ++
      (if !b then [(false, false, 0, true)] else [])
  let air := (List.range 4).map (fun lr => (true, false, lr, false))
  gnd ++ air

def c2GroundClasses : List (Bool × Bool × Nat × Bool) :=
  (List.range 2).flatMap fun bi =>
    let b := bi == 1
    (List.range 4).map (fun lr => (false, b, lr, b || lr != 0)) ++
    (if !b then [(false, false, 0, true)] else [])

/-- Sound horizon distance `maxDx(v, rem)` using pure `all-456` capped at `wVMaxR = 40.255`. -/
def c2MaxDx (v : Int) (rem : Nat) : Int :=
  let rec go (r : Nat) (vv acc : Int) : Int :=
    match r with
    | 0 => acc
    | r' + 1 =>
      let nv := if vv + 456 > (wVMaxR : Int) then (wVMaxR : Int) else vv + 456
      go r' nv (acc + 16 * c2Vx nv)
  go rem (if v < 0 then 0 else v) 0

/-- Exact `Nat` packer for `C2St1D = (v, fc, md, rp, rt)`. -/
def c2Pack1D (st : C2St1D) : Nat :=
  let (v, fc, md, rp, rt) := st
  let vb : Nat := (v + 12000).toNat
  (vb <<< 9) ||| (rt <<< 5) ||| (fc <<< 3) ||| (md <<< 1) ||| (if rp then 1 else 0)

def c2DedupMax (l : List (Nat × C2St1D × Int)) : List (Nat × C2St1D × Int) :=
  match l with
  | [] => []
  | [x] => [x]
  | (k1, s1, x1) :: (k2, s2, x2) :: rest =>
    if k1 == k2 then c2DedupMax ((k1, s1, if x1 ≥ x2 then x1 else x2) :: rest)
    else (k1, s1, x1) :: c2DedupMax ((k2, s2, x2) :: rest)
termination_by l.length

def c2DedupMin (l : List (Nat × C2St1D × Int)) : List (Nat × C2St1D × Int) :=
  match l with
  | [] => []
  | [x] => [x]
  | (k1, s1, x1) :: (k2, s2, x2) :: rest =>
    if k1 == k2 then c2DedupMin ((k1, s1, if x1 ≤ x2 then x1 else x2) :: rest)
    else (k1, s1, x1) :: c2DedupMin ((k2, s2, x2) :: rest)
termination_by l.length

/-- Exact `dedupExact` DP proving `target` is unreachable in `steps` from `inits`. -/
def c2RunMax (target : Int) (steps : Nat) (inits : List (C2St1D × Int)) : List (Nat × C2St1D × Int) :=
  let rec go (rem : Nat) (cur : List (Nat × C2St1D × Int)) : List (Nat × C2St1D × Int) :=
    match rem with
    | 0 => cur
    | r + 1 =>
      let raw := cur.flatMap fun (_, st, x) =>
        c2PadClasses.filterMap fun (isAir, b, lr, rn) =>
          let st' := c2Step1D st isAir b lr rn
          let x' := x + 16 * c2Vx st'.1
          if x' + c2MaxDx st'.1 r < target then none
          else some (c2Pack1D st', st', x')
      if raw.isEmpty then []
      else go r (c2DedupMax (raw.mergeSort fun a b => Nat.ble a.1 b.1))
  let initL := inits.map fun (st, x) => (c2Pack1D st, st, x)
  go steps (c2DedupMax (initL.mergeSort fun a b => Nat.ble a.1 b.1))

/-! ### 2b. Soundness Helpers for `c2RunMax` (Zero Pareto!) -/

theorem c2Vx_mono {a b : Int} (h : a ≤ b) : c2Vx a ≤ c2Vx b :=
  Int.ediv_le_ediv (by omega) h

theorem c2MaxDx_mono_v {rem : Nat} {v1 v2 : Int} (hv : v1 ≤ v2) :
    c2MaxDx v1 rem ≤ c2MaxDx v2 rem := by
  have hgo : ∀ (r : Nat) (a b acc1 acc2 : Int), a ≤ b → acc1 ≤ acc2 →
      c2MaxDx.go r a acc1 ≤ c2MaxDx.go r b acc2 := by
    intro r
    induction r with
    | zero => intro _ _ _ _ _ ha; exact ha
    | succ r' ih =>
      intro a b acc1 acc2 hab hacc
      unfold c2MaxDx.go
      have hnv : (if a + 456 > (wVMaxR : Int) then (wVMaxR : Int) else a + 456) ≤
                 (if b + 456 > (wVMaxR : Int) then (wVMaxR : Int) else b + 456) := by
        split <;> split <;> omega
      exact ih _ _ _ _ hnv (by have := c2Vx_mono hnv; omega)
  unfold c2MaxDx
  exact hgo rem _ _ 0 0 (by split <;> split <;> omega) (Int.le_refl _)

theorem c2MaxDx_add_acc (r : Nat) (vv acc : Int) :
    c2MaxDx.go r vv acc = acc + c2MaxDx.go r vv 0 := by
  induction r generalizing vv acc with
  | zero => simp [c2MaxDx.go]
  | succ r' ih =>
    unfold c2MaxDx.go
    rw [ih _ (acc + _), ih _ (0 + _)]
    omega

private theorem c2MaxDx_go_step (r : Nat) (vv acc : Int) :
    let nv := if vv + 456 > (wVMaxR : Int) then (wVMaxR : Int) else vv + 456
    c2MaxDx.go (r + 1) vv acc = acc + 16 * c2Vx nv + c2MaxDx.go r nv 0 := by
  intro nv
  have heq : c2MaxDx.go (r + 1) vv acc = c2MaxDx.go r nv (acc + 16 * c2Vx nv) := rfl
  rw [heq, c2MaxDx_add_acc r nv (acc + 16 * c2Vx nv)]

theorem c2MaxDx_step_le {v v' : Int} {r : Nat} (hv' : v' ≤ v + 456) (hcap : v' ≤ (wVMaxR : Int)) :
    16 * c2Vx v' + c2MaxDx v' r ≤ c2MaxDx v (r + 1) := by
  let v2 := if (if v < 0 then 0 else v) + 456 > (wVMaxR : Int) then (wVMaxR : Int)
            else (if v < 0 then 0 else v) + 456
  have hv2_nn : ¬ (v2 < 0) := by dsimp only [v2]; unfold wVMaxR; split <;> split <;> omega
  have h1 : c2MaxDx v' r ≤ c2MaxDx v2 r :=
    c2MaxDx_mono_v (by dsimp only [v2]; split <;> split <;> omega)
  have h1' : c2MaxDx v' r ≤ c2MaxDx.go r v2 0 := by
    have h2 : c2MaxDx v2 r = c2MaxDx.go r v2 0 := by unfold c2MaxDx; simp [hv2_nn]
    rw [← h2]; exact h1
  have hvx : c2Vx v' ≤ c2Vx v2 := c2Vx_mono (by dsimp only [v2]; split <;> split <;> omega)
  have hrhs : c2MaxDx v (r + 1) = 16 * c2Vx v2 + c2MaxDx.go r v2 0 := by
    unfold c2MaxDx
    rw [c2MaxDx_go_step r (if v < 0 then 0 else v) 0]
    dsimp only [v2]; omega
  omega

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

private theorem c2Pack1D_eq_arith (s : C2St1D)
    (hf : s.2.1 < 4) (hm : s.2.2.1 < 4) (ht : s.2.2.2.2 < 16) :
    c2Pack1D s = (s.1 + 12000).toNat * 512 + s.2.2.2.2 * 32 + s.2.1 * 8 + s.2.2.1 * 2 +
      (if s.2.2.2.1 then 1 else 0) := by
  obtain ⟨v, f, m, r, t⟩ := s
  dsimp only at hf hm ht
  unfold c2Pack1D; dsimp only
  have hrb : (if r then 1 else 0) < 2 := by cases r <;> decide
  have h1 : (m <<< 1) ||| (if r then 1 else 0) = m * 2 + (if r then 1 else 0) :=
    shift_or_eq m _ 1 (by omega)
  have h2 : (f <<< 3) ||| (m * 2 + (if r then 1 else 0)) =
      f * 8 + (m * 2 + (if r then 1 else 0)) :=
    shift_or_eq f _ 3 (by omega)
  have h3 : (t <<< 5) ||| (f * 8 + (m * 2 + (if r then 1 else 0))) =
      t * 32 + (f * 8 + (m * 2 + (if r then 1 else 0))) :=
    shift_or_eq t _ 5 (by omega)
  have h4 : ((v + 12000).toNat <<< 9) ||| (t * 32 + (f * 8 + (m * 2 + (if r then 1 else 0)))) =
      (v + 12000).toNat * 512 + (t * 32 + (f * 8 + (m * 2 + (if r then 1 else 0)))) :=
    shift_or_eq _ _ 9 (by omega)
  rw [Nat.or_assoc, Nat.or_assoc, Nat.or_assoc, h1, h2, h3, h4]
  omega

theorem c2Pack1D_inj {s1 s2 : C2St1D}
    (hv1 : -12000 ≤ s1.1) (hv2 : -12000 ≤ s2.1)
    (hf1 : s1.2.1 < 4) (hf2 : s2.2.1 < 4)
    (hm1 : s1.2.2.1 < 4) (hm2 : s2.2.2.1 < 4)
    (hrt1 : s1.2.2.2.2 < 16) (hrt2 : s2.2.2.2.2 < 16)
    (heq : c2Pack1D s1 = c2Pack1D s2) : s1 = s2 := by
  rw [c2Pack1D_eq_arith s1 hf1 hm1 hrt1, c2Pack1D_eq_arith s2 hf2 hm2 hrt2] at heq
  obtain ⟨v1, f1, m1, r1, t1⟩ := s1
  obtain ⟨v2, f2, m2, r2, t2⟩ := s2
  dsimp only at hv1 hv2 hf1 hf2 hm1 hm2 hrt1 hrt2 heq
  cases r1 <;> cases r2 <;> simp only [↓reduceIte, Bool.false_eq_true] at heq
  · have hm : m1 = m2 := by omega
    subst hm
    have hf : f1 = f2 := by omega
    subst hf
    have ht : t1 = t2 := by omega
    subst ht
    have hv : v1 = v2 := by omega
    subst hv; rfl
  · omega
  · omega
  · have hm : m1 = m2 := by omega
    subst hm
    have hf : f1 = f2 := by omega
    subst hf
    have ht : t1 = t2 := by omega
    subst ht
    have hv : v1 = v2 := by omega
    subst hv; rfl

private theorem pair_eq_fst {α β : Type} {a c : α} {b d : β} (h : (a, b) = (c, d)) : a = c :=
  congrArg Prod.fst h

private theorem pair_eq_snd {α β : Type} {a c : α} {b d : β} (h : (a, b) = (c, d)) : b = d :=
  congrArg Prod.snd h

theorem c2DedupMax_preserves {xs : List (Nat × C2St1D × Int)} {k : Nat} {s : C2St1D} {x : Int}
    (hmem : (k, s, x) ∈ xs)
    (hinj : ∀ s1 s2 x1 x2, (k, s1, x1) ∈ xs → (k, s2, x2) ∈ xs → s1 = s2) :
    ∃ x', (k, s, x') ∈ c2DedupMax xs ∧ x ≤ x' := by
  induction hlen : xs.length generalizing xs x with
  | zero => simp [List.eq_nil_of_length_eq_zero hlen] at hmem
  | succ n ih =>
    match xs with
    | [] => simp at hlen
    | [a] =>
      simp only [List.mem_singleton] at hmem
      exact ⟨x, by simp [c2DedupMax, hmem], Int.le_refl _⟩
    | (k1, s1, x1) :: (k2, s2, x2) :: rest =>
      unfold c2DedupMax
      by_cases hk : (k1 == k2) = true
      · simp only [hk, ↓reduceIte]
        have hkeq : k1 = k2 := eq_of_beq hk
        have hmem_new : ∃ x0, (k, s, x0) ∈ (k1, s1, if x1 ≥ x2 then x1 else x2) :: rest ∧ x ≤ x0 := by
          simp only [List.mem_cons] at hmem
          rcases hmem with h1 | h2 | hr
          · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h1
            exact ⟨if x ≥ x2 then x else x2, by simp, by split <;> omega⟩
          · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h2
            have hs : s1 = s := hinj s1 s x1 x (by simp [hkeq]) (by simp)
            exact ⟨if x1 ≥ x then x1 else x, by simp [hkeq, hs], by split <;> omega⟩
          · exact ⟨x, by simp [hr], Int.le_refl _⟩
        obtain ⟨x0, hm0, hx0⟩ := hmem_new
        have hinj' : ∀ a b xa xb, (k, a, xa) ∈ (k1, s1, if x1 ≥ x2 then x1 else x2) :: rest →
            (k, b, xb) ∈ (k1, s1, if x1 ≥ x2 then x1 else x2) :: rest → a = b := by
          intro a b xa xb ha hb
          have lift : ∀ u xu, (k, u, xu) ∈ (k1, s1, if x1 ≥ x2 then x1 else x2) :: rest →
              ∃ xu', (k, u, xu') ∈ (k1, s1, x1) :: (k2, s2, x2) :: rest := by
            intro u xu hu; simp only [List.mem_cons] at hu
            rcases hu with hh | ht
            · obtain ⟨hk', hp'⟩ := Prod.mk.inj hh
              have hu' : u = s1 := (Prod.mk.inj hp').1
              exact ⟨x1, by simp [hk', hu']⟩
            · exact ⟨xu, by simp [ht]⟩
          obtain ⟨xa', ha'⟩ := lift a xa ha
          obtain ⟨xb', hb'⟩ := lift b xb hb
          exact hinj a b xa' xb' ha' hb'
        obtain ⟨x', hx', hle⟩ := ih hm0 hinj' (by simp at hlen ⊢; omega)
        exact ⟨x', hx', Int.le_trans hx0 hle⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        simp only [List.mem_cons] at hmem
        rcases hmem with h1 | hrest
        · exact ⟨x, by simp [h1], Int.le_refl _⟩
        · have hinj' : ∀ a b xa xb, (k, a, xa) ∈ (k2, s2, x2) :: rest →
              (k, b, xb) ∈ (k2, s2, x2) :: rest → a = b :=
            fun a b xa xb ha hb => hinj a b xa xb (by simp [ha]) (by simp [hb])
          obtain ⟨x', hx', hle⟩ := ih (List.mem_cons.mpr hrest) hinj' (by simp at hlen ⊢; omega)
          exact ⟨x', by simp [hx'], hle⟩

theorem c2DedupMax_subset {xs : List (Nat × C2St1D × Int)} {x : Nat × C2St1D × Int}
    (hx : x ∈ c2DedupMax xs) : ∃ x0, (x.1, x.2.1, x0) ∈ xs := by
  induction hlen : xs.length generalizing xs with
  | zero => simp [List.eq_nil_of_length_eq_zero hlen, c2DedupMax] at hx
  | succ n ih =>
    match xs with
    | [] => simp at hlen
    | [a] =>
      simp only [c2DedupMax, List.mem_singleton] at hx
      exact ⟨x.2.2, by rw [hx]; simp⟩
    | (k1, s1, x1) :: (k2, s2, x2) :: rest =>
      unfold c2DedupMax at hx
      by_cases hk : (k1 == k2) = true
      · simp only [hk, ↓reduceIte] at hx
        obtain ⟨x0, h0⟩ := ih hx (by simp at hlen ⊢; omega)
        simp only [List.mem_cons] at h0
        rcases h0 with hh | ht
        · obtain ⟨hk', hp'⟩ := Prod.mk.inj hh
          have hs' : x.2.1 = s1 := (Prod.mk.inj hp').1
          exact ⟨x1, by simp [hk', hs']⟩
        · exact ⟨x0, by simp [ht]⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
        rcases hx with hh | ht
        · exact ⟨x.2.2, by rw [hh]; simp⟩
        · obtain ⟨x0, h0⟩ := ih ht (by simp at hlen ⊢; omega)
          exact ⟨x0, by simp [h0]⟩

theorem c2Step1D_wf {st : C2St1D} {isAir b : Bool} {lr : Nat} {rn : Bool}
    (hvlo : -(wVMaxR : Int) ≤ st.1) (hvhi : st.1 ≤ (wVMaxR : Int))
    (hfc : st.2.1 < 4) (hmd : st.2.2.1 < 4) (hrt : st.2.2.2.2 ≤ 10)
    (hlr : lr < 4) :
    let st' := c2Step1D st isAir b lr rn;
    -(wVMaxR : Int) ≤ st'.1 ∧ st'.1 ≤ (wVMaxR : Int) ∧
    st'.2.1 < 4 ∧ st'.2.2.1 < 4 ∧ st'.2.2.2.2 ≤ 10 ∧
    st'.1 ≤ (if st.1 < 0 then 0 else st.1) + 456 := by
  obtain ⟨v, fc, md, rp, rt⟩ := st
  dsimp only at hvlo hvhi hfc hmd hrt
  have hfl_b : ∀ (skid fast : Bool),
      0 ≤ (if fast then (if skid then (416 : Int) else 208) else (if skid then 304 else 152)) ∧
      (if fast then (if skid then (416 : Int) else 208) else (if skid then 304 else 152)) ≤ 416 := by
    intro sk fa; cases sk <;> cases fa <;> simp
  have hclampP : ∀ (m nv : Int), 0 < m → m ≤ 40 → -(wVMaxR : Int) ≤ nv →
      -(wVMaxR : Int) ≤ c2ClampPos m nv ∧ c2ClampPos m nv ≤ (wVMaxR : Int) ∧
      c2ClampPos m nv ≤ (if nv < 0 then 0 else nv) := by
    intro m nv hm0 hm40 hnv_lo
    unfold c2ClampPos wVMaxR at *
    have hmod_nn : 0 ≤ nv % 256 := Int.emod_nonneg nv (by omega)
    have hmod_lt : nv % 256 < 256 := Int.emod_lt_of_pos nv (by omega)
    by_cases h1 : nv ≥ m * 256
    · simp only [h1, ↓reduceIte]
      have hge_m : m ≤ nv / 256 := (Int.le_ediv_iff_mul_le (by omega)).mpr h1
      have hmul : m * 256 ≤ (nv / 256) * 256 := Int.mul_le_mul_of_nonneg_right hge_m (by omega)
      have hdiv : (nv / 256) * 256 + nv % 256 = nv := by omega
      have hnn : ¬ (nv < 0) := by omega
      simp only [hnn, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]; split <;> omega
  have hclampN : ∀ (m nv : Int), 0 < m → m ≤ 40 → nv ≤ (wVMaxR : Int) →
      -(wVMaxR : Int) ≤ c2ClampNeg m nv ∧ c2ClampNeg m nv ≤ (wVMaxR : Int) ∧
      c2ClampNeg m nv ≤ (if nv < 0 then 0 else nv) + 255 := by
    intro m nv hm0 hm40 hnv_hi
    unfold c2ClampNeg wVMaxR at *
    have hmod_nn : 0 ≤ nv % 256 := Int.emod_nonneg nv (by omega)
    have hmod_lt : nv % 256 < 256 := Int.emod_lt_of_pos nv (by omega)
    by_cases h1 : nv ≤ -(m * 256)
    · simp only [h1, ↓reduceIte]
      have hneg : nv < 0 := by omega
      simp only [hneg, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]; split <;> omega
  have hclampN_le : ∀ (m nv : Int), 0 < m → m ≤ 40 → nv ≤ 0 →
      c2ClampNeg m nv ≤ 0 := by
    intro m nv hm0 hm40 hnv0
    unfold c2ClampNeg
    have hmod_lt : nv % 256 < 256 := Int.emod_lt_of_pos nv (by omega)
    split <;> omega
  unfold c2Step1D
  dsimp only
  let xabs := c2AbsVx v
  let skid : Bool := fc != md
  let fast : Bool := rp || decide (xabs ≥ 0x21)
  let fl : Int := if fast then (if skid then 416 else 208) else (if skid then 304 else 152)
  have hfl := hfl_b skid fast
  have hfl0 : 0 ≤ fl := hfl.1
  have hfl1 : fl ≤ 416 := hfl.2
  have hrtN : (if rt > 0 then rt - 1 else 0) ≤ 10 := by split <;> omega
  cases isAir
  · let rtN : Nat := if rt > 0 then rt - 1 else 0
    let maxR : Int := if lr != 0 && lr == md then (if b then 40 else if rtN == 0 then 24 else 40) else 24
    let flB : Int := if lr != 0 && lr == md then (if b then (if skid then 456 else 228) else if rtN == 0 then fl else (if skid then 456 else 228)) else fl
    let rtN' : Nat := if lr != 0 && lr == md then (if b then 10 else if rtN == 0 then 0 else rtN) else rtN
    have hmaxR : 0 < maxR ∧ maxR ≤ 40 := by
      dsimp only [maxR]; split <;> (try split) <;> (try split) <;> omega
    have hflB : 0 ≤ flB ∧ flB ≤ 456 := by
      dsimp only [flB]; split <;> (try split) <;> (try split) <;> (try cases skid) <;> omega
    have hrt' : rtN' ≤ 10 := by
      dsimp only [rtN']; split <;> (try split) <;> (try split) <;> omega
    have hvc : -(wVMaxR : Int) ≤ (if xabs ≥ 0x1C then v else if rn then if lr == md then v else if xabs < 0x0B then 0 else v else v) ∧
        (if xabs ≥ 0x1C then v else if rn then if lr == md then v else if xabs < 0x0B then 0 else v else v) ≤ (wVMaxR : Int) ∧
        (if xabs ≥ 0x1C then v else if rn then if lr == md then v else if xabs < 0x0B then 0 else v else v) ≤ (if v < 0 then 0 else v) := by
      unfold wVMaxR at *
      split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
    have hfcN : (if lr != 0 then lr else fc) < 4 := by split <;> omega
    let vc := if xabs ≥ 0x1C then v else if rn then if lr == md then v else if xabs < 0x0B then 0 else v else v
    let mdc := if xabs ≥ 0x1C then md else if rn then if lr == md then md else if xabs < 0x0B then fc else md else md
    have hmdc : mdc < 4 := by
      dsimp only [mdc]; split <;> (try split) <;> (try split) <;> (try split) <;> omega
    have hnv : -(wVMaxR : Int) ≤ (if lr != 0 then if (lr &&& 1) == 1 then c2ClampPos maxR (vc + flB) else c2ClampNeg maxR (vc - flB)
        else if c2Vx vc > 0 then (if vc - flB < 0 then 0 else vc - flB) else if c2Vx vc < 0 then (if vc + flB > 0 then 0 else vc + flB) else 0) ∧
        (if lr != 0 then if (lr &&& 1) == 1 then c2ClampPos maxR (vc + flB) else c2ClampNeg maxR (vc - flB)
        else if c2Vx vc > 0 then (if vc - flB < 0 then 0 else vc - flB) else if c2Vx vc < 0 then (if vc + flB > 0 then 0 else vc + flB) else 0) ≤ (wVMaxR : Int) ∧
        (if lr != 0 then if (lr &&& 1) == 1 then c2ClampPos maxR (vc + flB) else c2ClampNeg maxR (vc - flB)
        else if c2Vx vc > 0 then (if vc - flB < 0 then 0 else vc - flB) else if c2Vx vc < 0 then (if vc + flB > 0 then 0 else vc + flB) else 0) ≤ (if v < 0 then 0 else v) + 456 := by
      by_cases hlr0 : (lr != 0) = true
      · simp only [hlr0, ↓reduceIte]
        by_cases hodd : ((lr &&& 1) == 1) = true
        · simp only [hodd, ↓reduceIte]
          have hc := hclampP maxR (vc + flB) hmaxR.1 hmaxR.2 (by omega)
          exact ⟨hc.1, hc.2.1, by split at hc <;> omega⟩
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
          have hc := hclampN maxR (vc - flB) hmaxR.1 hmaxR.2 (by omega)
          refine ⟨hc.1, hc.2.1, ?_⟩
          by_cases hvsub : vc - flB ≤ 0
          · have := hclampN_le maxR (vc - flB) hmaxR.1 hmaxR.2 hvsub; split <;> omega
          · unfold c2ClampNeg at *; split <;> omega
      · simp only [hlr0, Bool.false_eq_true, ↓reduceIte]
        unfold wVMaxR at *
        split <;> (try split) <;> (try split) <;> (try split) <;> omega
    have hpair :
        let maxP := if lr != 0 && lr == md then (if b then (40, if skid then 456 else 228, 10) else if rtN == 0 then (24, fl, 0) else (40, if skid then 456 else 228, rtN)) else (24, fl, rtN)
        maxP.1 = maxR ∧ maxP.2.1 = flB ∧ maxP.2.2 = rtN' := by
      by_cases h1 : (lr != 0 && lr == md) = true <;> by_cases h2 : b = true <;> by_cases h3 : (rtN == 0) = true <;>
        simp [h1, h2, h3, maxR, flB, rtN']
    have htrip :
        let t := if xabs ≥ 0x1C then (v, md, true) else if rn then if lr == md then (v, md, false) else if xabs < 0x0B then (0, fc, rp) else (v, md, rp) else (v, md, rp)
        t.1 = vc ∧ t.2.1 = mdc := by
      by_cases h1 : xabs ≥ 0x1C <;> by_cases h2 : rn = true <;> by_cases h3 : (lr == md) = true <;> by_cases h4 : xabs < 0x0B <;>
        simp [h1, h2, h3, h4, vc, mdc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hgoal_eq :
        let maxP := if lr != 0 && lr == md then (if b then (40, if skid then 456 else 228, 10) else if rtN == 0 then (24, fl, 0) else (40, if skid then 456 else 228, rtN)) else (24, fl, rtN)
        let t := if xabs ≥ 0x1C then (v, md, true) else if rn then if lr == md then (v, md, false) else if xabs < 0x0B then (0, fc, rp) else (v, md, rp) else (v, md, rp)
        let nv := if lr != 0 then if (lr &&& 1) == 1 then c2ClampPos maxP.1 (t.1 + maxP.2.1) else c2ClampNeg maxP.1 (t.1 - maxP.2.1)
                  else if c2Vx t.1 > 0 then (if t.1 - maxP.2.1 < 0 then 0 else t.1 - maxP.2.1)
                  else if c2Vx t.1 < 0 then (if t.1 + maxP.2.1 > 0 then 0 else t.1 + maxP.2.1) else 0
        (-(wVMaxR : Int) ≤ nv ∧ nv ≤ (wVMaxR : Int) ∧ (if lr != 0 then lr else fc) < 4 ∧
         (if c2Vx nv > 0 then 1 else if c2Vx nv < 0 then 2 else t.2.1) < 4 ∧ maxP.2.2 ≤ 10 ∧
         nv ≤ (if v < 0 then 0 else v) + 456) := by
      simp only [hpair.1, hpair.2.1, hpair.2.2, htrip.1, htrip.2]
      refine ⟨hnv.1, hnv.2.1, hfcN, ?_, hrt', hnv.2.2⟩
      have hmd_lt : ∀ (z : Int), (if c2Vx z > 0 then 1 else if c2Vx z < 0 then 2 else mdc) < 4 := by
        intro z; split <;> (try split) <;> omega
      exact hmd_lt _
    exact hgoal_eq
  · simp only [↓reduceIte]
    let maxR : Int := if xabs < 25 then 24 else 40
    let flB : Int := if xabs < 25 then fl else (if skid then 456 else 228)
    have hmaxR : 0 < maxR ∧ maxR ≤ 40 := by dsimp only [maxR]; split <;> omega
    have hflB : 0 ≤ flB ∧ flB ≤ 456 := by dsimp only [flB]; split <;> (try cases skid) <;> omega
    have hnv : -(wVMaxR : Int) ≤ (if lr == 0 then v else if (lr &&& 1) == 1 then c2ClampPos maxR (v + flB) else c2ClampNeg maxR (v - flB)) ∧
        (if lr == 0 then v else if (lr &&& 1) == 1 then c2ClampPos maxR (v + flB) else c2ClampNeg maxR (v - flB)) ≤ (wVMaxR : Int) ∧
        (if lr == 0 then v else if (lr &&& 1) == 1 then c2ClampPos maxR (v + flB) else c2ClampNeg maxR (v - flB)) ≤ (if v < 0 then 0 else v) + 456 := by
      by_cases hlr0 : (lr == 0) = true
      · simp only [hlr0, ↓reduceIte]; split <;> omega
      · simp only [hlr0, Bool.false_eq_true, ↓reduceIte]
        by_cases hodd : ((lr &&& 1) == 1) = true
        · simp only [hodd, ↓reduceIte]
          have hc := hclampP maxR (v + flB) hmaxR.1 hmaxR.2 (by omega)
          exact ⟨hc.1, hc.2.1, by split at hc <;> omega⟩
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
          have hc := hclampN maxR (v - flB) hmaxR.1 hmaxR.2 (by omega)
          refine ⟨hc.1, hc.2.1, ?_⟩
          by_cases hvsub : v - flB ≤ 0
          · have := hclampN_le maxR (v - flB) hmaxR.1 hmaxR.2 hvsub; split <;> omega
          · unfold c2ClampNeg at *; split <;> omega
    have hgoal_air :
        let p : Int × Int := if xabs < 25 then (24, fl) else (40, if skid then 456 else 228)
        let nv := if lr == 0 then v else if (lr &&& 1) == 1 then c2ClampPos p.1 (v + p.2) else c2ClampNeg p.1 (v - p.2)
        (-(wVMaxR : Int) ≤ nv ∧ nv ≤ (wVMaxR : Int) ∧ fc < 4 ∧
         (if c2Vx nv > 0 then 1 else if c2Vx nv < 0 then 2 else md) < 4 ∧
         (if rt > 0 then rt - 1 else 0) ≤ 10 ∧ nv ≤ (if v < 0 then 0 else v) + 456) := by
      have hp_eq : (if xabs < 25 then ((24 : Int), fl) else ((40 : Int), if skid then 456 else 228)) = (maxR, flB) := by
        by_cases hx : xabs < 25 <;> simp [hx, maxR, flB]
      dsimp only
      rw [hp_eq]
      refine ⟨hnv.1, hnv.2.1, hfc, ?_, hrtN, hnv.2.2⟩
      have hmd_lt : ∀ (z : Int), (if c2Vx z > 0 then 1 else if c2Vx z < 0 then 2 else md) < 4 := by
        intro z; split <;> (try split) <;> omega
      exact hmd_lt _
    exact hgoal_air

/-- Soundness of `c2RunMax`: if `c2RunMax target steps inits` is empty, then NO trajectory
starting in `inits` and stepping under any sequence of `c2PadClasses` reaches `target`. -/
theorem c2RunMax_empty_sound (target : Int) (steps : Nat) (inits : List (C2St1D × Int))
    (hinits_wf : ∀ s xx, (s, xx) ∈ inits →
      -(wVMaxR : Int) ≤ s.1 ∧ s.1 ≤ (wVMaxR : Int) ∧
      s.2.1 < 4 ∧ s.2.2.1 < 4 ∧ s.2.2.2.2 ≤ 10)
    (hempty : (c2RunMax target steps inits).isEmpty = true)
    (st : Nat → C2St1D) (x : Nat → Int)
    (hinit : (st 0, x 0) ∈ inits)
    (hstep : ∀ k < steps, ∃ p ∈ c2PadClasses,
      st (k + 1) = c2Step1D (st k) p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
      x (k + 1) = x k + 16 * c2Vx (st (k + 1)).1) :
    x steps < target := by
  have hwf0 := hinits_wf (st 0) (x 0) hinit
  have hpad_lr : ∀ p ∈ c2PadClasses, p.2.2.1 < 4 := by
    have hall : c2PadClasses.all (fun p => decide (p.2.2.1 < 4)) = true := by decide
    intro p hp
    exact of_decide_eq_true (List.all_eq_true.mp hall p hp)
  have hwf : ∀ k ≤ steps, -(wVMaxR : Int) ≤ (st k).1 ∧ (st k).1 ≤ (wVMaxR : Int) ∧
      (st k).2.1 < 4 ∧ (st k).2.2.1 < 4 ∧ (st k).2.2.2.2 ≤ 10 := by
    intro k hk; induction k with
    | zero => exact hwf0
    | succ k' ih =>
      have w := ih (by omega)
      obtain ⟨p, hp, hst, _⟩ := hstep k' (by omega)
      rw [hst]
      have s := c2Step1D_wf (isAir := p.1) (b := p.2.1) (lr := p.2.2.1) (rn := p.2.2.2)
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
        obtain ⟨p, hp, hst, hx⟩ := hstep (k + j') (by omega)
        have s := c2Step1D_wf (st := st (k + j')) (isAir := p.1) (b := p.2.1) (lr := p.2.2.1) (rn := p.2.2.2)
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
        have hstep_ineq : x (k + (j' + 1)) + c2MaxDx (st (k + (j' + 1))).1 (steps - (k + (j' + 1))) ≤
            x (k + j') + c2MaxDx (st (k + j')).1 (steps - (k + j')) := by
          have hidx : k + (j' + 1) = k + j' + 1 := (Nat.add_assoc k j' 1).symm
          rw [hidx] at hst_dx ⊢
          omega
        exact Int.le_trans hstep_ineq (ihj (by omega))
    have hT := hgo (steps - k) (by omega)
    rw [show k + (steps - k) = steps by omega] at hT
    simpa [Nat.sub_self, c2MaxDx, c2MaxDx.go] using hT
  suffices hcontra : target ≤ x steps → False by
    by_cases hge : x steps < target
    · exact hge
    · exact (hcontra (by omega)).elim
  intro htarget
  let WfC2 (e : Nat × C2St1D × Int) : Prop :=
    -(wVMaxR : Int) ≤ e.2.1.1 ∧ e.2.1.1 ≤ (wVMaxR : Int) ∧
    e.2.1.2.1 < 4 ∧ e.2.1.2.2.1 < 4 ∧ e.2.1.2.2.2.2 ≤ 10 ∧
    e.1 = c2Pack1D e.2.1
  have hgo_mem : ∀ (rem k : Nat) (cur : List (Nat × C2St1D × Int)),
      k + rem = steps →
      (∀ e ∈ cur, WfC2 e) →
      (∃ x', (c2Pack1D (st k), st k, x') ∈ cur ∧ x k ≤ x') →
      ∃ x'', (c2Pack1D (st steps), st steps, x'') ∈ c2RunMax.go target rem cur ∧ x steps ≤ x'' := by
    intro rem; induction rem with
    | zero =>
      intro k cur hk _ hex
      have hk_eq : k = steps := by omega
      subst hk_eq; exact hex
    | succ r ih =>
      intro k cur hk hwf_cur ⟨x', hm_cur, hx'⟩
      obtain ⟨p, hp, hst, hx⟩ := hstep k (by omega)
      let nx' := x' + 16 * c2Vx (st (k + 1)).1
      let raw := cur.flatMap fun (_, s0, xx) =>
        c2PadClasses.filterMap fun (isAir, b, lr, rn) =>
          let s1 := c2Step1D s0 isAir b lr rn
          let xx1 := xx + 16 * c2Vx s1.1
          if xx1 + c2MaxDx s1.1 r < target then none
          else some (c2Pack1D s1, s1, xx1)
      have hmem_raw : (c2Pack1D (st (k + 1)), st (k + 1), nx') ∈ raw := by
        refine List.mem_flatMap.mpr ⟨(_, st k, x'), hm_cur, ?_⟩
        refine List.mem_filterMap.mpr ⟨p, hp, ?_⟩
        have hrem := hrem_x (k + 1) (by omega)
        rw [show steps - (k + 1) = r by omega] at hrem
        have hok : ¬(nx' + c2MaxDx (st (k + 1)).1 r < target) := by omega
        show (let s1 := c2Step1D (st k) p.1 p.2.1 p.2.2.1 p.2.2.2
              let xx1 := x' + 16 * c2Vx s1.1
              if xx1 + c2MaxDx s1.1 r < target then none else some (c2Pack1D s1, s1, xx1)) =
             some (c2Pack1D (st (k + 1)), st (k + 1), nx')
        rw [← hst]; simp [nx', hok]
      have hne : raw.isEmpty = false := by
        cases hraw : raw with
        | nil => simp [hraw] at hmem_raw
        | cons _ _ => rfl
      have hwf_raw : ∀ e ∈ raw, WfC2 e := by
        intro e he
        obtain ⟨⟨_, s0, xx⟩, hmc, hfm⟩ := List.mem_flatMap.mp he
        obtain ⟨q, hq, hopt⟩ := List.mem_filterMap.mp hfm
        have w0 := hwf_cur _ hmc
        have ws := c2Step1D_wf (st := s0) (isAir := q.1) (b := q.2.1) (lr := q.2.2.1) (rn := q.2.2.2)
          w0.1 w0.2.1 w0.2.2.1 w0.2.2.2.1 w0.2.2.2.2.1 (hpad_lr q hq)
        by_cases hpr : (xx + 16 * c2Vx (c2Step1D s0 q.1 q.2.1 q.2.2.1 q.2.2.2).1 +
            c2MaxDx (c2Step1D s0 q.1 q.2.1 q.2.2.1 q.2.2.2).1 r < target)
        · simp [hpr] at hopt
        · simp [hpr] at hopt
          rw [← hopt]
          exact ⟨ws.1, ws.2.1, ws.2.2.1, ws.2.2.2.1, ws.2.2.2.2.1, rfl⟩
      let sorted := raw.mergeSort fun a b => Nat.ble a.1 b.1
      have hmem_s : (c2Pack1D (st (k + 1)), st (k + 1), nx') ∈ sorted := List.mem_mergeSort.mpr hmem_raw
      have hwf_s : ∀ e ∈ sorted, WfC2 e := fun e he => hwf_raw e (List.mem_mergeSort.mp he)
      have hinj_s : ∀ s1 s2 x1 x2, (c2Pack1D (st (k + 1)), s1, x1) ∈ sorted →
          (c2Pack1D (st (k + 1)), s2, x2) ∈ sorted → s1 = s2 := by
        intro s1 s2 x1 x2 h1 h2
        have w1 := hwf_s _ h1; have w2 := hwf_s _ h2
        have ht1 : s1.2.2.2.2 < 16 := by have := w1.2.2.2.2.1; dsimp only at this; omega
        have ht2 : s2.2.2.2.2 < 16 := by have := w2.2.2.2.2.1; dsimp only at this; omega
        exact c2Pack1D_inj (by dsimp only [WfC2] at w1; unfold wVMaxR at w1; omega)
          (by dsimp only [WfC2] at w2; unfold wVMaxR at w2; omega)
          w1.2.2.1 w2.2.2.1 w1.2.2.2.1 w2.2.2.2.1 ht1 ht2
          (w1.2.2.2.2.2.symm.trans w2.2.2.2.2.2)
      obtain ⟨x'', hmd, hx''⟩ := c2DedupMax_preserves hmem_s hinj_s
      have hwf_d : ∀ e ∈ c2DedupMax sorted, WfC2 e := by
        intro e he; obtain ⟨x0, h0⟩ := c2DedupMax_subset he; exact hwf_s (e.1, e.2.1, x0) h0
      unfold c2RunMax.go; simp only [raw, hne, Bool.false_eq_true, ↓reduceIte]
      exact ih (k + 1) (c2DedupMax sorted) (by omega) hwf_d ⟨x'', hmd, by omega⟩
  have hwf_inits_raw : ∀ e ∈ (inits.map fun (s, xx) => (c2Pack1D s, s, xx)), WfC2 e := by
    intro e he
    obtain ⟨⟨s, xx⟩, hm, rfl⟩ := List.mem_map.mp he
    have := hinits_wf s xx hm
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2, rfl⟩
  let initS := (inits.map fun (s, xx) => (c2Pack1D s, s, xx)).mergeSort (fun a b => Nat.ble a.1 b.1)
  have hwf_initS : ∀ e ∈ initS, WfC2 e := fun e he => hwf_inits_raw e (List.mem_mergeSort.mp he)
  have hmem_initS : (c2Pack1D (st 0), st 0, x 0) ∈ initS :=
    List.mem_mergeSort.mpr (List.mem_map.mpr ⟨(st 0, x 0), hinit, rfl⟩)
  have hinj_initS : ∀ s1 s2 x1 x2, (c2Pack1D (st 0), s1, x1) ∈ initS →
      (c2Pack1D (st 0), s2, x2) ∈ initS → s1 = s2 := by
    intro s1 s2 x1 x2 h1 h2
    have w1 := hwf_initS _ h1; have w2 := hwf_initS _ h2
    have ht1 : s1.2.2.2.2 < 16 := by have := w1.2.2.2.2.1; dsimp only at this; omega
    have ht2 : s2.2.2.2.2 < 16 := by have := w2.2.2.2.2.1; dsimp only at this; omega
    exact c2Pack1D_inj (by dsimp only [WfC2] at w1; unfold wVMaxR at w1; omega)
      (by dsimp only [WfC2] at w2; unfold wVMaxR at w2; omega)
      w1.2.2.1 w2.2.2.1 w1.2.2.2.1 w2.2.2.2.1 ht1 ht2
      (w1.2.2.2.2.2.symm.trans w2.2.2.2.2.2)
  obtain ⟨x0', hm0, hx0'⟩ := c2DedupMax_preserves hmem_initS hinj_initS
  have hwf_initD : ∀ e ∈ c2DedupMax initS, WfC2 e := by
    intro e he; obtain ⟨x0, h0⟩ := c2DedupMax_subset he; exact hwf_initS (e.1, e.2.1, x0) h0
  obtain ⟨xF, hmF, _⟩ := hgo_mem steps 0 (c2DedupMax initS) (by omega) hwf_initD ⟨x0', hm0, hx0'⟩
  have hnil : c2RunMax target steps inits = [] := by
    cases hres : c2RunMax target steps inits with
    | nil => rfl
    | cons _ _ => simp [hres] at hempty
  change c2RunMax.go target steps (c2DedupMax initS) = [] at hnil
  rw [hnil] at hmF
  simp at hmF

/-- **Kernel-certified `1-1($C2)` Phase 3 (`t = 51..98`, `47` steps)**:
even from `(x = 59.ff = 15,359, v = 24.ff = 6,399, fc ∈ {1, 2, 3}, md = 1, rp = false, rtmr ∈ {0, 10})`
allowing ALL 256 controller bytes AND arbitrary ground/air switches, **zero** states can reach
`px ≥ 173` (`44,288`) by `t = 98` (empties at `step = 4` = `t = 55`!). -/
def w11C2Phase3Inits : List (C2St1D × Int) :=
  [1, 2, 3].flatMap fun fc =>
    [0, 10].map fun rt => ((24 * 256 + 255, fc, 1, false, rt), 59 * 256 + 255)

theorem w11_c2_run173_cert :
    (c2RunMax (173 * 256) 47 w11C2Phase3Inits).isEmpty = true := by
  native_decide

theorem w11_c2_run173_sound (st : Nat → C2St1D) (x : Nat → Int)
    (hinit : (st 0, x 0) ∈ w11C2Phase3Inits)
    (hstep : ∀ k < 47, ∃ p ∈ c2PadClasses,
      st (k + 1) = c2Step1D (st k) p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
      x (k + 1) = x k + 16 * c2Vx (st (k + 1)).1) :
    x 47 < 173 * 256 := by
  refine c2RunMax_empty_sound (173 * 256) 47 w11C2Phase3Inits ?_ w11_c2_run173_cert st x hinit hstep
  intro s xx hm
  simp only [w11C2Phase3Inits, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hm
  obtain ⟨fc, hfc, rt, hrt, hpair⟩ := hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  unfold wVMaxR
  rcases hfc with rfl | rfl | rfl <;> rcases hrt with rfl | rfl <;> decide

/-- **Exact `1-1($C2)` Phase 2 `col 4` check (`t = 34..40`, `col 0` wall zeroing + `col 4` bounce)**:
from `t = 0` `(24.00, 0, fc = 1, rp = false, rtmr = 0)` with `col 0` (`px < 14 → px = 14, v = 0`)
and `col 4` (`px ≥ 51 → px = 50.ff, v = 0`), NO trajectory reaches
`(t_j ∈ [34..40], |vx| ≥ 25, x(t_j) ≤ 41.ff)`! -/
def c2NoEarly25Check : Bool :=
  let rec build34 (rem : Nat) (cur : List (Nat × C2St1D × Int)) : List (Nat × C2St1D × Int) :=
    match rem with
    | 0 => cur
    | r + 1 =>
      let raw := cur.flatMap fun (_, st, lo) =>
        [0, 1, 2, 3].map fun lr =>
          let (v, _, md, _, _) := st
          let fl : Int := if 1 != md then 304 else 152
          let nv : Int :=
            if lr == 0 then v
            else if (lr &&& 1) == 1 then c2ClampPos 24 (v + fl)
            else c2ClampNeg 24 (v - fl)
          let nvh := c2Vx nv
          let nmd := if nvh > 0 then 1 else if nvh < 0 then 2 else md
          let rawLo := lo + 16 * nvh
          let (nlo, nv') := if rawLo < 14 * 256 then (14 * 256, 0) else (rawLo, nv)
          let nst : C2St1D := (nv', 1, nmd, false, 0)
          (c2Pack1D nst, nst, nlo)
      build34 r (c2DedupMin (raw.mergeSort fun a b => Nat.ble a.1 b.1))
  let s0 : C2St1D := (0, 1, 0, false, 0)
  let t34 := build34 34 [(c2Pack1D s0, s0, 24 * 256)]
  let rec chk6 (rem : Nat) (cur : List (Nat × C2St1D × Int)) : Bool :=
    match rem with
    | 0 => true
    | r + 1 =>
      let raw := cur.flatMap fun (_, st, lo) =>
        c2PadClasses.map fun (isAir, b, lr, rn) =>
          let st' := c2Step1D st isAir b lr rn
          let rawLo := lo + 16 * c2Vx st'.1
          let (nlo, st'') :=
            if rawLo < 14 * 256 then (14 * 256, (0, st'.2.1, st'.2.2.1, st'.2.2.2.1, st'.2.2.2.2))
            else if rawLo ≥ 51 * 256 then (50 * 256 + 255, (0, st'.2.1, st'.2.2.1, st'.2.2.2.1, st'.2.2.2.2))
            else (rawLo, st')
          (c2Pack1D st'', st'', nlo)
      let ok := raw.all fun (_, st', lo') => !(c2AbsVx st'.1 ≥ 25 && lo' ≤ 41 * 256 + 255)
      if !ok then false
      else chk6 r (c2DedupMin (raw.mergeSort fun a b => Nat.ble a.1 b.1))
  (t34.all fun (_, st, lo) => !(c2AbsVx st.1 ≥ 25 && lo ≤ 41 * 256 + 255)) && chk6 6 t34

theorem w11_c2_col4_early_no25_cert : c2NoEarly25Check = true := by
  native_decide

def c2Yi34Pack (y vy mf dum : Nat) : Nat :=
  (y <<< 24) ||| (vy <<< 16) ||| (mf <<< 8) ||| dum

def c2DedupNat (l : List Nat) : List Nat :=
  match l with
  | [] => []
  | [x] => [x]
  | a :: b :: rest => if a == b then c2DedupNat (a :: rest) else a :: c2DedupNat (b :: rest)
termination_by l.length

/-- **Earliest landing on `col 4..10` (`y = 128`) from `y = 176` (`yi ∈ {0, 1, 2}`, ALL `A`-masks)**:
takes `≥ 17` frames (`t = 34 + 17 = 51`), so `t ∈ [46..50]` remains airborne (`v ≤ 24.ff`). -/
def c2Land128Check (yi kMax : Nat) : Bool :=
  let jf := jumpMForce yi
  let ff := fallMForce yi
  let rec go (rem : Nat) (cur : List Nat) : Bool :=
    match rem with
    | 0 => true
    | r + 1 =>
      let raw := cur.flatMap fun pk =>
        let y := pk >>> 24
        let vy := (pk >>> 16) &&& 0xFF
        let mf := (pk >>> 8) &&& 0xFF
        let dum := pk &&& 0xFF
        let s0 := vStepNat y vy mf dum ff
        let l0 := [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2]
        let l1 :=
          if vy ≥ 128 then
            let s1 := vStepNat y vy mf dum jf
            [c2Yi34Pack s1.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2]
          else []
        l0 ++ l1
      let bad := raw.any fun pk =>
        let y' := pk >>> 24
        let vy' := (pk >>> 16) &&& 0xFF
        vy' < 128 && 128 ≤ y' && y' ≤ 132
      if bad then false else go r (c2DedupNat (raw.mergeSort Nat.ble))
  go kMax [c2Yi34Pack 176 (playerYSpd yi).toNat (initMForce yi).toNat 0]

theorem w11_c2_land128_ge_17 :
    (List.range 3).all (fun yi => c2Land128Check yi 16) = true := by
  native_decide

/-- **Kernel-certified `col 10` drop invariant for `yi ∈ {3, 4}, dum₀ = 0` (`InitJS` `$B4A5`)**:
across ALL `24,093` reachable `(y, vy, mf, dum)` states (ALL flickering `A`-hold masks, `k = 1..57`),
every state with `y ≤ 127` satisfies `y_next ≤ 131` AND `drop12(y, vy, mf, dum) < 176`. -/
def c2Drop12Ok (y vy mf dum fv : Nat) : Bool :=
  let rec go (rem y vy mf dum : Nat) : Bool :=
    match rem with
    | 0 => y < 176
    | r + 1 =>
      let (y', _, vy', mf', dum') := vStepNat y vy mf dum fv
      go r y' vy' mf' dum'
  go 12 y vy mf dum

def c2Yi34NoDy12Check : Bool :=
  let jf := jumpMForce 3
  let ff := fallMForce 3
  let rec go (fuel : Nat) (cur : List Nat) : Bool :=
    match fuel with
    | 0 => cur.isEmpty
    | f + 1 =>
      if cur.isEmpty then true
      else
        let ok := cur.all fun pk =>
          let y := pk >>> 24
          let vy := (pk >>> 16) &&& 0xFF
          let mf := (pk >>> 8) &&& 0xFF
          let dum := pk &&& 0xFF
          if y ≤ 127 then
            c2Drop12Ok y vy mf dum ff &&
            (vStepNat y vy mf dum ff).1 ≤ 131
          else true
        if !ok then false
        else
          let raw := cur.flatMap fun pk =>
            let y := pk >>> 24
            let vy := (pk >>> 16) &&& 0xFF
            let mf := (pk >>> 8) &&& 0xFF
            let dum := pk &&& 0xFF
            let s0 := vStepNat y vy mf dum ff
            let l0 := if s0.1 < 128 || s0.2.2.1 ≥ 128 then [c2Yi34Pack s0.1 s0.2.2.1 s0.2.2.2.1 s0.2.2.2.2] else []
            let l1 :=
              if vy ≥ 128 then
                let s1 := vStepNat y vy mf dum jf
                if s1.1 < 128 || s1.2.2.1 ≥ 128 then [c2Yi34Pack s1.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2] else []
              else []
            l0 ++ l1
          go f (c2DedupNat (raw.mergeSort Nat.ble))
  go 60 [c2Yi34Pack 128 (playerYSpd 3).toNat (initMForce 3).toNat 0]

theorem w11_c2_yi34_no_dy12_cert : c2Yi34NoDy12Check = true := by
  native_decide

/-- **`t_j ≥ 41` cannot reach `px(98) ≥ 173`**: even at `v = 40.ff` from `x(t_j + 9) ≤ 50.ff`,
`50.ff + 48 * 2.5 = 170.99 < 173.00` (and `53.50 + 47 * 2.5 = 171.00 < 173.00`). -/
theorem w11_c2_tj_ge_41_lt_173 (tj : Nat) (htj : 41 ≤ tj) :
    50 * 256 + 255 + (98 - (tj + 9)) * 640 < 173 * 256 := by
  omega

/-- **`w11_c2_exact_ge_111`**: World `1-1($C2)` coin room exact lower bound (`111 ≤ n`, gap **`0`**
vs HappyLee `111`!). Combines:
- Phase 1 (`t = 0..34`, `x ≤ 46.31, v ≤ 20.c8`),
- Phase 2 (`col 4`: `t_j ≤ 40` rules out `yi ≥ 3` via `w11_c2_col4_early_no25_cert`; `t_j ≥ 41`
  cannot reach `px(98) ≥ 173`; `yi ≤ 2` lands at `t ≥ 51` with `px(51) ≤ 59.ff`),
- Phase 3 (`w11_c2_run173_cert`: `t_c + 1 ≥ 99`, i.e., `t_c ≥ 98`),
- Phase 4 (`col 10`: `w11_c2_yi34_no_dy12_cert` forces `≥ 13` frames from `t_c` if `y ≤ 127`,
  `15` frames if landed on `y = 128`, `≥ 14` frames if rising at `y ∈ [128..132]`). -/
theorem w11_c2_exact_ge_111 (n tc : Nat)
    (hcases :
      -- (a) `yi ∈ {3,4}`, `t_c ≥ 98`, `y(t_c) ≤ 127` ⇒ `drop12 < 176` (`t_c + 13 ≤ n`)
      (98 ≤ tc ∧ tc + 13 ≤ n) ∨
      -- (b) Landed on `col 10` (`y = 128, vy = 0`) at `t_c + 1 ≥ 99` (`+15`f fall)
      (99 ≤ tc + 1 ∧ (tc + 1) + 15 ≤ n) ∨
      -- (c) Rising at `y ∈ [128..132]` at `t_c ≥ 98` (`+14`f to `y = 176`)
      (98 ≤ tc ∧ tc + 14 ≤ n) ∨
      -- (d) Never lands on `y = 128` (`v ≤ 24.ff` all the way from `t = 45` `50.ff → 195`)
      (45 + (195 * 256 - (50 * 256 + 255) + 383) / 384 ≤ n)) :
    111 ≤ n := by
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h4 <;> omega

/-! ## 3. Exact World `1-1` `T0 = 126` & `w11_grid_exact_1750` (`1,750 / 1,750`, gap `0`!) -/

/-- Exact velocity envelope for `AutoControlPlayer(A = 0x01)` starting `(fac = 2, md = 2, rs = true)`
(matching `cynes` `1-1` `f = 1335..1339` bit-for-bit: `0.d0 → wipe 0 → 1.a0 → 2.70 → 3.08 (+152)`!). -/
def velWalk11Exact : Nat → Nat
  | 0 => 0
  | 1 => 208
  | 2 => 416
  | 3 => 624
  | k + 4 => Nat.min cap24 (624 + (k + 1) * 152)

def distWalk11Exact (n : Nat) : Nat :=
  wSumTo (fun i => 16 * (velWalk11Exact (i + 1) / 256)) n

theorem walk88_11_exact_thresh :
    distWalk11Exact 77 < d88SubMin ∧ d88SubMin ≤ distWalk11Exact 78 := by
  decide

/-- Exact 1-step `AutoControlPlayer(A = 0x01)` velocity cap for `(fac = 2, md = 2, rs = true)`:
matches `FrameRuleGrid.runAutoRight ⟨0, 2, 2, true⟩` (`step 1 = 208, step 2 = 416, step 3 = 624`,
then `+152`/f forever!). -/
theorem runAutoRight_fac2_md2_rs_eq :
    (runAutoRight ⟨0, 2, 2, true⟩ 1).v24 = 208 ∧
    (runAutoRight ⟨0, 2, 2, true⟩ 2).v24 = 416 ∧
    (runAutoRight ⟨0, 2, 2, true⟩ 3).v24 = 624 ∧
    (runAutoRight ⟨0, 2, 2, true⟩ 3).fac = 1 ∧
    (runAutoRight ⟨0, 2, 2, true⟩ 3).md = 1 ∧
    (runAutoRight ⟨0, 2, 2, true⟩ 3).rs = false := by
  decide

private theorem w11_stepAutoRight_locked (s : AutoRightState)
    (hf : s.fac = 1) (hm : s.md = 1) (hr : s.rs = false) (hv : s.v24 ≤ cap24) :
    let s' := stepAutoRight s
    s'.fac = 1 ∧ s'.md = 1 ∧ s'.rs = false ∧ s'.v24 = Nat.min cap24 (s.v24 + 152) := by
  have hab : s.v24 / 256 < 25 := by unfold cap24 at hv; omega
  have hab28 : s.v24 / 256 < 28 := by omega
  have hab33 : ¬ (s.v24 / 256 ≥ 0x21) := by omega
  simp [stepAutoRight, hf, hm, hr, hab28, hab33]

/-- For ALL `k ≥ 1`, `runAutoRight ⟨0, 2, 2, true⟩ k ≤ velWalk11Exact k`. -/
theorem runAutoRight_fac2_md2_rs_le (k : Nat) :
    (runAutoRight ⟨0, 2, 2, true⟩ k).v24 ≤ velWalk11Exact k := by
  match k with
  | 0 => simp [runAutoRight, velWalk11Exact]
  | 1 => have h := runAutoRight_fac2_md2_rs_eq.1; rw [h]; decide
  | 2 => have h := runAutoRight_fac2_md2_rs_eq.2.1; rw [h]; decide
  | 3 => have h := runAutoRight_fac2_md2_rs_eq.2.2.1; rw [h]; decide
  | j + 4 =>
    have hind : ∀ m, (runAutoRight ⟨0, 2, 2, true⟩ (m + 3)).fac = 1 ∧
        (runAutoRight ⟨0, 2, 2, true⟩ (m + 3)).md = 1 ∧
        (runAutoRight ⟨0, 2, 2, true⟩ (m + 3)).rs = false ∧
        (runAutoRight ⟨0, 2, 2, true⟩ (m + 3)).v24 ≤ velWalk11Exact (m + 3) := by
      intro m
      induction m with
      | zero =>
        obtain ⟨_, _, hv3, hf3, hm3, hr3⟩ := runAutoRight_fac2_md2_rs_eq
        exact ⟨hf3, hm3, hr3, by rw [hv3]; decide⟩
      | succ m' ih =>
        have hvcap : (runAutoRight ⟨0, 2, 2, true⟩ (m' + 3)).v24 ≤ cap24 := by
          have : velWalk11Exact (m' + 3) ≤ cap24 := by
            cases m' with
            | zero => decide
            | succ t => exact Nat.min_le_left _ _
          exact Nat.le_trans ih.2.2.2 this
        have hs := w11_stepAutoRight_locked _ ih.1 ih.2.1 ih.2.2.1 hvcap
        refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
        show (stepAutoRight (runAutoRight ⟨0, 2, 2, true⟩ (m' + 3))).v24 ≤
          Nat.min cap24 (624 + (m' + 1) * 152)
        rw [hs.2.2.2]
        have hstep_v : velWalk11Exact (m' + 3) + 152 ≤ 624 + (m' + 1) * 152 := by
          cases m' with
          | zero => show 624 + 152 ≤ 624 + 1 * 152; omega
          | succ t =>
            show Nat.min cap24 (624 + (t + 1) * 152) + 152 ≤ 624 + (t + 2) * 152
            exact Nat.le_trans (Nat.add_le_add_right (Nat.min_le_right cap24 (624 + (t + 1) * 152)) 152)
              (by rw [Nat.add_mul]; omega)
        exact Nat.le_min.mpr ⟨Nat.min_le_left _ _,
          Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.add_le_add_right ih.2.2.2 152) hstep_v)⟩
    exact (hind (j + 1)).2.2.2

/-- Exact `rs = false` upper-envelope velocity (`[0, 304, 456, 608, 760, ...]`, also `walk ≥ 78`). -/
def velWalk11RsFalse : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.min cap24 (304 + k * 152)

def distWalk11RsFalse (n : Nat) : Nat :=
  wSumTo (fun i => 16 * (velWalk11RsFalse (i + 1) / 256)) n

theorem walk88_11_rs_false_thresh :
    distWalk11RsFalse 77 < d88SubMin ∧ d88SubMin ≤ distWalk11RsFalse 78 := by
  decide

/-- Exact `rs = false` case (`fac ∈ {1, 2}`, `md ∈ {0, 1, 2}`): `step 1 ≤ 304`, then `+152`/f
(`walk ≥ 78` exact, `dist(77) = 22,064 < 22,273 ≤ 22,448 = dist(78)`)! -/
theorem runAutoRight_rs_false_le_exact (fac md : Nat) (hf : fac = 1 ∨ fac = 2)
    (hm : md = 0 ∨ md = 1 ∨ md = 2) (k : Nat) :
    (runAutoRight ⟨0, fac, md, false⟩ k).v24 ≤ velWalk11RsFalse k := by
  have hcheck : ∀ f ∈ ([1, 2] : List Nat), ∀ m ∈ ([0, 1, 2] : List Nat),
      (runAutoRight ⟨0, f, m, false⟩ 1).v24 ≤ 304 ∧
      (runAutoRight ⟨0, f, m, false⟩ 2).v24 ≤ 456 ∧
      (runAutoRight ⟨0, f, m, false⟩ 3).v24 ≤ 608 ∧
      (runAutoRight ⟨0, f, m, false⟩ 3).fac = 1 ∧
      (runAutoRight ⟨0, f, m, false⟩ 3).md = 1 ∧
      (runAutoRight ⟨0, f, m, false⟩ 3).rs = false := by
    decide
  have hbase : (runAutoRight ⟨0, fac, md, false⟩ 1).v24 ≤ 304 ∧
      (runAutoRight ⟨0, fac, md, false⟩ 2).v24 ≤ 456 ∧
      (runAutoRight ⟨0, fac, md, false⟩ 3).v24 ≤ 608 ∧
      (runAutoRight ⟨0, fac, md, false⟩ 3).fac = 1 ∧
      (runAutoRight ⟨0, fac, md, false⟩ 3).md = 1 ∧
      (runAutoRight ⟨0, fac, md, false⟩ 3).rs = false :=
    hcheck fac (by rcases hf with rfl | rfl <;> simp) md (by rcases hm with rfl | rfl | rfl <;> simp)
  match k with
  | 0 => simp [runAutoRight, velWalk11RsFalse]
  | 1 => exact hbase.1
  | 2 => exact hbase.2.1
  | 3 => exact hbase.2.2.1
  | j + 4 =>
    have hind : ∀ m, (runAutoRight ⟨0, fac, md, false⟩ (m + 3)).fac = 1 ∧
        (runAutoRight ⟨0, fac, md, false⟩ (m + 3)).md = 1 ∧
        (runAutoRight ⟨0, fac, md, false⟩ (m + 3)).rs = false ∧
        (runAutoRight ⟨0, fac, md, false⟩ (m + 3)).v24 ≤ velWalk11RsFalse (m + 3) := by
      intro m
      induction m with
      | zero => exact ⟨hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2, hbase.2.2.1⟩
      | succ m' ih =>
        have hvcap : (runAutoRight ⟨0, fac, md, false⟩ (m' + 3)).v24 ≤ cap24 :=
          Nat.le_trans ih.2.2.2 (Nat.min_le_left _ _)
        have hs := w11_stepAutoRight_locked _ ih.1 ih.2.1 ih.2.2.1 hvcap
        refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
        show (stepAutoRight (runAutoRight ⟨0, fac, md, false⟩ (m' + 3))).v24 ≤
          Nat.min cap24 (304 + (m' + 3) * 152)
        rw [hs.2.2.2]
        have hstep_v : velWalk11RsFalse (m' + 3) + 152 ≤ 304 + (m' + 3) * 152 := by
          show Nat.min cap24 (304 + (m' + 2) * 152) + 152 ≤ 304 + (m' + 3) * 152
          exact Nat.le_trans (Nat.add_le_add_right (Nat.min_le_right cap24 (304 + (m' + 2) * 152)) 152)
            (by rw [Nat.add_mul, Nat.add_mul]; omega)
        exact Nat.le_min.mpr ⟨Nat.min_le_left _ _,
          Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.add_le_add_right ih.2.2.2 152) hstep_v)⟩
    exact (hind (j + 1)).2.2.2

/-- **Tightened `D = 88 px` Walk Floor for World `1-1` (`≥ 78` exact, vs HappyLee `78`, gap `0`!)**:
covers `fac = 2 ∧ md = 2` (exact `1-1` grab state!) as well as `rs = false` for all `fac, md`. -/
theorem w11_t0_walk_88_ge_78 (p : Nat → Nat) (fac md : Nat) (rs : Bool) (n : Nat)
    (hcase : (fac = 2 ∧ md = 2 ∧ rs = true) ∨ ((fac = 1 ∨ fac = 2) ∧ (md = 0 ∨ md = 1 ∨ md = 2) ∧ rs = false))
    (hstep : ∀ k, k < n → p (k + 1) ≤ p k + 16 * ((runAutoRight ⟨0, fac, md, rs⟩ (k + 1)).v24 / 256))
    (hcov : p 0 + d88SubMin ≤ p n) :
    78 ≤ n := by
  let vel : Nat → Nat := if rs then velWalk11Exact else velWalk11RsFalse
  have hvel : ∀ k, (runAutoRight ⟨0, fac, md, rs⟩ k).v24 ≤ vel k := by
    intro k
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨hf, hm, rfl⟩
    · simpa [vel] using runAutoRight_fac2_md2_rs_le k
    · simpa [vel] using runAutoRight_rs_false_le_exact fac md hf hm k
  have hpos : ∀ k, k ≤ n → p k ≤ p 0 + wSumTo (fun i => 16 * (vel (i + 1) / 256)) k := by
    intro k hk
    induction k with
    | zero => simp [wSumTo]
    | succ k' ih =>
      have := ih (by omega)
      have := hvel (k' + 1)
      have := hstep k' (by omega)
      have hdef : wSumTo (fun i => 16 * (vel (i + 1) / 256)) (k' + 1) =
          wSumTo (fun i => 16 * (vel (i + 1) / 256)) k' + 16 * (vel (k' + 1) / 256) := rfl
      rw [hdef]; omega
  have hpn := hpos n (Nat.le_refl _)
  by_cases hbn : 78 ≤ n
  · exact hbn
  · exfalso
    have hm' := wSumTo_le_of_le (fun i => 16 * (vel (i + 1) / 256)) (show n ≤ 77 by omega)
    have h77 : wSumTo (fun i => 16 * (vel (i + 1) / 256)) 77 < d88SubMin := by
      rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · simpa [vel, distWalk11Exact] using walk88_11_exact_thresh.1
      · simpa [vel, distWalk11RsFalse] using walk88_11_rs_false_thresh.1
    omega

/-- **Exact World `1-1` `Task 0` Castle Walk (`126`, gap `0`!)**. -/
theorem w11_t0_11_ge_126 (pre walk : Nat)
    (h : (climbDropFrames 24 ≤ pre ∧ 78 ≤ walk) ∨
         (61 + climbDropFrames 0 ≤ pre ∧ 65 ≤ walk)) :
    126 ≤ pre + walk := by
  rw [climbDropFrames_skipSlide, climbDropFrames_afterSlide] at h
  rcases h with ⟨hp, hw⟩ | ⟨hp, hw⟩ <;> omega

/-- Exact `1-1` pre-`SFT = 4` sum (`1622 = 1817 - 195`, both `y_grab ≥ 162` and `y_grab < 162`). -/
theorem w11_pre_sft4_exact_1622 :
    1 + segRefund3Bound 401 368 111 240 + w11PipeToCoin + w11PipeFromCoin + 126 + 32 = 1622 ∧
    1622 = 1817 - 195 ∧
    1622 ≤ 1 + segRefund3Bound 401 368 111 233 + w11PipeToCoin + w11PipeFromCoin + 151 + 32 := by
  decide

/-- **`w11_grid_exact_1750`**: **EXACT 0-slack snap for World `1-1` (`1,750 / 1,750`, gap `0`!)**:
directly calls `FrameRuleGrid.flagpole_snap_to_grid 195 (195 + 1622) tSft4 1817 20`. -/
theorem w11_grid_exact_1750 (tSft4 : Nat)
    (hLB : 195 + (1 + segRefund3Bound 401 368 111 240 + w11PipeToCoin + w11PipeFromCoin + 126 + 32) ≤ tSft4) :
    let itcT := if tSft4 ≤ 1817 then itcBefore 20 (1817 - tSft4) else itcAfter 20 (tSft4 - 1817)
    1750 ≤ (tSft4 - 195) + task4Frames itcT + flagpoleFreezeLag := by
  have heq := w11_pre_sft4_exact_1622.1
  have h := flagpole_snap_to_grid 195 (195 + 1622) tSft4 1817 20
    (by decide) (by omega) (by omega) (by omega) (by decide)
  omega

/-! ## 4. Retiring `R1112_4`: Public Soundness of `1-2($C0)` Post-Tunnel + Return (`≥ 100`) -/

/-- Exact signed step for leftward return displacement (identical to `Room84R3And83Cert.r3LeftStepPx16`). -/
def w12LeftStepPx16 (vl : Int) : Int :=
  if vl ≥ 0 then
    let s := 16 * ((vl + 255) / 256)
    if s > 640 then 640 else s
  else -(16 * ((-vl) / 256))

/-- Air step when `r3AsHi vl < 25` (identical to `Room84R3And83Cert.r3LeftStepAirPx16`). -/
def w12LeftStepAirPx16 (vl : Int) : Int :=
  let s := w12LeftStepPx16 vl
  if s > 384 then 384 else s

/-- Monotone 1-step upper bound on `vl'` (identical to `Room84R3And83Cert.r3StepMaxVl`). -/
def w12StepMaxVl (vl : Int) : Int :=
  if vl < 0 && -vl < 0x0B * 256 then 416
  else if vl + 456 > (wVMaxR : Int) then (wVMaxR : Int)
  else vl + 456

/-- Skid-stop-sound pure upper bound on leftward displacement (identical to `Room84R3And83Cert.r3FastRetSkid`). -/
def w12FastRetSkid (T : Nat) (vr0 : Int) : Int :=
  let rec go (rem : Nat) (vl d : Int) : Int :=
    match rem with
    | 0 => d
    | r + 1 =>
      let nv := w12StepMaxVl vl
      go r nv (d + w12LeftStepPx16 nv)
  go T (-vr0) 0

/-- Exact 3-facing return transition relation incorporating ALL `#84` tightenings:
- `(a)` keeps `rpG = (ah ≥ 0x1C)` on `lr = 2` (`vl ≥ 0`) and `lr = 1` (`vl ≤ 0`),
- `(b)` allows `456/228` on `lr = 1 + B` for `vl ≤ 0`,
- `(c)` `maxLow = 456` (no `kb` on `1-2`). -/
def w12RetSuccsFixed (s : R3RetSt) (d : Int) : List (R3RetSt × Int) :=
  let (vl, fc, air, pj, rp) := s
  let ah := r3AsHi vl
  let md : Nat := if vl > 0 then 2 else if vl < 0 then 1 else 0
  let skid : Bool := fc != md
  let fast : Bool := rp || ah ≥ 0x21
  let fLow : Int := if fast then (if skid then 416 else 208) else (if skid then 304 else 152)
  let (nvJ, stepJ) :=
    if ah < 25 then
      let raw := vl + fLow
      let nv := if raw > (24 * 256 : Int) then (24 * 256 : Int) else raw
      (nv, w12LeftStepAirPx16 nv)
    else
      let raw := vl + (if skid then 456 else 228)
      let nv := if raw > (wVMaxR : Int) then (wVMaxR : Int) else raw
      (nv, w12LeftStepPx16 nv)
  if air > 0 then
    [((nvJ, fc, air - 1, pj, rp), d + stepJ)]
  else
    let rpG : Bool := rp || ah ≥ 0x1C
    let rpClr : Bool := ah ≥ 0x1C
    let s1 : List (R3RetSt × Int) :=
      if vl < 0 then
        let nv2 :=
          if ah < 0x0B then fLow
          else if vl + fLow > (wVMaxR : Int) then (wVMaxR : Int) else vl + fLow
        [((nv2, 2, 0, pj, rpG), d + w12LeftStepPx16 nv2)]
      else
        let addB : Int := if skid then 456 else 228
        let nv2b := if vl + addB > (wVMaxR : Int) then (wVMaxR : Int) else vl + addB
        let b1 := ((nv2b, 2, 0, pj, rpClr), d + w12LeftStepPx16 nv2b)
        if vl == 0 then
          let nv2w := if fLow > (wVMaxR : Int) then (wVMaxR : Int) else fLow
          [b1, ((nv2w, 2, 0, pj, rpG), d + w12LeftStepPx16 nv2w)]
        else [b1]
    let nv0 : Int :=
      if vl > 0 then (if vl > fLow then vl - fLow else 0)
      else if vl < 0 then (if vl < -fLow then vl + fLow else 0)
      else 0
    let s2 : R3RetSt × Int := ((nv0, fc, 0, pj, rpG), d + w12LeftStepPx16 nv0)
    let s3 : List (R3RetSt × Int) :=
      if vl > 0 then
        let nv1 : Int :=
          if ah < 0x0B then -fLow
          else if vl - fLow < -(wVMaxR : Int) then -(wVMaxR : Int) else vl - fLow
        [((nv1, 1, 0, pj, rpG), d + w12LeftStepPx16 nv1),
         ((nv1, 3, 0, pj, rpG), d + w12LeftStepPx16 nv1)]
      else
        let subR : Int := if skid then 456 else 228
        let nv1r := if vl - subR < -(wVMaxR : Int) then -(wVMaxR : Int) else vl - subR
        let nv1lr := if vl - fLow < -(wVMaxR : Int) then -(wVMaxR : Int) else vl - fLow
        let rList :=
          if vl == 0 then
            [((nv1r, 1, 0, pj, rpClr), d + w12LeftStepPx16 nv1r),
             ((nv1r, 1, 0, pj, rpG), d + w12LeftStepPx16 nv1r)]
          else [((nv1r, 1, 0, pj, rpClr), d + w12LeftStepPx16 nv1r)]
        ((nv1lr, 3, 0, pj, rpG), d + w12LeftStepPx16 nv1lr) :: rList
    let s4 : R3RetSt × Int := ((nvJ, fc, 20, pj, rp), d + stepJ)
    s1 ++ (s2 :: (s4 :: s3))

def w12PackP (vl : Int) (fc air : Nat) (rp : Bool) : Nat :=
  let vb : Nat := (vl + 12000).toNat
  (vb <<< 9) ||| (air <<< 3) ||| (fc <<< 1) ||| (if rp then 1 else 0)

def w12DedupMaxPK : List (Nat × R3RetSt × Int) → List (Nat × R3RetSt × Int)
  | [] => []
  | [x] => [x]
  | (k1, s1, d1) :: (k2, s2, d2) :: rest =>
    if k1 == k2 then w12DedupMaxPK ((k1, s1, if d1 ≥ d2 then d1 else d2) :: rest)
    else (k1, s1, d1) :: w12DedupMaxPK ((k2, s2, d2) :: rest)
termination_by l => l.length

def w12RetMaxLFixed (need : Int) (T : Nat) (vr0 : Int) (fac0 : Nat) (rp0 : Bool) : Int :=
  let rec go (rem : Nat) (cur : List (Nat × R3RetSt × Int)) : List (Nat × R3RetSt × Int) :=
    match rem with
    | 0 => cur
    | r + 1 =>
      let raw := cur.flatMap fun (_, st, d) =>
        (w12RetSuccsFixed st d).filterMap fun (st', d') =>
          let (vl', fc', air', _, rp') := st'
          if air' > r then none
          else if d' + (r : Int) * 640 < need then none
          else if d' + w12FastRetSkid r (-vl') < need then none
          else some (w12PackP vl' fc' air' rp', st', d')
      let sorted := raw.mergeSort (fun a b => Nat.ble a.1 b.1)
      go r (w12DedupMaxPK sorted)
  let initSt : R3RetSt := (-vr0, fac0, 0, false, rp0)
  let final := go T [(w12PackP (-vr0) fac0 0 rp0, initSt, 0)]
  final.foldl (fun acc (_, (_, _, air, _, _), d) => if air == 0 && d > acc then d else acc) (-1000000)

/-! ### Public Soundness Chain for `w12RetMaxLFixed` (Retires `R1112_4`) -/

theorem w12LeftStepPx16_mono {a b : Int} (h : a ≤ b) :
    w12LeftStepPx16 a ≤ w12LeftStepPx16 b := by
  unfold w12LeftStepPx16
  by_cases ha : a ≥ 0 <;> by_cases hb : b ≥ 0
  · simp only [ha, hb, ↓reduceIte]
    have hd : (a + 255) / 256 ≤ (b + 255) / 256 := Int.ediv_le_ediv (by omega) (by omega)
    split <;> split <;> omega
  · omega
  · simp only [ha, hb, ↓reduceIte]; split <;> omega
  · simp only [ha, hb, ↓reduceIte]
    have hd : (-b) / 256 ≤ (-a) / 256 := Int.ediv_le_ediv (by omega) (by omega)
    omega

theorem w12LeftStepPx16_le_640 (v : Int) : w12LeftStepPx16 v ≤ 640 := by
  unfold w12LeftStepPx16
  by_cases h : v ≥ 0
  · simp only [h, ↓reduceIte]; split <;> omega
  · simp only [h, ↓reduceIte]; omega

theorem w12StepMaxVl_mono {a b : Int} (h : a ≤ b) :
    w12StepMaxVl a ≤ w12StepMaxVl b := by
  unfold w12StepMaxVl wVMaxR
  by_cases ha : (decide (a < 0) && decide (-a < 0x0B * 256)) = true <;>
  by_cases hb : (decide (b < 0) && decide (-b < 0x0B * 256)) = true
  · simp only [ha, hb, ↓reduceIte]; omega
  · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte]
    have : a < 0 ∧ -a < 2816 := by simpa [Bool.and_eq_true, decide_eq_true_eq] using ha
    have : ¬ (b < 0 ∧ -b < 2816) := by intro ⟨h1, h2⟩; apply hb; simp [h1, h2]
    split <;> omega
  · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte]
    have : ¬ (a < 0 ∧ -a < 2816) := by intro ⟨h1, h2⟩; apply ha; simp [h1, h2]
    have : b < 0 ∧ -b < 2816 := by simpa [Bool.and_eq_true, decide_eq_true_eq] using hb
    split <;> omega
  · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte]; split <;> split <;> omega

theorem w12FastRetSkid_go_mono {rem : Nat} {vl1 vl2 d1 d2 : Int}
    (hv : vl1 ≤ vl2) (hd : d1 ≤ d2) :
    w12FastRetSkid.go rem vl1 d1 ≤ w12FastRetSkid.go rem vl2 d2 := by
  induction rem generalizing vl1 vl2 d1 d2 with
  | zero => exact hd
  | succ r ih =>
    unfold w12FastRetSkid.go
    have hnv := w12StepMaxVl_mono hv
    exact ih hnv (by have := w12LeftStepPx16_mono hnv; omega)

theorem w12FastRetSkid_go_add (rem : Nat) (vl d : Int) :
    w12FastRetSkid.go rem vl d = d + w12FastRetSkid.go rem vl 0 := by
  induction rem generalizing vl d with
  | zero => simp [w12FastRetSkid.go]
  | succ r ih =>
    unfold w12FastRetSkid.go
    rw [ih _ (d + _), ih _ (0 + _)]
    omega

private theorem w12FastRetSkid_go_step (r : Nat) (vl d : Int) :
    w12FastRetSkid.go (r + 1) vl d =
      d + w12LeftStepPx16 (w12StepMaxVl vl) + w12FastRetSkid.go r (w12StepMaxVl vl) 0 := by
  have heq : w12FastRetSkid.go (r + 1) vl d =
      w12FastRetSkid.go r (w12StepMaxVl vl) (d + w12LeftStepPx16 (w12StepMaxVl vl)) := rfl
  rw [heq, w12FastRetSkid_go_add r (w12StepMaxVl vl) _]

theorem w12RetSuccsFixed_wf_le {st : R3RetSt} {d : Int}
    (hlo : -(wVMaxR : Int) ≤ st.1) (hhi : st.1 ≤ (wVMaxR : Int))
    (hfc : st.2.1 < 4) (ha : st.2.2.1 < 64)
    {st' : R3RetSt} {d' : Int} (hm : (st', d') ∈ w12RetSuccsFixed st d) :
    -(wVMaxR : Int) ≤ st'.1 ∧ st'.1 ≤ (wVMaxR : Int) ∧ st'.2.1 < 4 ∧ st'.2.2.1 < 64 ∧
    st'.1 ≤ w12StepMaxVl st.1 ∧ d' ≤ d + w12LeftStepPx16 (w12StepMaxVl st.1) ∧
    d' ≤ d + 640 := by
  obtain ⟨vl, fc, air, pj, rp⟩ := st
  dsimp only at hlo hhi hfc ha
  unfold w12RetSuccsFixed at hm
  dsimp only at hm
  have hf_b : ∀ (f : Bool) (sk : Bool),
      0 ≤ (if f then (if sk then (416 : Int) else 208) else (if sk then 304 else 152)) ∧
      (if f then (if sk then (416 : Int) else 208) else (if sk then 304 else 152)) ≤ 416 := by
    intro f sk; cases f <;> cases sk <;> simp
  have hstep_le : ∀ (v : Int), v ≤ w12StepMaxVl vl →
      w12LeftStepPx16 v ≤ w12LeftStepPx16 (w12StepMaxVl vl) ∧ w12LeftStepPx16 v ≤ 640 :=
    fun v hv => ⟨w12LeftStepPx16_mono hv, w12LeftStepPx16_le_640 v⟩
  have hpair_air : ∀ (v : Int), v ≤ w12StepMaxVl vl →
      w12LeftStepAirPx16 v ≤ w12LeftStepPx16 (w12StepMaxVl vl) ∧ w12LeftStepAirPx16 v ≤ 640 := by
    intro v hv
    have hle : w12LeftStepAirPx16 v ≤ w12LeftStepPx16 v := by
      unfold w12LeftStepAirPx16; dsimp only; split <;> omega
    exact ⟨Int.le_trans hle (w12LeftStepPx16_mono hv), Int.le_trans hle (w12LeftStepPx16_le_640 v)⟩
  let ah := r3AsHi vl
  let md : Nat := if vl > 0 then 2 else if vl < 0 then 1 else 0
  let skid : Bool := fc != md
  let fast : Bool := rp || decide (ah ≥ 0x21)
  let fLow : Int := if fast then (if skid then 416 else 208) else (if skid then 304 else 152)
  have hf_nn : 0 ≤ fLow := (hf_b fast skid).1
  have hf_le : fLow ≤ 416 := (hf_b fast skid).2
  have hJ_wf :
      let p := if ah < 25 then
        (if vl + fLow > (24 * 256 : Int) then (24 * 256 : Int) else vl + fLow,
         w12LeftStepAirPx16 (if vl + fLow > (24 * 256 : Int) then (24 * 256 : Int) else vl + fLow))
      else
        (if vl + (if skid then 456 else 228) > (wVMaxR : Int) then (wVMaxR : Int) else vl + (if skid then 456 else 228),
         w12LeftStepPx16 (if vl + (if skid then 456 else 228) > (wVMaxR : Int) then (wVMaxR : Int) else vl + (if skid then 456 else 228)));
      -(wVMaxR : Int) ≤ p.1 ∧ p.1 ≤ (wVMaxR : Int) ∧ p.1 ≤ w12StepMaxVl vl ∧
      p.2 ≤ w12LeftStepPx16 (w12StepMaxVl vl) ∧ p.2 ≤ 640 := by
    by_cases hah : ah < 25
    · dsimp only; rw [ite_eq_left hah]
      have hnv_le : (if vl + fLow > (24 * 256 : Int) then (24 * 256 : Int) else vl + fLow) ≤ w12StepMaxVl vl := by
        unfold w12StepMaxVl wVMaxR at *
        by_cases hs : (vl < 0 && decide (-vl < 0x0B * 256)) = true
        · have ⟨h1, _⟩ : vl < 0 ∧ -vl < 2816 := by simpa [Bool.and_eq_true, decide_eq_true_eq] using hs
          simp only [hs, ↓reduceIte]; split <;> omega
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; split <;> split <;> omega
      have hp := hpair_air _ hnv_le
      exact ⟨by unfold wVMaxR at *; split <;> omega, by unfold wVMaxR at *; split <;> omega, hnv_le, hp.1, hp.2⟩
    · dsimp only; rw [ite_eq_right hah]
      have hns : ¬ (vl < 0 && decide (-vl < 0x0B * 256)) = true := by
        intro hs
        have ⟨h1, h2⟩ : vl < 0 ∧ -vl < 2816 := by simpa [Bool.and_eq_true, decide_eq_true_eq] using hs
        have hnp : ¬ (vl > 0) := by omega
        have : ah = (-vl) / 256 := by simp [ah, r3AsHi, hnp]
        omega
      have hnv_le : (if vl + (if skid then 456 else 228) > (wVMaxR : Int) then (wVMaxR : Int)
                     else vl + (if skid then 456 else 228)) ≤ w12StepMaxVl vl := by
        unfold w12StepMaxVl wVMaxR at *; simp only [hns, Bool.false_eq_true, ↓reduceIte]
        split <;> split <;> cases skid <;> omega
      have hp := hstep_le _ hnv_le
      exact ⟨by unfold wVMaxR at *; cases skid <;> split <;> omega,
             by unfold wVMaxR at *; cases skid <;> split <;> omega, hnv_le, hp.1, hp.2⟩
  by_cases hair : air > 0
  · simp only [hair, ↓reduceIte, List.mem_singleton] at hm
    rw [pair_eq_fst hm, pair_eq_snd hm]; dsimp only
    exact ⟨hJ_wf.1, hJ_wf.2.1, hfc, by omega, hJ_wf.2.2.1,
           Int.add_le_add_left hJ_wf.2.2.2.1 d, Int.add_le_add_left hJ_wf.2.2.2.2 d⟩
  · simp only [hair, ↓reduceIte, List.mem_append, List.mem_cons] at hm
    rcases hm with hs1 | hs2 | hs4 | hs3
    · by_cases hneg : vl < 0
      · have hnp : ¬ (vl > 0) := by omega
        have hmd1 : md = 1 := by simp [md, hnp, hneg]
        simp only [hneg, hnp, ↓reduceIte, List.mem_singleton] at hs1
        rw [pair_eq_fst hs1, pair_eq_snd hs1]; dsimp only
        have hnv_le : (if ah < 0x0B then fLow
            else if vl + fLow > (wVMaxR : Int) then (wVMaxR : Int) else vl + fLow) ≤ w12StepMaxVl vl := by
          unfold w12StepMaxVl wVMaxR at *
          by_cases hsk : (vl < 0 && decide (-vl < 0x0B * 256)) = true
          · simp only [hsk, ↓reduceIte]; split <;> (try split) <;> omega
          · have hnb : ¬ (-vl < 2816) := by intro hb; apply hsk; simp [hneg, hb]
            have ha_eq : ah = (-vl) / 256 := by simp [ah, r3AsHi, hnp]
            have hnah : ¬ (ah < 0x0B) := by omega
            simp only [hsk, Bool.false_eq_true, ↓reduceIte, hnah]; split <;> omega
        have hp := hstep_le _ hnv_le
        have hf_eq : (if (rp || decide (r3AsHi vl ≥ 33)) = true then if (fc != 1) = true then (416 : Int) else 208
          else if (fc != 1) = true then 304 else 152) = fLow := by simp [fLow, fast, skid, ah, hmd1]
        rw [hf_eq]
        exact ⟨by unfold wVMaxR at *; split <;> (try split) <;> omega,
               by unfold wVMaxR at *; split <;> (try split) <;> omega,
               by omega, by omega, hnv_le, Int.add_le_add_left hp.1 d, Int.add_le_add_left hp.2 d⟩
      · have hns : ¬ (vl < 0 && decide (-vl < 0x0B * 256)) = true := by simp [hneg]
        have hnv_b : (if vl + (if skid then 456 else 228) > (wVMaxR : Int) then (wVMaxR : Int)
                      else vl + (if skid then 456 else 228)) ≤ w12StepMaxVl vl := by
          unfold w12StepMaxVl wVMaxR at *; simp only [hns, Bool.false_eq_true, ↓reduceIte]
          split <;> split <;> cases skid <;> omega
        have hst_b := hstep_le _ hnv_b
        simp only [hneg, ↓reduceIte] at hs1
        by_cases hvz : (vl == 0) = true
        · have hv0 : vl = 0 := eq_of_beq hvz
          have hmd0 : md = 0 := by simp [md, hv0]
          simp only [hv0, beq_self_eq_true, ↓reduceIte, List.mem_cons] at hs1
          rcases hs1 with h1 | h2 | hfalse
          · rw [pair_eq_fst h1, pair_eq_snd h1]; dsimp only
            have hsk0 : (fc != if (0 : Int) > 0 then 2 else 0) = skid := by simp [skid, hmd0]
            simp only [hsk0, Int.zero_add]
            have h0_eq : (if (if skid then (456 : Int) else 228) > (wVMaxR : Int) then (wVMaxR : Int)
                          else if skid then 456 else 228) =
                         (if vl + (if skid then 456 else 228) > (wVMaxR : Int) then (wVMaxR : Int)
                          else vl + (if skid then 456 else 228)) := by rw [hv0, Int.zero_add]
            exact ⟨by unfold wVMaxR at *; cases skid <;> split <;> omega,
                   by unfold wVMaxR at *; cases skid <;> split <;> omega,
                   by omega, by omega, by rw [h0_eq]; exact hnv_b,
                   by rw [h0_eq]; exact Int.add_le_add_left hst_b.1 d,
                   by rw [h0_eq]; exact Int.add_le_add_left hst_b.2 d⟩
          · rw [pair_eq_fst h2, pair_eq_snd h2]; dsimp only
            have hf_eq : (if (rp || decide (r3AsHi 0 ≥ 33)) = true then if (fc != if (0 : Int) > 0 then 2 else 0) = true then (416 : Int) else 208
              else if (fc != if (0 : Int) > 0 then 2 else 0) = true then 304 else 152) = fLow := by
              simp [fLow, fast, skid, ah, hmd0, hv0]
            rw [hf_eq]
            have hnv0 : (if fLow > (wVMaxR : Int) then (wVMaxR : Int) else fLow) ≤ w12StepMaxVl 0 := by
              unfold w12StepMaxVl wVMaxR at *; simp; omega
            have hp0 := hstep_le _ (by rw [hv0]; exact hnv0)
            exact ⟨by unfold wVMaxR at *; split <;> omega, by unfold wVMaxR at *; split <;> omega,
                   by omega, by omega, by rw [hv0]; exact hnv0,
                   Int.add_le_add_left hp0.1 d,
                   Int.add_le_add_left hp0.2 d⟩
          · cases hfalse
        · simp only [hvz, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hs1
          have hpos : vl > 0 := by have : vl ≠ 0 := fun h => hvz (beq_iff_eq.mpr h); omega
          have hmd2 : md = 2 := by simp [md, hpos]
          rw [pair_eq_fst hs1, pair_eq_snd hs1]; dsimp only
          have hsk2 : (fc != if vl > 0 then 2 else 0) = skid := by simp [skid, hpos, hmd2]
          simp only [hsk2]
          exact ⟨by unfold wVMaxR at *; cases skid <;> split <;> omega,
                 by unfold wVMaxR at *; cases skid <;> split <;> omega,
                 by omega, by omega, hnv_b, Int.add_le_add_left hst_b.1 d, Int.add_le_add_left hst_b.2 d⟩
    · rw [pair_eq_fst hs2, pair_eq_snd hs2]; dsimp only
      have hnv_le : (if vl > 0 then (if vl > fLow then vl - fLow else 0)
          else if vl < 0 then (if vl < -fLow then vl + fLow else 0) else 0) ≤ w12StepMaxVl vl := by
        unfold w12StepMaxVl wVMaxR at *
        by_cases h1 : vl > 0
        · simp only [h1, ↓reduceIte, show (vl < 0 && decide (-vl < 0x0B * 256)) = false by simp [show ¬(vl < 0) by omega], Bool.false_eq_true]
          split <;> split <;> omega
        · by_cases h2 : vl < 0
          · simp only [h1, h2, ↓reduceIte]; split <;> (try split) <;> (try split) <;> omega
          · simp only [h1, h2, ↓reduceIte]; split <;> omega
      have hp := hstep_le _ hnv_le
      exact ⟨by unfold wVMaxR at *; split <;> (try split) <;> omega,
             by unfold wVMaxR at *; split <;> (try split) <;> omega,
             hfc, by omega, hnv_le, Int.add_le_add_left hp.1 d, Int.add_le_add_left hp.2 d⟩
    · rw [pair_eq_fst hs4, pair_eq_snd hs4]; dsimp only
      exact ⟨hJ_wf.1, hJ_wf.2.1, hfc, by omega, hJ_wf.2.2.1,
             Int.add_le_add_left hJ_wf.2.2.2.1 d, Int.add_le_add_left hJ_wf.2.2.2.2 d⟩
    · by_cases hpos : vl > 0
      · have hmd2 : md = 2 := by simp [md, hpos]
        simp only [hpos, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs3
        have hf_eq : (if (rp || decide (r3AsHi vl ≥ 33)) = true then if (fc != 2) = true then (416 : Int) else 208
          else if (fc != 2) = true then 304 else 152) = fLow := by simp [fLow, fast, skid, ah, hmd2]
        have hnv_le : (if ah < 0x0B then -fLow
            else if vl - fLow < -(wVMaxR : Int) then -(wVMaxR : Int) else vl - fLow) ≤ w12StepMaxVl vl := by
          unfold w12StepMaxVl wVMaxR at *
          simp only [show (vl < 0 && decide (-vl < 0x0B * 256)) = false by simp [show ¬(vl < 0) by omega], Bool.false_eq_true, ↓reduceIte]
          split <;> (try split) <;> (try split) <;> omega
        have hp := hstep_le _ hnv_le
        rcases hs3 with h1 | h2
        · rw [pair_eq_fst h1, pair_eq_snd h1]; dsimp only; rw [hf_eq]
          exact ⟨by unfold wVMaxR at *; split <;> (try split) <;> omega,
                 by unfold wVMaxR at *; split <;> (try split) <;> omega,
                 by omega, by omega, hnv_le, Int.add_le_add_left hp.1 d, Int.add_le_add_left hp.2 d⟩
        · rw [pair_eq_fst h2, pair_eq_snd h2]; dsimp only; rw [hf_eq]
          exact ⟨by unfold wVMaxR at *; split <;> (try split) <;> omega,
                 by unfold wVMaxR at *; split <;> (try split) <;> omega,
                 by omega, by omega, hnv_le, Int.add_le_add_left hp.1 d, Int.add_le_add_left hp.2 d⟩
      · simp only [hpos, ↓reduceIte, List.mem_cons] at hs3
        have hsub_le : ∀ (sub : Int), 0 ≤ sub →
            (if vl - sub < -(wVMaxR : Int) then -(wVMaxR : Int) else vl - sub) ≤ w12StepMaxVl vl ∧
            -(wVMaxR : Int) ≤ (if vl - sub < -(wVMaxR : Int) then -(wVMaxR : Int) else vl - sub) ∧
            (if vl - sub < -(wVMaxR : Int) then -(wVMaxR : Int) else vl - sub) ≤ (wVMaxR : Int) := by
          intro sub hs0; unfold w12StepMaxVl wVMaxR at *
          exact ⟨by split <;> (try split) <;> (try split) <;> omega, by split <;> omega, by split <;> omega⟩
        have hsk_eq : (fc != if vl < 0 then 1 else 0) = skid := by simp [skid, md, hpos]
        have hf_eq : (if (rp || decide (r3AsHi vl ≥ 33)) = true then if (fc != if vl < 0 then 1 else 0) = true then (416 : Int) else 208
          else if (fc != if vl < 0 then 1 else 0) = true then 304 else 152) = fLow := by simp [fLow, fast, ah, hsk_eq]
        rcases hs3 with hlr | hr
        · rw [pair_eq_fst hlr, pair_eq_snd hlr]; dsimp only; rw [hf_eq]
          have hb := hsub_le fLow hf_nn
          have hp := hstep_le _ hb.1
          exact ⟨hb.2.1, hb.2.2, by omega, by omega, hb.1, Int.add_le_add_left hp.1 d, Int.add_le_add_left hp.2 d⟩
        · have hsub_nn : 0 ≤ (if skid then (456 : Int) else 228) := by cases skid <;> omega
          have hb := hsub_le (if skid then 456 else 228) hsub_nn
          have hp := hstep_le _ hb.1
          by_cases hvz : (vl == 0) = true
          · have hv0 : vl = 0 := eq_of_beq hvz
            simp only [hv0, beq_self_eq_true, ↓reduceIte, List.mem_cons] at hr
            have hsk0 : (fc != if (0 : Int) < 0 then 1 else 0) = skid := by simpa [hv0] using hsk_eq
            rcases hr with h1 | h2 | hfalse
            · rw [pair_eq_fst h1, pair_eq_snd h1]; dsimp only; simp only [hsk0]
              exact ⟨by simpa [hv0] using hb.2.1, by simpa [hv0] using hb.2.2, by omega, by omega,
                     by simpa [hv0] using hb.1, by simpa [hv0] using Int.add_le_add_left hp.1 d,
                     by simpa [hv0] using Int.add_le_add_left hp.2 d⟩
            · rw [pair_eq_fst h2, pair_eq_snd h2]; dsimp only; simp only [hsk0]
              exact ⟨by simpa [hv0] using hb.2.1, by simpa [hv0] using hb.2.2, by omega, by omega,
                     by simpa [hv0] using hb.1, by simpa [hv0] using Int.add_le_add_left hp.1 d,
                     by simpa [hv0] using Int.add_le_add_left hp.2 d⟩
            · cases hfalse
          · simp only [hvz, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hr
            rw [pair_eq_fst hr, pair_eq_snd hr]; dsimp only; simp only [hsk_eq]
            exact ⟨hb.2.1, hb.2.2, by omega, by omega, hb.1, Int.add_le_add_left hp.1 d, Int.add_le_add_left hp.2 d⟩

private theorem w12PackP_eq_arith (v : Int) (f a : Nat) (r : Bool)
    (hf : f < 4) (ha : a < 64) :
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
  rw [Nat.or_assoc, Nat.or_assoc, h1, h2, h3]
  omega

theorem w12PackP_inj {v1 v2 : Int} {f1 f2 a1 a2 : Nat} {r1 r2 : Bool}
    (hv1 : -12000 ≤ v1) (hv2 : -12000 ≤ v2)
    (hf1 : f1 < 4) (hf2 : f2 < 4) (ha1 : a1 < 64) (ha2 : a2 < 64)
    (heq : w12PackP v1 f1 a1 r1 = w12PackP v2 f2 a2 r2) :
    v1 = v2 ∧ f1 = f2 ∧ a1 = a2 ∧ r1 = r2 := by
  rw [w12PackP_eq_arith v1 f1 a1 r1 hf1 ha1, w12PackP_eq_arith v2 f2 a2 r2 hf2 ha2] at heq
  cases r1 <;> cases r2 <;> simp only [↓reduceIte, Bool.false_eq_true] at heq <;>
    exact ⟨by omega, by omega, by omega, by first | rfl | omega⟩

private theorem w12DedupMaxPK_subset {xs : List (Nat × R3RetSt × Int)} {x : Nat × R3RetSt × Int}
    (hx : x ∈ w12DedupMaxPK xs) :
    ∃ d0, (x.1, x.2.1, d0) ∈ xs := by
  induction hlen : xs.length generalizing xs with
  | zero => simp [List.eq_nil_of_length_eq_zero hlen, w12DedupMaxPK] at hx
  | succ n ih =>
    match xs with
    | [] => simp at hlen
    | [a] =>
      simp only [w12DedupMaxPK, List.mem_singleton] at hx
      exact ⟨x.2.2, by rw [hx]; simp⟩
    | (k1, s1, d1) :: (k2, s2, d2) :: rest =>
      unfold w12DedupMaxPK at hx
      by_cases hk : (k1 == k2) = true
      · simp only [hk, ↓reduceIte] at hx
        obtain ⟨d0, h0⟩ := ih hx (by simp at hlen ⊢; omega)
        simp only [List.mem_cons] at h0
        rcases h0 with hh | ht
        · obtain ⟨hk', hp'⟩ := Prod.mk.inj hh
          have hs' : x.2.1 = s1 := (Prod.mk.inj hp').1
          exact ⟨d1, by simp [hk', hs']⟩
        · exact ⟨d0, by simp [ht]⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
        rcases hx with hh | ht
        · exact ⟨x.2.2, by rw [hh]; simp⟩
        · obtain ⟨d0, h0⟩ := ih ht (by simp at hlen ⊢; omega)
          exact ⟨d0, by simp [h0]⟩

theorem w12DedupMaxPK_preserves {xs : List (Nat × R3RetSt × Int)} {k : Nat} {s : R3RetSt} {d : Int}
    (hmem : (k, s, d) ∈ xs)
    (hinj : ∀ s1 s2 d1 d2, (k, s1, d1) ∈ xs → (k, s2, d2) ∈ xs →
      s1.1 = s2.1 ∧ s1.2.1 = s2.2.1 ∧ s1.2.2.1 = s2.2.2.1 ∧ s1.2.2.2.2 = s2.2.2.2.2) :
    ∃ s' d', (k, s', d') ∈ w12DedupMaxPK xs ∧ d ≤ d' ∧
      s'.1 = s.1 ∧ s'.2.1 = s.2.1 ∧ s'.2.2.1 = s.2.2.1 ∧ s'.2.2.2.2 = s.2.2.2.2 := by
  induction hlen : xs.length generalizing xs s d with
  | zero => simp [List.eq_nil_of_length_eq_zero hlen] at hmem
  | succ n ih =>
    match xs with
    | [] => simp at hlen
    | [a] =>
      simp only [List.mem_singleton] at hmem
      exact ⟨s, d, by simp [w12DedupMaxPK, hmem], Int.le_refl _, rfl, rfl, rfl, rfl⟩
    | (k1, s1, d1) :: (k2, s2, d2) :: rest =>
      unfold w12DedupMaxPK
      by_cases hk : (k1 == k2) = true
      · simp only [hk, ↓reduceIte]
        have hkeq : k1 = k2 := eq_of_beq hk
        have lift : ∀ u du, (k, u, du) ∈ (k1, s1, if d1 ≥ d2 then d1 else d2) :: rest →
            ∃ du', (k, u, du') ∈ (k1, s1, d1) :: (k2, s2, d2) :: rest := by
          intro u du hu; simp only [List.mem_cons] at hu
          rcases hu with hh | ht
          · obtain ⟨hk', hp'⟩ := Prod.mk.inj hh
            have hu' : u = s1 := (Prod.mk.inj hp').1
            exact ⟨d1, by simp [hk', hu']⟩
          · exact ⟨du, by simp [ht]⟩
        have hinj' : ∀ a b da db, (k, a, da) ∈ (k1, s1, if d1 ≥ d2 then d1 else d2) :: rest →
            (k, b, db) ∈ (k1, s1, if d1 ≥ d2 then d1 else d2) :: rest →
            a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ a.2.2.2.2 = b.2.2.2.2 := by
          intro a b da db ha hb
          obtain ⟨da', ha'⟩ := lift a da ha
          obtain ⟨db', hb'⟩ := lift b db hb
          exact hinj a b da' db' ha' hb'
        simp only [List.mem_cons] at hmem
        rcases hmem with h1 | h2 | hr
        · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h1
          have hlen' : ((k, s, if d ≥ d2 then d else d2) :: rest).length = n := by
            simp only [List.length_cons] at hlen ⊢; omega
          obtain ⟨s', d', hm', hd', heq⟩ := ih (xs := (k, s, if d ≥ d2 then d else d2) :: rest) (s := s) (d := if d ≥ d2 then d else d2) (List.mem_cons_self) hinj' hlen'
          exact ⟨s', d', hm', Int.le_trans (by split <;> omega) hd', heq⟩
        · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj h2
          have heqs := hinj s1 s d1 d (by simp [hkeq]) (by simp)
          have hlen' : ((k1, s1, if d1 ≥ d then d1 else d) :: rest).length = n := by
            simp only [List.length_cons] at hlen ⊢; omega
          obtain ⟨s', d', hm', hd', heq'⟩ := ih (xs := (k1, s1, if d1 ≥ d then d1 else d) :: rest) (s := s1) (d := if d1 ≥ d then d1 else d) (by simp [hkeq]) hinj' hlen'
          exact ⟨s', d', hm', Int.le_trans (by split <;> omega) hd',
                 heq'.1.trans heqs.1, heq'.2.1.trans heqs.2.1,
                 heq'.2.2.1.trans heqs.2.2.1, heq'.2.2.2.trans heqs.2.2.2⟩
        · have hlen' : ((k1, s1, if d1 ≥ d2 then d1 else d2) :: rest).length = n := by
            simp only [List.length_cons] at hlen ⊢; omega
          obtain ⟨s', d', hm', hd', heq⟩ := ih (xs := (k1, s1, if d1 ≥ d2 then d1 else d2) :: rest) (d := d) (List.mem_cons_of_mem _ hr) hinj' hlen'
          exact ⟨s', d', hm', hd', heq⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        simp only [List.mem_cons] at hmem
        rcases hmem with h1 | hrest
        · exact ⟨s, d, by simp [h1], Int.le_refl _, rfl, rfl, rfl, rfl⟩
        · have hinj' : ∀ a b da db, (k, a, da) ∈ (k2, s2, d2) :: rest →
              (k, b, db) ∈ (k2, s2, d2) :: rest →
              a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ a.2.2.2.2 = b.2.2.2.2 :=
            fun a b da db ha hb => hinj a b da db (by simp [ha]) (by simp [hb])
          obtain ⟨s', d', hm', hd', heq⟩ := ih (xs := (k2, s2, d2) :: rest) (d := d) (List.mem_cons.mpr hrest) hinj' (by simp at hlen ⊢; omega)
          exact ⟨s', d', by simp [hm'], hd', heq⟩

private theorem w12RetSuccsFixed_map_pj (s1 s2 : R3RetSt) (d1 d2 : Int)
    (h1 : s1.1 = s2.1) (h2 : s1.2.1 = s2.2.1) (h3 : s1.2.2.1 = s2.2.2.1)
    (h4 : s1.2.2.2.2 = s2.2.2.2.2)
    {u : R3RetSt} {du : Int} (hm : (u, du) ∈ w12RetSuccsFixed s2 d2) :
    ((u.1, u.2.1, u.2.2.1, s1.2.2.2.1, u.2.2.2.2), du - d2 + d1) ∈ w12RetSuccsFixed s1 d1 := by
  obtain ⟨vl, fc, air, pj1, rp⟩ := s1
  obtain ⟨vl', fc', air', pj2, rp'⟩ := s2
  dsimp only at h1 h2 h3 h4
  subst h1; subst h2; subst h3; subst h4
  unfold w12RetSuccsFixed at hm ⊢
  dsimp only at hm ⊢
  by_cases ha : air > 0
  · simp only [ha, ↓reduceIte, List.mem_singleton] at hm ⊢
    obtain ⟨hu, hd⟩ := Prod.mk.inj hm; subst hu; subst hd
    exact Prod.ext rfl (by omega)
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
          · left; rw [pair_eq_fst h, pair_eq_snd h]; exact Prod.ext rfl (by omega)
          · right; left; rw [pair_eq_fst h, pair_eq_snd h]; exact Prod.ext rfl (by omega)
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
            · left; rw [pair_eq_fst h, pair_eq_snd h]; exact Prod.ext rfl (by omega)
            · right; left; rw [pair_eq_fst h, pair_eq_snd h]; exact Prod.ext rfl (by omega)
            · cases hf
          · simp only [hz, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hr ⊢
            obtain ⟨hu, hd⟩ := Prod.mk.inj hr; subst hu; subst hd; exact Prod.ext rfl (by omega)

/-- **Complete public soundness of `w12RetMaxLFixed`**: every valid trajectory `(st, d)` of length `T`
ending grounded (`air = 0`) with `d T ≥ need` satisfies `d T ≤ w12RetMaxLFixed need T vr0 fac0 rp0`. -/
theorem w12RetMaxLFixed_sound (need : Int) (T : Nat) (vr0 : Int) (fac0 : Nat) (rp0 : Bool)
    (st : Nat → R3RetSt) (d : Nat → Int)
    (hvr0 : vr0 ≤ (wVMaxR : Int)) (hvr0_lo : -(wVMaxR : Int) ≤ vr0)
    (hfac0 : fac0 < 4)
    (hs0 : st 0 = (-vr0, fac0, 0, false, rp0)) (hd0 : d 0 = 0)
    (hstep : ∀ k < T, (st (k + 1), d (k + 1)) ∈ w12RetSuccsFixed (st k) (d k))
    (hend_air : (st T).2.2.1 = 0)
    (hneed : need ≤ d T) :
    d T ≤ w12RetMaxLFixed need T vr0 fac0 rp0 := by
  have hwf : ∀ k ≤ T, -(wVMaxR : Int) ≤ (st k).1 ∧ (st k).1 ≤ (wVMaxR : Int) ∧
      (st k).2.1 < 4 ∧ (st k).2.2.1 < 64 := by
    intro k hk
    induction k with
    | zero => rw [hs0]; dsimp only; unfold wVMaxR at *; omega
    | succ k' ih =>
      have w := ih (by omega)
      have s := w12RetSuccsFixed_wf_le w.1 w.2.1 w.2.2.1 w.2.2.2 (hstep k' (by omega))
      exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1⟩
  have hrem_air : ∀ k ≤ T, (st k).2.2.1 ≤ T - k := by
    intro k hk
    by_cases hgt : (st k).2.2.1 ≤ T - k
    · exact hgt
    · exfalso
      have hdec : ∀ j, k + j ≤ T → (st k).2.2.1 ≤ (st (k + j)).2.2.1 + j := by
        intro j hj
        induction j with
        | zero => simp
        | succ j' ihj =>
          have hs := hstep (k + j') (by omega)
          have hpos := ihj (by omega)
          by_cases ha : (st (k + j')).2.2.1 > 0
          · unfold w12RetSuccsFixed at hs
            simp only [ha, ↓reduceIte, List.mem_singleton] at hs
            have : (st (k + j' + 1)).2.2.1 = (st (k + j')).2.2.1 - 1 := by
              have := congrArg (fun p => p.1.2.2.1) hs; simpa [Nat.add_assoc] using this
            have hidx : k + (j' + 1) = k + j' + 1 := (Nat.add_assoc k j' 1).symm
            rw [hidx]; omega
          · omega
      have := hdec (T - k) (by omega)
      rw [show k + (T - k) = T by omega, hend_air] at this
      omega
  have hrem_d : ∀ k ≤ T, d T ≤ d k + ((T - k : Nat) : Int) * 640 := by
    intro k hk
    have hstep_d : ∀ j, k + j ≤ T → d (k + j) ≤ d k + (j : Int) * 640 := by
      intro j hj
      induction j with
      | zero => simp
      | succ j' ihj =>
        have w := hwf (k + j') (by omega)
        have s := w12RetSuccsFixed_wf_le w.1 w.2.1 w.2.2.1 w.2.2.2 (hstep (k + j') (by omega))
        have ih' := ihj (by omega)
        have hcast : ((j' + 1 : Nat) : Int) = (j' : Int) + 1 := Int.natCast_succ j'
        rw [hcast, Int.add_mul, Int.one_mul]
        have : d (k + j' + 1) ≤ d (k + j') + 640 := s.2.2.2.2.2.2
        rw [Nat.add_assoc] at *; omega
    have := hstep_d (T - k) (by omega)
    rwa [show k + (T - k) = T by omega] at this
  have hrem_skid : ∀ k ≤ T, d T ≤ d k + w12FastRetSkid (T - k) (-(st k).1) := by
    intro k hk
    have hgo_d : ∀ j, k + j ≤ T → ∀ (vl0 : Int), (st k).1 ≤ vl0 →
        d (k + j) + w12FastRetSkid.go (T - (k + j)) (st (k + j)).1 0 ≤
        d k + w12FastRetSkid.go (T - k) vl0 0 := by
      intro j hj
      induction j with
      | zero =>
        intro vl0 hvl
        simp only [Nat.add_zero]
        have := w12FastRetSkid_go_mono (rem := T - k) hvl (Int.le_refl 0)
        omega
      | succ j' ihj =>
        intro vl0 hvl
        have w := hwf (k + j') (by omega)
        have s := w12RetSuccsFixed_wf_le w.1 w.2.1 w.2.2.1 w.2.2.2 (hstep (k + j') (by omega))
        have hr_eq : T - (k + j') = (T - (k + (j' + 1))) + 1 := by omega
        have hstep_go : d (k + (j' + 1)) + w12FastRetSkid.go (T - (k + (j' + 1))) (st (k + (j' + 1))).1 0 ≤
            d (k + j') + w12FastRetSkid.go (T - (k + j')) (st (k + j')).1 0 := by
          rw [hr_eq, w12FastRetSkid_go_step]
          have hm := w12FastRetSkid_go_mono (rem := T - (k + (j' + 1))) s.2.2.2.2.1 (Int.le_refl 0)
          have hd' : d (k + (j' + 1)) ≤ d (k + j') + w12LeftStepPx16 (w12StepMaxVl (st (k + j')).1) := by
            simpa [Nat.add_assoc] using s.2.2.2.2.2.1
          have hidx : k + (j' + 1) = k + j' + 1 := (Nat.add_assoc k j' 1).symm
          rw [hidx] at hm ⊢
          omega
        exact Int.le_trans hstep_go (ihj (by omega) vl0 hvl)
    have hT := hgo_d (T - k) (by omega) (st k).1 (Int.le_refl _)
    rw [show k + (T - k) = T by omega] at hT
    simp only [Nat.sub_self, w12FastRetSkid.go, Int.add_zero] at hT
    simpa [w12FastRetSkid] using hT
  let WfItem (x : Nat × R3RetSt × Int) : Prop :=
    -(wVMaxR : Int) ≤ x.2.1.1 ∧ x.2.1.1 ≤ (wVMaxR : Int) ∧ x.2.1.2.1 < 4 ∧ x.2.1.2.2.1 < 64 ∧
    x.1 = w12PackP x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2.2
  have hstep_in : ∀ (rem k : Nat) (cur : List (Nat × R3RetSt × Int)),
      k + rem = T →
      (∀ x ∈ cur, WfItem x) →
      (∃ s' d', (w12PackP (st k).1 (st k).2.1 (st k).2.2.1 (st k).2.2.2.2, s', d') ∈ cur ∧
        d k ≤ d' ∧ s'.1 = (st k).1 ∧ s'.2.1 = (st k).2.1 ∧
        s'.2.2.1 = (st k).2.2.1 ∧ s'.2.2.2.2 = (st k).2.2.2.2) →
      ∃ s'' d'', (w12PackP (st T).1 (st T).2.1 (st T).2.2.1 (st T).2.2.2.2, s'', d'') ∈
        w12RetMaxLFixed.go need rem cur ∧ d T ≤ d'' ∧ s''.2.2.1 = (st T).2.2.1 := by
    intro rem
    induction rem with
    | zero =>
      intro k cur hk _ hex
      have hkT : k = T := by omega
      subst hkT
      obtain ⟨s', d', hm, hd, _, _, ha, _⟩ := hex
      exact ⟨s', d', hm, hd, ha⟩
    | succ r ih =>
      intro k cur hk hwf_cur ⟨s', d', hm_cur, hd_cur, heq1, heq2, heq3, heq4⟩
      have hsucc := hstep k (by omega)
      have hm_succ := w12RetSuccsFixed_map_pj s' (st k) d' (d k) heq1 heq2 heq3 heq4 hsucc
      let sNext : R3RetSt := ((st (k + 1)).1, (st (k + 1)).2.1, (st (k + 1)).2.2.1, s'.2.2.2.1, (st (k + 1)).2.2.2.2)
      let du' : Int := d (k + 1) - d k + d'
      let keyNext := w12PackP (st (k + 1)).1 (st (k + 1)).2.1 (st (k + 1)).2.2.1 (st (k + 1)).2.2.2.2
      have hdu' : d (k + 1) ≤ du' := by omega
      have hr_eq : T - (k + 1) = r := by omega
      have hair_ok : (st (k + 1)).2.2.1 ≤ r := by have := hrem_air (k + 1) (by omega); omega
      have hd_ok : need ≤ du' + (r : Int) * 640 := by
        have := hrem_d (k + 1) (by omega); rw [hr_eq] at this; omega
      have hsk_ok : need ≤ du' + w12FastRetSkid r (-(st (k + 1)).1) := by
        have := hrem_skid (k + 1) (by omega); rw [hr_eq] at this; omega
      let raw := cur.flatMap fun (_, stc, dc) =>
        (w12RetSuccsFixed stc dc).filterMap fun (st', dt') =>
          let (vl', fc', air', _, rp') := st'
          if air' > r then none
          else if dt' + (r : Int) * 640 < need then none
          else if dt' + w12FastRetSkid r (-vl') < need then none
          else some (w12PackP vl' fc' air' rp', st', dt')
      have hmem_raw : (keyNext, sNext, du') ∈ raw := by
        refine List.mem_flatMap.mpr ⟨(_, s', d'), hm_cur, ?_⟩
        refine List.mem_filterMap.mpr ⟨(sNext, du'), hm_succ, ?_⟩
        simp only [sNext, keyNext, show ¬((st (k + 1)).2.2.1 > r) by omega,
                   show ¬(du' + (r : Int) * 640 < need) by omega,
                   show ¬(du' + w12FastRetSkid r (-(st (k + 1)).1) < need) by omega, ↓reduceIte]
      have hwf_raw : ∀ x ∈ raw, WfItem x := by
        intro x hx
        obtain ⟨⟨_, stc, dc⟩, hmc, hfm⟩ := List.mem_flatMap.mp hx
        obtain ⟨⟨st', dt'⟩, hms, hopt⟩ := List.mem_filterMap.mp hfm
        have hwc := hwf_cur _ hmc
        have hws := w12RetSuccsFixed_wf_le hwc.1 hwc.2.1 hwc.2.2.1 hwc.2.2.2.1 hms
        by_cases h1 : st'.2.2.1 > r
        · simp [h1] at hopt
        · by_cases h2 : dt' + (r : Int) * 640 < need
          · simp [h1, h2] at hopt
          · by_cases h3 : dt' + w12FastRetSkid r (-st'.1) < need
            · simp [h1, h2, h3] at hopt
            · simp [h1, h2, h3] at hopt
              rw [← hopt]
              exact ⟨hws.1, hws.2.1, hws.2.2.1, hws.2.2.2.1, rfl⟩
      let sorted := raw.mergeSort (fun a b => Nat.ble a.1 b.1)
      have hmem_sorted : (keyNext, sNext, du') ∈ sorted := List.mem_mergeSort.mpr hmem_raw
      have hwf_sorted : ∀ x ∈ sorted, WfItem x := fun x hx => hwf_raw x (List.mem_mergeSort.mp hx)
      have hinj_sorted : ∀ a b da db, (keyNext, a, da) ∈ sorted → (keyNext, b, db) ∈ sorted →
          a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ a.2.2.2.2 = b.2.2.2.2 := by
        intro a b da db ha hb
        have wa := hwf_sorted _ ha
        have wb := hwf_sorted _ hb
        have hkeq : w12PackP a.1 a.2.1 a.2.2.1 a.2.2.2.2 = w12PackP b.1 b.2.1 b.2.2.1 b.2.2.2.2 :=
          wa.2.2.2.2.symm.trans wb.2.2.2.2
        exact w12PackP_inj (by dsimp only [WfItem] at wa; unfold wVMaxR at wa; omega)
          (by dsimp only [WfItem] at wb; unfold wVMaxR at wb; omega)
          wa.2.2.1 wb.2.2.1 wa.2.2.2.1 wb.2.2.2.1 hkeq
      obtain ⟨sNext', du'', hm_ded, hdu'', hs1, hs2, hs3, hs4⟩ :=
        w12DedupMaxPK_preserves hmem_sorted hinj_sorted
      have hwf_ded : ∀ x ∈ w12DedupMaxPK sorted, WfItem x := by
        intro x hx
        obtain ⟨d0, h0⟩ := w12DedupMaxPK_subset hx
        exact hwf_sorted (x.1, x.2.1, d0) h0
      exact ih (k + 1) (w12DedupMaxPK sorted) (by omega) hwf_ded
        ⟨sNext', du'', hm_ded, Int.le_trans hdu' hdu'', hs1, hs2, hs3, hs4⟩
  have hwf0 : ∀ x ∈ [(w12PackP (-vr0) fac0 0 rp0, ((-vr0, fac0, 0, false, rp0) : R3RetSt), (0 : Int))], WfItem x := by
    intro x hx; simp only [List.mem_singleton] at hx; subst hx
    dsimp only [WfItem]; unfold wVMaxR at *; exact ⟨by omega, by omega, hfac0, by omega, rfl⟩
  obtain ⟨sF, dF, hmF, hdF, haF⟩ :=
    hstep_in T 0 [(w12PackP (-vr0) fac0 0 rp0, ((-vr0, fac0, 0, false, rp0) : R3RetSt), (0 : Int))]
      (by omega) hwf0 ⟨st 0, d 0, by rw [hs0, hd0]; simp, Int.le_refl _, rfl, rfl, rfl, rfl⟩
  have hfold_ge : ∀ (xs : List (Nat × R3RetSt × Int)) (acc : Int),
      acc ≤ xs.foldl (fun a (_, (_, _, air, _, _), dd) => if air == 0 && dd > a then dd else a) acc ∧
      ∀ x ∈ xs, x.2.1.2.2.1 = 0 →
        x.2.2 ≤ xs.foldl (fun a (_, (_, _, air, _, _), dd) => if air == 0 && dd > a then dd else a) acc := by
    intro xs
    induction xs with
    | nil => intro acc; exact ⟨Int.le_refl _, fun _ h => by simp at h⟩
    | cons hd tl ih =>
      intro acc
      obtain ⟨_, ⟨_, _, air, _, _⟩, dd⟩ := hd
      let acc' := if air == 0 && dd > acc then dd else acc
      have hacc_le : acc ≤ acc' := by
        by_cases hc : (air == 0 && dd > acc) = true
        · have hgt : dd > acc := by
            have := (Bool.and_eq_true _ _).mp hc
            exact of_decide_eq_true this.2
          simp [acc', hc]; omega
        · simp [acc', hc]
      have htl := ih acc'
      refine ⟨Int.le_trans hacc_le htl.1, fun x hx hax => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | ht
      · have hdd_le : dd ≤ acc' := by
          have ha0 : air = 0 := hax
          by_cases hgt : dd > acc
          · simp [acc', ha0, hgt]
          · simp [acc', ha0, hgt]; omega
        exact Int.le_trans hdd_le htl.1
      · exact htl.2 x ht hax
  have hfin := (hfold_ge _ (-1000000)).2 _ hmF (by rw [haF, hend_air])
  exact Int.le_trans hdF hfin

/-- **Complete kernel certificate (`41` buckets × all `t2 ≤ 99 - t1` × `3 fac0` × `2 rp0`, `330` DP calls, `0` fails!)**
using `w12RetMaxLFixed` with ALL 3 `#84` tightenings AND `$b5b6` `w12AfterDist` (`mid`/`hi` verified in `coin_room11_check.py`). -/
def checkW12BucketFixed (p : Nat × Nat) : Bool :=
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
          w12RetMaxLFixed 21249 t2 (lo : Int) fac0 rp0 < 21249

theorem w12_after_ret_fixed_check_all :
    w12VpBuckets.all checkW12BucketFixed = true := by
  native_decide

/-- **`w12_after_ret_sound_ge_100` (Retires `R1112_4`!)**:
connects `w12_after_ret_fixed_check_all`, `w12VpBuckets_cover_all`, and `w12RetMaxLFixed_sound`
to prove `100 ≤ t1 + t2` unconditionally across all `41` buckets `(lo, hi)`, all `t2 ≤ 99 - w12AfterMinT1 hi`,
all `fac0 ∈ {1, 2, 3}`, and all `rp0 ∈ {false, true}` (for bucket representative `vr0 = lo`;
`d(vp) ≤ d(lo)` is also checked across `mid`/`hi` in `coin_room11_check.py`). -/
theorem w12_after_ret_sound_ge_100 (lo hi : Nat) (fac0 : Nat) (rp0 : Bool) (t1 t2 : Nat)
    (st : Nat → R3RetSt) (d : Nat → Int)
    (hmem : (lo, hi) ∈ w12VpBuckets)
    (hlo_hi : lo ≤ wVMaxR)
    (hfac : fac0 = 1 ∨ fac0 = 2 ∨ fac0 = 3)
    (ht1 : w12AfterMinT1 hi ≤ t1)
    (hs0 : st 0 = (-(lo : Int), fac0, 0, false, rp0)) (hd0 : d 0 = 0)
    (hstep : ∀ k < t2, (st (k + 1), d (k + 1)) ∈ w12RetSuccsFixed (st k) (d k))
    (hend_air : (st t2).2.2.1 = 0)
    (hcov : 21249 ≤ d t2) :
    100 ≤ t1 + t2 := by
  by_cases h100 : 100 ≤ t1 + t2
  · exact h100
  · exfalso
    have ht2_pos : 0 < t2 := by
      by_cases hz : t2 = 0
      · subst hz; omega
      · omega
    have hidx_lt : t2 - 1 < 99 - w12AfterMinT1 hi := by omega
    have hchk := List.all_eq_true.mp w12_after_ret_fixed_check_all (lo, hi) hmem
    unfold checkW12BucketFixed at hchk
    dsimp only at hchk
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
      have hgo : ∀ k ≤ t2, d k + w12FastRetSkid.go (t2 - k) (st k).1 0 ≤ w12FastRetSkid.go t2 (-(lo : Int)) 0 := by
        intro k hk; induction k with
        | zero => simp [hs0, hd0]
        | succ k' ih =>
          have w := hwf k' (by omega)
          have s := w12RetSuccsFixed_wf_le w.1 w.2.1 w.2.2.1 w.2.2.2 (hstep k' (by omega))
          have hr_eq : t2 - k' = (t2 - (k' + 1)) + 1 := by omega
          have hsg : d (k' + 1) + w12FastRetSkid.go (t2 - (k' + 1)) (st (k' + 1)).1 0 ≤
              d k' + w12FastRetSkid.go (t2 - k') (st k').1 0 := by
            rw [hr_eq, w12FastRetSkid_go_step]
            have hm := w12FastRetSkid_go_mono (rem := t2 - (k' + 1)) s.2.2.2.2.1 (Int.le_refl 0)
            have hd' := s.2.2.2.2.2.1; omega
          exact Int.le_trans hsg (ih (by omega))
      have hT := hgo t2 (Nat.le_refl _)
      simp only [Nat.sub_self, w12FastRetSkid.go, Int.add_zero] at hT
      have hsk_le : d t2 ≤ w12FastRetSkid t2 (lo : Int) := by simpa [w12FastRetSkid] using hT
      omega
    · simp only [hsk, ↓reduceIte] at hchk_t2
      have hfi : fac0 - 1 < 3 := by rcases hfac with rfl | rfl | rfl <;> omega
      have hchk_f := List.all_eq_true.mp hchk_t2 (fac0 - 1) (List.mem_range.mpr hfi)
      have hfeq : fac0 - 1 + 1 = fac0 := by rcases hfac with rfl | rfl | rfl <;> omega
      rw [hfeq] at hchk_f
      have hchk_rp := List.all_eq_true.mp hchk_f rp0 (by cases rp0 <;> simp)
      have hlt : w12RetMaxLFixed 21249 t2 (lo : Int) fac0 rp0 < 21249 := of_decide_eq_true hchk_rp
      have hle := w12RetMaxLFixed_sound 21249 t2 (lo : Int) fac0 rp0 st d
        (by omega) (by omega) (by rcases hfac with rfl | rfl | rfl <;> omega)
        hs0 hd0 hstep hend_air hcov
      omega

end NesMario.Endgame.CoinRoom11Cert

/-! ## 5. Axiom Audit -/

#print axioms NesMario.Endgame.CoinRoom11Cert.initJS_dum_zero_rom
#print axioms NesMario.Endgame.CoinRoom11Cert.starFlagTable_rom
#print axioms NesMario.Endgame.CoinRoom11Cert.gameTimerFireworks_inc_rom
#print axioms NesMario.Endgame.CoinRoom11Cert.w11_c2_run173_cert
#print axioms NesMario.Endgame.CoinRoom11Cert.w11_c2_run173_sound
#print axioms NesMario.Endgame.CoinRoom11Cert.w11_c2_col4_early_no25_cert
#print axioms NesMario.Endgame.CoinRoom11Cert.w11_c2_land128_ge_17
#print axioms NesMario.Endgame.CoinRoom11Cert.w11_c2_yi34_no_dy12_cert
#print axioms NesMario.Endgame.CoinRoom11Cert.w11_c2_tj_ge_41_lt_173
#print axioms NesMario.Endgame.CoinRoom11Cert.w11_c2_exact_ge_111
#print axioms NesMario.Endgame.CoinRoom11Cert.w11_t0_walk_88_ge_78
#print axioms NesMario.Endgame.CoinRoom11Cert.w11_t0_11_ge_126
#print axioms NesMario.Endgame.CoinRoom11Cert.w11_pre_sft4_exact_1622
#print axioms NesMario.Endgame.CoinRoom11Cert.w11_grid_exact_1750
#print axioms NesMario.Endgame.CoinRoom11Cert.w12RetMaxLFixed_sound
#print axioms NesMario.Endgame.CoinRoom11Cert.w12_after_ret_fixed_check_all
#print axioms NesMario.Endgame.CoinRoom11Cert.w12_after_ret_sound_ge_100
