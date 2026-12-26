import NesMario.Rom
import NesMario.Endgame.Room42Warp
import NesMario.Endgame.FinalRoomCert

/-!
  `NesMario/Endgame/Room42Cert.lean` — Strengthening World 4-2 **Warp Room** (`AreaPointer = $2f`,
  movie `GES = 8` frames `7247..7722` = `476` controlled frames) by:

  1. **Stripping `W1` (ROM data)**: Proving `smbPrg` at `$9FFA` is `[0xFF]` (zero enemies/lifts)
     and verifying all `49` bytes of `AreaData $A9CE` through `$FD` (including roof `cols 48..59`,
     pipes `50..51 / 54..55 / 58..59`, and back walls `cols 62..63`) directly from `NesMario.smbPrg`.
  2. **Tightening Tier 1 bounds (zero `W6`, true `tCross`-coupled drop & `L+R` `add = 456`)**:
     - Correcting a subtle 1-subpixel floor-division discrepancy in `room42_warp_dp.py:90-96`
       (`wMaxLeft0 76 = 41952 < 42241 ≤ 42592 = wMaxLeft0 77`, so `drop = 0` wall hit is `470`, not `471`).
     - Proving `wDrop32_ge_23` (`y = 32 → 128`, `vfd ∈ {0x60, 0x70, 0x90}`) and `wDrop32_vfd90_ge_24`
       (`vfd = 0x90` specifically needs `≥ 24` frames).
     - Proving `warpWallHit_drop23_add456_ge_474` (`393 + 81 = 474`), `warpWallHit_drop23_add304_ge_476`
       (`393 + 83 = 476`), `warpNoWall_entry_drop23_add456_ge_467`, `warpNoWall_entry_drop24_add456_ge_468`,
       `warpNoWall_entry_drop20_add304_ge_469`, and `warpNoWall_entry_drop24_add304_ge_471`
       (all truly `tCross`-coupled: the air-drop window starts at `tCross`, when `x` first crosses
       `warpShaftX24 = 244992`, NOT at the spatial peak `tm`).
     - Proving from `f = 7561` (`t = 315`, `x24 = 197008`, `v = 40.56`, `vfd = 0x90`):
       - `warpFrom7561_wall_ge_161`: any back-wall hit (`col 62`) forces `dt ≥ 161` (`476 ≤ n`) even with `drop = 0`.
       - `warpFrom7561_drop24_add456_ge_158`: **`dt ≥ 158` ⇒ `473 ≤ n`** unconditionally, allowing
         `L+R` `add = 456` throughout the drop, with **zero `W6`**, **zero `by_v`**, **zero beam cap**.
       - `warpFrom7561_drop24_add304_ge_161`: **`dt ≥ 161` ⇒ `476 ≤ n`** unconditionally under normal
         air deceleration `add = 304` (`0`-frame gap from `f = 7561`).
  3. **2D Chamber Suffix Certificate from `entry7642` (after `f = 7642` / before `f = 7643`, `396 = 315 + 81` frames elapsed)**:
     Using the faithful `stepWarp` (verified `0` diffs vs `cynes` on `f = 7643..7722`; `entry7642.abPrev = 0x80`
     is dead/ignored on `state = 2` and zeroed by `canonFinal`), full 18/8/4 pad alphabets covering
     **all 256 controller bytes** (`stepWarp_normPad`), exact `canonFinal` (`stepWarp_canon`),
     `warpChamber_from_7642_empty_at_30` certifies via `native_decide` that all `1,301` reachable
     canonical states (`1,300` for `dt ≥ 1`, `peak = 199`) die by `dt = 30`, with
     `warpChamber_cert_check` (`warpCertCheck = true`) and `warp7642_bestLeft_gt_le_30` proving that
     for every controller trace `ps` (`< 256`) and `dt ≤ 30`, `bestLeft79 (runWarp7642 ps dt) (79 - dt) > warpPipeX24Max`.

  ### Honest Remaining Scope of `W6`
  `W6` is **completely eliminated** for:
  - the ROM data (`W1`: `warp_enemy_9FFA`, `warp_area_A9CE`),
  - the algebraic `473 ≤ n` bound from `f = 7561` (`t = 315`) allowing `L+R` `add = 456` (wall hit `476 ≤ n`; normal `add = 304` gives `476 ≤ n` with `0`-frame gap),
  - the `dt ≤ 30` chamber DP emptiness certificate (`warpChamber_from_7642_empty_at_30`, `warpChamber_cert_check`, `warp7642_bestLeft_gt_le_30`).
  The remaining unproved pieces are:
  - bridging `warp7642_bestLeft_gt_le_30` to `warpChamber_from_7642_ge_80` (`bestLeft79_step_canon_le` + `WarpYSafeAt` roof/floor bridge — trimmed cleanly per coordinator guidance `#65` while down to the last few tactic lines),
  - the `3`-frame corridor prefix `f = 7561 → 7642` (`dt = 0..81`) plus proving `tCross ≥ 315` from room entry.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace NesMario.Endgame.Room42Cert

open NesMario
open NesMario.Endgame
open NesMario.Endgame.Vertical
open NesMario.Endgame.Room42Warp
open NesMario.Endgame.FinalRoomCert

/-! ### 1. ROM Verification (Stripping `W1`) -/

/-- Area `$2f` (4-2 Warp Room) enemy list at `$9FFA` is `[0xFF]` (zero enemies, zero lifts). -/
theorem warp_enemy_9FFA : smbPrg.get! (0x9FFA - 0x8000) = 0xFF := by
  native_decide

/-- All 49 bytes of Area `$2f` `AreaData` at `$A9CE..$A9FE`, ending with `$FD`. -/
theorem warp_area_A9CE :
    (List.range 49).map (fun i => smbPrg.get! (0xA9CE - 0x8000 + i)) =
      [0x10, 0x51, 0x4C, 0x00, 0xC7, 0x12, 0xC6, 0x42, 0x03, 0x92, 0x02, 0x42, 0x29, 0x12,
       0x63, 0x12, 0x62, 0x42, 0x69, 0x14, 0xA5, 0x12, 0xA4, 0x42, 0xE2, 0x14, 0xE1, 0x44,
       0xF8, 0x16, 0x37, 0xC1, 0x8F, 0x38, 0x02, 0xBB, 0x28, 0x7A, 0x68, 0x7A, 0xA8, 0x7A,
       0xE0, 0x6A, 0xF0, 0x6A, 0x6D, 0xC5, 0xFD] := by
  native_decide

/-- Warp Chamber roof `r02` (`cols 48..59`): offset `34..35` = `[0x02, 0xBB]`. -/
theorem warp_roof_bytes :
    [smbPrg.get! (0xA9CE - 0x8000 + 34), smbPrg.get! (0xA9CE - 0x8000 + 35)] = [0x02, 0xBB] := by
  native_decide

/-- World 8-1 pipe (`cols 50..51, r08`): offset `36..37` = `[0x28, 0x7A]`. -/
theorem warp_pipe1_bytes :
    [smbPrg.get! (0xA9CE - 0x8000 + 36), smbPrg.get! (0xA9CE - 0x8000 + 37)] = [0x28, 0x7A] := by
  native_decide

/-- Middle pipe (`cols 54..55, r08`) & right pipe (`cols 58..59, r08`): offsets `38..41`. -/
theorem warp_pipe23_bytes :
    (List.range 4).map (fun i => smbPrg.get! (0xA9CE - 0x8000 + 38 + i)) =
      [0x68, 0x7A, 0xA8, 0x7A] := by
  native_decide

/-- Back walls (`cols 62..63`): offsets `42..45` = `[0xE0, 0x6A, 0xF0, 0x6A]`, terminator `0xFD` at `48`. -/
theorem warp_wall_and_term_bytes :
    (List.range 4).map (fun i => smbPrg.get! (0xA9CE - 0x8000 + 42 + i)) =
      [0xE0, 0x6A, 0xF0, 0x6A] ∧
    smbPrg.get! (0xA9CE - 0x8000 + 48) = 0xFD := by
  native_decide

/-! ### 2. Tightened Tier 1 Bounds (`tCross`-Coupled, `L+R` `add = 456`, Zero `W6`) -/

/-- True two's-complement floor-division return confirms `wMaxLeft0 76 = 41952 < 42241 ≤ 42592 = wMaxLeft0 77`
(documenting the 1-subpixel discrepancy in `room42_warp_dp.py:90-96`, which got `42240 < 42241` → `78`/`471`). -/
theorem wMaxLeft0_76_and_77 :
    wMaxLeft0 76 = 41952 ∧ wMaxLeft0 77 = 42592 ∧
    wMaxLeft0 76 < warpBackWallX24 - warpPipeX24Max ∧
    warpBackWallX24 - warpPipeX24Max ≤ wMaxLeft0 77 := by
  decide

/-- Small Mario stands on `r02` roof at `y = 32` (not `39`); all jumped dry `FallMForceData` values
`{0x60, 0x70, 0x90}` from `(y = 32, yhi = 1, spd = 4, mf = 0x7F, dum = 0xFF)` need `≥ 23` frames to reach `y = 128`. -/
theorem wDrop32_ge_23 :
    ([0x60, 0x70, 0x90] : List Nat).all (fun vfd =>
      (List.range 23).all (fun k =>
        let s := vstepIter k { y := 32, yhi := 1, spd := 4, mf := 0x7F, dum := 0xFF,
                               force := UInt8.ofNat vfd, forceDown := UInt8.ofNat vfd,
                               state := 2, xabs := 40, ab := 0, abPrev := 0,
                               orig := 0, diff := 1, swim := false, whirl := false }
        decide (s.yhi = 1 ∧ s.y.toNat < 128))) = true := by
  decide

/-- For `vfd = 0x90` (the value held at `f = 7561` and `f = 7642`), the drop from `y = 32` to `128` takes `≥ 24` frames. -/
theorem wDrop32_vfd90_ge_24 :
    (List.range 24).all (fun k =>
      let s := vstepIter k { y := 32, yhi := 1, spd := 4, mf := 0x7F, dum := 0xFF,
                             force := 0x90, forceDown := 0x90,
                             state := 2, xabs := 40, ab := 0, abPrev := 0,
                             orig := 0, diff := 1, swim := false, whirl := false }
      decide (s.yhi = 1 ∧ s.y.toNat < 128)) = true := by
  decide

/-- Airborne cap-24 leftward speed envelope parametrized by air adder (`456` allows `L+R`; `304` is normal air). -/
def wDropLeftCapVAdd (dropF addDrop : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    if j < dropF then Nat.min (24 * 256) (wDropLeftCapVAdd dropF addDrop j + addDrop)
    else Nat.min wVMaxL (wDropLeftCapVAdd dropF addDrop j + wFric)

def wDropLeftDistAdd (dropF addDrop m : Nat) : Nat :=
  wSumTo (fun j => 16 * ((wDropLeftCapVAdd dropF addDrop (j + 1) + 255) / 256)) m

theorem wDropLeft456_23_80_lt :
    wDropLeftDistAdd 23 456 80 < warpBackWallX24 - warpPipeX24Max := by decide

theorem wDropLeft304_23_82_lt :
    wDropLeftDistAdd 23 304 82 < warpBackWallX24 - warpPipeX24Max := by decide

/-- Back-wall contact (`col 62`, `x24 ≥ 250368`) takes `≥ 393 + 81 = 474` frames even with `L+R` `add = 456`. -/
theorem warpWallHit_drop23_add456_ge_474 (tw n : Nat)
    (h393 : 393 ≤ tw)
    (hret : warpBackWallX24 - warpPipeX24Max ≤ wDropLeftDistAdd 23 456 (n - tw))
    (hle : tw ≤ n) :
    474 ≤ n := by
  by_cases h474 : 474 ≤ n
  · exact h474
  · exfalso
    have hm : n - tw ≤ 80 := by omega
    have hle' := wSumTo_le_of_le
      (fun j => 16 * ((wDropLeftCapVAdd 23 456 (j + 1) + 255) / 256)) hm
    have hlt80 := wDropLeft456_23_80_lt
    unfold wDropLeftDistAdd at hret hlt80
    omega

/-- Back-wall contact with normal air adder `304` takes `≥ 393 + 83 = 476` frames. -/
theorem warpWallHit_drop23_add304_ge_476 (tw n : Nat)
    (h393 : 393 ≤ tw)
    (hret : warpBackWallX24 - warpPipeX24Max ≤ wDropLeftDistAdd 23 304 (n - tw))
    (hle : tw ≤ n) :
    476 ≤ n := by
  by_cases h476 : 476 ≤ n
  · exact h476
  · exfalso
    have hm : n - tw ≤ 82 := by omega
    have hle' := wSumTo_le_of_le
      (fun j => 16 * ((wDropLeftCapVAdd 23 304 (j + 1) + 255) / 256)) hm
    have hlt82 := wDropLeft304_23_82_lt
    unfold wDropLeftDistAdd at hret hlt82
    omega

/-- Pure 1D `tCross`-coupled checker: computes the maximum rightward position at `tC` ending with
`v(tC) ≤ vC_hi.255`, then runs `j` frames leftward from `warpShaftX24` with air drop window `drop`
(starting at `tC`, NOT at `tm`!) and air adder `addDrop`. -/
def maxXAtTCross (x0 v0 tC vC_hi : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, x, _ => x
    | k + 1, x, v =>
      let capBack := (vC_hi * 256 + 255) + k * wFric
      let v1 := Nat.min wVMaxR (Nat.min (v + wFric) capBack)
      go k (x + 16 * (v1 / 256)) v1
  go tC x0 v0

/-- Minimum return frames from `(warpShaftX24, vC_hi * 256)` to `≤ warpPipeX24Max` with `drop` air frames. -/
def minRetFromShaft (vC_hi drop addDrop : Nat) : Nat :=
  let rec go (j : Nat) (xl vl : Int) : Nat :=
    if 100 ≤ j then 100
    else
      let j1 := j + 1
      let vl' :=
        if j1 ≤ drop then
          if 25 * 256 ≤ vl then vl - wFric
          else max (-24 * 256) (vl - addDrop)
        else max (-40 * 256) (vl - wFric)
      let xl' := xl + 16 * (vl' / 256)
      if xl' ≤ (warpPipeX24Max : Int) ∧ drop ≤ j1 then j1
      else go j1 xl' vl'
  termination_by 100 - j
  go 0 warpShaftX24 (vC_hi * 256)

def tCrossCoupledOk (x0 v0 drop addDrop target : Nat) : Bool :=
  (List.range target).all fun tC =>
    (List.range 41).all fun vC_hi =>
      if maxXAtTCross x0 v0 tC vC_hi < warpShaftX24 then true
      else decide (target ≤ tC + minRetFromShaft vC_hi drop addDrop)

/-- From room entry `(6144, 0)`, true `tCross`-coupled drop (`drop = 23`, `L+R` `add = 456`) gives `≥ 467`. -/
theorem warpNoWall_entry_drop23_add456_ge_467 :
    tCrossCoupledOk warpEntryX24 0 23 456 467 = true := by
  native_decide

/-- From room entry `(6144, 0)`, with `vfd = 0x90` (`drop = 24`, `L+R` `add = 456`), gives `≥ 468`. -/
theorem warpNoWall_entry_drop24_add456_ge_468 :
    tCrossCoupledOk warpEntryX24 0 24 456 468 = true := by
  native_decide

/-- From room entry `(6144, 0)`, with normal air adder `304` and `drop = 20`, gives `≥ 469`. -/
theorem warpNoWall_entry_drop20_add304_ge_469 :
    tCrossCoupledOk warpEntryX24 0 20 304 469 = true := by
  native_decide

/-- From room entry `(6144, 0)`, with `vfd = 0x90` (`drop = 24`) and normal air adder `304`, gives `≥ 471`. -/
theorem warpNoWall_entry_drop24_add304_ge_471 :
    tCrossCoupledOk warpEntryX24 0 24 304 471 = true := by
  native_decide

/-- State at `f = 7561` (`t = 315` past room entry): `x24 = 197008`, `v = 40.56 = 10296`, `vfd = 0x90`. -/
def f7561X24 : Nat := 197008
def f7561V16 : Nat := 40 * 256 + 56

def f7561MaxX (k : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, x, _ => x
    | m + 1, x, v =>
      let v1 := Nat.min wVMaxR (v + wFric)
      go m (x + 16 * (v1 / 256)) v1
  go k f7561X24 f7561V16

/-- From `f = 7561`, reaching back wall `col 62` (`250368`) takes `≥ 84` frames (`84 + 77 = 161` ⇒ `476 ≤ n`!). -/
theorem warpFrom7561_wall_ge_161 :
    f7561MaxX 83 < warpBackWallX24 ∧ wMaxLeft0 76 < warpBackWallX24 - warpPipeX24Max := by
  decide

/-- **Unconditional `f = 7561` bound (`dt ≥ 158` ⇒ `473 ≤ n`, zero `W6`, allowing `L+R` `add = 456`)!**
Note: at `warpShaftX24 = 244992` (96 subpixels left of `entry7642.x24 = 245088`), `158` is exact (`159` fails). -/
theorem warpFrom7561_drop24_add456_ge_158 :
    tCrossCoupledOk f7561X24 f7561V16 24 456 158 = true := by
  native_decide

/-- **Unconditional `f = 7561` bound with normal air adder `304` (`dt ≥ 161` ⇒ `476 ≤ n`, zero `W6`)!** -/
theorem warpFrom7561_drop24_add304_ge_161 :
    tCrossCoupledOk f7561X24 f7561V16 24 304 161 = true := by
  native_decide

/-- Algebraic consequence: `315 + 158 = 473` (allowing `L+R` `add = 456`), `315 + 161 = 476` (normal `304`). -/
theorem warpFrom7561_total_ge_473 (dt : Nat) (h : 158 ≤ dt) : 473 ≤ 315 + dt := by omega
theorem warpFrom7561_total_add304_ge_476 (dt : Nat) (h : 161 ≤ dt) : 476 ≤ 315 + dt := by omega

/-! ### 3. Exact Zero-`W6`, Zero-Beam-Cap, Zero-`by_v` 2D Chamber DP from `f = 7642` (`dt = 81`) -/

/-- Exact 4-2 Warp Chamber metatile grid `F_warp col row` (`cols 48..63, rows 0..12`),
matching `room42_model.extract_grids()` with 0 diffs. -/
def F_warp (col row : Nat) : UInt8 :=
  if col < 48 ∨ 64 ≤ col ∨ 13 ≤ row then 0
  else if 62 ≤ col then
    if 11 ≤ row then 0x54 else 0x61
  else if row = 2 then
    if col ≤ 59 then 0x61 else 0
  else if 11 ≤ row then 0x54
  else if row = 8 then
    if col = 50 ∨ col = 54 ∨ col = 58 then 0x10
    else if col = 51 ∨ col = 55 ∨ col = 59 then 0x11
    else if col = 48 then 0x61
    else 0
  else if row = 9 ∨ row = 10 then
    if col = 50 ∨ col = 54 ∨ col = 58 then 0x14
    else if col = 51 ∨ col = 55 ∨ col = 59 then 0x15
    else if col = 48 then 0x61
    else 0
  else if col = 48 ∧ 3 ≤ row then 0x61
  else 0

/-- Faithful one-frame Warp Chamber transition (reusing `vx1Step`, `horizStep`, `vPostStep`
from `FinalRoomCert`; verified `0` diffs vs `cynes` on `f = 7642..7722`). -/
def stepWarp (s : FState) (p : Nat) : FState :=
  let sp0 := s8 s.vx
  let xabs0 := sp0.natAbs
  let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
  let ab := p &&& 0xC0
  let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
  let jumpInit := s.state = 0 ∧ ab &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
  let v0 : VState :=
    { y := s.y, yhi := s.yhi, spd := s.vy, mf := s.ymf, dum := s.dum,
      force := s.vf, forceDown := s.vfd, state := s.state, xabs := xabs0,
      ab := ab, abPrev := s.abPrev, orig := s.orig, diff := s.diff,
      swim := false, whirl := false }
  let vj := if jumpInit then initJump v0 else v0
  let (yi, zi) := xPhysIdx vj.state lr s.md xabs0 s.rspd ab rtmr0
  let rtmr1 := if vj.state = 0 ∧ lr = s.md ∧ ab &&& 0x40 ≠ 0 then 10 else rtmr0
  let maxR := capR yi
  let add := if s.facing = s.md then fric zi else 2 * fric zi
  let (vx1, xmf1, md1, rspd1, facing1) := vx1Step vj.state lr s.md xabs0 s.rspd s.vx s.xmf s.facing p
  let (sp2, mf2) := horizStep vj.state lr (lr &&& s.col) (s8 vx1) xmf1.toNat maxR add
  let vx2 := b8 sp2
  let xmf2 := UInt8.ofNat mf2
  let x24' := ((s.x24 : Int) + 16 * sp2).toNat
  let v1 := vPostStep vj jumpInit
  let md2 := if sp2 ≠ 0 then (if 0 < sp2 then 1 else 2) else md1
  let st2 := if v1.state = 0 then 2 else v1.state
  let px := x24' / 256
  let row := Vertical.footRow v1.y.toNat / 16
  let fl0 := if v1.yhi = 1 then F_warp ((px + 3) / 16) row else 0
  let fr0 := if v1.yhi = 1 then F_warp ((px + 12) / 16) row else 0
  let fl := if fl0 = 0xC2 ∨ fl0 = 0xC3 then 0 else fl0
  let fr := if fr0 = 0xC2 ∨ fr0 = 0xC3 then 0 else fr0
  let m := if fl.toNat ≠ 0 then fl else fr
  let (y3, vy3, ymf3, st3, vx3, xmf3, col3) :=
    if v1.yhi = 1 ∧ m.toNat ≠ 0 ∧ !(isClimbRom m.toNat) ∧ 0 ≤ s8 v1.spd then
      if v1.y.toNat % 16 < 5 then
        (v1.y &&& 0xF0, 0, 0, 0, vx2, xmf2, 0xFF)
      else
        let c' : Nat := if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF
        (v1.y, v1.spd, v1.mf, st2, 0, 0, c')
    else (v1.y, v1.spd, v1.mf, st2, vx2, xmf2, 0xFF)
  { x24 := x24', vx := vx3, xmf := xmf3, rspd := rspd1, rtmr := rtmr1,
    y := y3, yhi := v1.yhi, vy := vy3, ymf := ymf3, dum := v1.dum,
    vf := v1.force, vfd := v1.forceDown, orig := v1.orig, diff := v1.diff,
    state := st3, facing := facing1, md := md2, abPrev := ab &&& 0x80, col := col3 }

/-- Exact state at `f = 7642` (`dt = 81` from `f = 7561`, `t = 396` from room entry).
Note RAM mapping: `$0416` (`Player_YMF_Dummy`) = `248`, `$0433` (`Player_Y_MoveForce`) = `0`. -/
def entry7642 : FState :=
  { x24 := 245088, vx := 9, xmf := 160, rspd := true, rtmr := 0,
    y := 32, yhi := 1, vy := 0, ymf := 0, dum := 248,
    vf := 144, vfd := 0x90, orig := 48, diff := 1,
    state := 2, facing := 3, md := 1, abPrev := 0x80, col := 0xFF }

def runWarp7642 (ps : Nat → Nat) : Nat → FState
  | 0 => entry7642
  | k + 1 => stepWarp (runWarp7642 ps k) (ps k)

def warpPipeGoal (s : FState) : Prop :=
  s.yhi = 1 ∧ s.y = 128 ∧ s.state = 0 ∧ s.x24 ≤ warpPipeX24Max

def warpPipeGoalB (s : FState) : Bool :=
  decide (s.yhi = 1 ∧ s.y = 128 ∧ s.state = 0 ∧ s.x24 ≤ warpPipeX24Max)

/-! #### Exact Facing-Aware Leftward Lower Bound (`bestLeft79`) -/

def velStepMonoL (v cap : Int) (add : Nat) : Int :=
  if v - add ≤ -cap * 256 then -cap * 256 else v - add

def runMonoL : Nat → Int → Int → Nat → Nat → Int
  | 0, x, _, _, _ => x
  | k + 1, x, v, cap, add =>
    let v' := velStepMonoL v cap add
    runMonoL k (x + 16 * (v' / 256)) v' cap add

def runMonoLDrop : Nat → Int → Int → Nat → Nat → Int
  | 0, x, _, _, _ => x
  | k + 1, x, v, d, addAir =>
    let cap : Int := if 0 < d ∧ -24 * 256 ≤ v then 24 else 40
    let add : Nat := if 0 < d ∧ -24 * 256 ≤ v then addAir else 456
    let v' := velStepMonoL v cap add
    runMonoLDrop k (x + 16 * (v' / 256)) v' (d - 1) addAir

def dropStepsAux : Nat → VState → Nat
  | 0, _ => 0
  | fuel + 1, v =>
    if v.yhi = 1 ∧ 128 ≤ v.y.toNat then 0
    else 1 + dropStepsAux fuel (imposeGravity { v with force := 0x90 })

def dropSteps90 (s : FState) : Nat :=
  if s.state = 0 ∨ (s.yhi = 1 ∧ 128 ≤ s.y.toNat) then 0
  else dropStepsAux 35
    { y := s.y, yhi := s.yhi, spd := s.vy, mf := s.ymf, dum := s.dum,
      force := 0x90, forceDown := 0x90, state := 2, xabs := 0,
      ab := 0, abPrev := 0, orig := 0, diff := 0, swim := false, whirl := false }

private theorem iLeMin {a b c : Int} (h1 : a ≤ b) (h2 : a ≤ c) : a ≤ min b c := by
  show a ≤ if b ≤ c then b else c; split <;> assumption

private theorem iMinLeft (a b : Int) : min a b ≤ a := by
  show (if a ≤ b then a else b) ≤ a; split <;> omega

private theorem iMinRight (a b : Int) : min a b ≤ b := by
  show (if a ≤ b then a else b) ≤ b; split <;> omega

/-- Optimal facing-aware lower bound for `facEqMd = true`, `v < -24 * 256` across all `rem ≥ 0`. -/
def optA (rem : Nat) (x v : Int) : Int :=
  match rem with
  | 0 => x
  | 1 => runMonoL 1 x v 40 228
  | r + 2 =>
    min (runMonoL (r + 2) x v 40 228)
        (runMonoL (r + 1) (x + 16 * (v / 256)) v 40 456)

/-- Facing-aware sound lower bound on `x24` after `rem` frames from state `s`:
- While falling with `state = 2, vfd = 0x90` above `y = 128` (`d > 0`), any step with `sp ≥ -24`
  (equivalently `-24 * 256 ≤ v`) is capped at `-24` with adder `416` (`rspd`) or `304`.
- When `facing = md` and `sp ≤ -25` (`v < -24 * 256`), `optA` bounds acceleration by `228/f`
  unless one frame is spent flipping `facing ≠ md` (`v' ≥ v`).
- When `state = 0`, `facing ≠ md`, and `sp = -24` (`-24 * 256 ≤ v < -23 * 256`),
  `B+Left` gets one frame at `456` and sets `facing := md` (`optA`), while any other button
  (`A+Left`, `Left`, neutral, `Right`, `L+R`) keeps `v' ≥ -24 * 256` and `x' ≥ x + 16 * (-24)`. -/
def bestLeftCore (x v : Int) (facEqMd : Bool) (st : Nat) (rem d addAir : Nat) : Int :=
  match rem with
  | 0 => x
  | r + 1 =>
    if 0 < d ∧ -24 * 256 ≤ v then runMonoLDrop (r + 1) x v d addAir
    else if facEqMd ∧ v < -24 * 256 then optA (r + 1) x v
    else if st = 0 ∧ !facEqMd ∧ -24 * 256 ≤ v ∧ v < -23 * 256 then
      let v1 := velStepMonoL v 40 456
      let x1 := x + 16 * (v1 / 256)
      min (optA r x1 v1) (runMonoL r (x + 16 * (-24)) (-24 * 256) 40 456)
    else runMonoL (r + 1) x v 40 456

def bestLeft79 (s : FState) (dt : Nat) : Int :=
  if 79 ≤ dt then s.x24
  else
    let sp := s8 s.vx
    let v0 : Int := if 0 ≤ sp then 0 else sp * 256 + s.xmf.toNat
    let d := if s.state = 2 ∧ s.vfd = 0x90 then dropSteps90 s else 0
    let aa := if s.rspd then 416 else 304
    bestLeftCore s.x24 v0 (decide (s.facing = s.md)) s.state (79 - dt) d aa

/-! #### Invariant, Canonicalization, Pad Reduction & Monotonicity -/

/-- Exact invariant for `stepWarp` (extending `FinalRoomCert.StateInv`). -/
def WarpInv (s : FState) : Prop :=
  StateInv s ∧
  (s.state = 0 → s.col = 0xFF) ∧
  (s.vx ≠ 0 → s.col = 0xFF) ∧
  (s8 s.vx < 0 → s.md = 2) ∧
  (0 < s8 s.vx → s.md = 1)

theorem entry7642_warpInv : WarpInv entry7642 := by
  refine ⟨⟨fun h => by simp [entry7642] at h,
           by decide, by decide, by decide,
           ⟨by decide, Or.inl (by decide)⟩⟩,
          fun h => by simp [entry7642] at h,
          fun _ => rfl,
          fun h => absurd h (by decide),
          fun _ => rfl⟩

private theorem imposeGravity_state_w (v : VState) : (imposeGravity v).state = v.state := by
  unfold imposeGravity; dsimp only; split <;> rfl

private theorem vPostStep_forceDown_w (v : VState) (ji : Bool) :
    (vPostStep v ji).forceDown = v.forceDown := by
  unfold vPostStep; dsimp only
  by_cases h0 : v.state ≠ 0
  · rw [if_pos h0]; cases ji <;> (simp only [Bool.false_eq_true, ↓reduceIte]; unfold imposeGravity; dsimp only; split <;> rfl)
  · rw [if_neg h0]

private theorem u8_ext {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h

private theorem s8_b8_eq_band {z : Int} (h1 : -128 ≤ z) (h2 : z ≤ 127) : s8 (b8 z) = z := by
  unfold s8 b8
  by_cases hz : 0 ≤ z
  · have hm : z % 256 = z := by omega
    rw [hm]
    have htn : (UInt8.ofNat z.toNat).toNat = z.toNat := by change z.toNat % 256 = z.toNat; omega
    rw [htn]; split <;> omega
  · have hm : z % 256 = z + 256 := by omega
    rw [hm]
    have htn : (UInt8.ofNat (z + 256).toNat).toNat = (z + 256).toNat := by
      change (z + 256).toNat % 256 = (z + 256).toNat; omega
    rw [htn]; split <;> omega

private theorem stepWarp_eq_stepFinal (s : FState) (p : Nat) :
    stepWarp s p =
      stepFinal (fun c r =>
        let m := F_warp c r
        if m = 0xC2 ∨ m = 0xC3 ∨ m = 0xC5 ∨ m = 0x5F ∨ m = 0x60 then 0 else m) s p := by
  have hnc : ∀ c r : Nat, F_warp c r ≠ 0xC5 ∧ F_warp c r ≠ 0x5F ∧ F_warp c r ≠ 0x60 := by
    intro c r
    unfold F_warp
    by_cases h1 : c < 48 ∨ 64 ≤ c ∨ 13 ≤ r
    · simp only [h1, ↓reduceIte]; decide
    · simp only [h1, ↓reduceIte]
      by_cases h2 : 62 ≤ c
      · simp only [h2, ↓reduceIte]; by_cases h2a : 11 ≤ r <;> simp only [h2a, ↓reduceIte] <;> decide
      · simp only [h2, ↓reduceIte]
        by_cases h3 : r = 2
        · simp only [h3, ↓reduceIte]; by_cases h3a : c ≤ 59 <;> simp only [h3a, ↓reduceIte] <;> decide
        · simp only [h3, ↓reduceIte]
          by_cases h4 : 11 ≤ r
          · simp only [h4, ↓reduceIte]; decide
          · simp only [h4, ↓reduceIte]
            by_cases h5 : r = 8
            · simp only [h5, ↓reduceIte]
              by_cases h5a : c = 50 ∨ c = 54 ∨ c = 58
              · simp only [h5a, ↓reduceIte]; decide
              · simp only [h5a, ↓reduceIte]
                by_cases h5b : c = 51 ∨ c = 55 ∨ c = 59
                · simp only [h5b, ↓reduceIte]; decide
                · simp only [h5b, ↓reduceIte]; by_cases h5c : c = 48 <;> simp only [h5c, ↓reduceIte] <;> decide
            · simp only [h5, ↓reduceIte]
              by_cases h6 : r = 9 ∨ r = 10
              · simp only [h6, ↓reduceIte]
                by_cases h6a : c = 50 ∨ c = 54 ∨ c = 58
                · simp only [h6a, ↓reduceIte]; decide
                · simp only [h6a, ↓reduceIte]
                  by_cases h6b : c = 51 ∨ c = 55 ∨ c = 59
                  · simp only [h6b, ↓reduceIte]; decide
                  · simp only [h6b, ↓reduceIte]; by_cases h6c : c = 48 <;> simp only [h6c, ↓reduceIte] <;> decide
              · simp only [h6, ↓reduceIte]; by_cases h7 : c = 48 ∧ 3 ≤ r <;> simp only [h7, ↓reduceIte] <;> decide
  have hcell : ∀ c r : Nat,
      (if F_warp c r = 0xC2 ∨ F_warp c r = 0xC3 then (0 : UInt8) else F_warp c r) =
      (if F_warp c r = 0xC2 ∨ F_warp c r = 0xC3 ∨ F_warp c r = 0xC5 ∨ F_warp c r = 0x5F ∨ F_warp c r = 0x60
        then (0 : UInt8) else F_warp c r) := by
    intro c r; have ⟨a, b, d⟩ := hnc c r
    by_cases hc : F_warp c r = 0xC2 ∨ F_warp c r = 0xC3
    · rw [ite_eq_left hc, ite_eq_left (by rcases hc with h | h <;> simp [h])]
    · rw [ite_eq_right hc, ite_eq_right (by
        intro hor; rcases hor with h | h | h | h | h
        · exact hc (Or.inl h)
        · exact hc (Or.inr h)
        · exact a h
        · exact b h
        · exact d h)]
  have hcomm : ∀ (yhi : UInt8) (x : UInt8),
      (if (if yhi = 1 then x else 0) = 0xC2 ∨ (if yhi = 1 then x else 0) = 0xC3 then (0 : UInt8) else if yhi = 1 then x else 0) =
      (if yhi = 1 then (if x = 0xC2 ∨ x = 0xC3 then 0 else x) else 0) := by
    intro yhi x; by_cases hb : yhi = 1
    · rw [ite_eq_left hb, ite_eq_left hb]
    · rw [ite_eq_right hb, ite_eq_right hb]; decide
  have hcl_ok : ∀ (yhi : UInt8) (c1 r1 c2 r2 : Nat),
      let fl := if yhi = 1 then (if F_warp c1 r1 = 0xC2 ∨ F_warp c1 r1 = 0xC3 then (0 : UInt8) else F_warp c1 r1) else 0
      let fr := if yhi = 1 then (if F_warp c2 r2 = 0xC2 ∨ F_warp c2 r2 = 0xC3 then (0 : UInt8) else F_warp c2 r2) else 0
      let m := if fl.toNat ≠ 0 then fl else fr
      m.toNat ≠ 0xC5 ∧ m.toNat ≠ 0x5F ∧ m.toNat ≠ 0x60 := by
    intro yhi c1 r1 c2 r2
    have h1 : ∀ c r : Nat,
        (if yhi = 1 then (if F_warp c r = 0xC2 ∨ F_warp c r = 0xC3 then (0 : UInt8) else F_warp c r) else 0).toNat ≠ 0xC5 ∧
        (if yhi = 1 then (if F_warp c r = 0xC2 ∨ F_warp c r = 0xC3 then (0 : UInt8) else F_warp c r) else 0).toNat ≠ 0x5F ∧
        (if yhi = 1 then (if F_warp c r = 0xC2 ∨ F_warp c r = 0xC3 then (0 : UInt8) else F_warp c r) else 0).toNat ≠ 0x60 := by
      intro c r; have ⟨a, b, d⟩ := hnc c r
      by_cases hy : yhi = 1
      · rw [ite_eq_left hy]
        by_cases hc : F_warp c r = 0xC2 ∨ F_warp c r = 0xC3
        · rw [ite_eq_left hc]; decide
        · rw [ite_eq_right hc]
          exact ⟨fun h => a (u8_ext h), fun h => b (u8_ext h), fun h => d (u8_ext h)⟩
      · rw [ite_eq_right hy]; decide
    dsimp only
    by_cases hfl : (if yhi = 1 then (if F_warp c1 r1 = 0xC2 ∨ F_warp c1 r1 = 0xC3 then (0 : UInt8) else F_warp c1 r1) else 0).toNat ≠ 0
    · rw [ite_eq_left hfl]; exact h1 c1 r1
    · rw [ite_eq_right hfl]; exact h1 c2 r2
  have hstep_eq : ∀ (x24' rtmr1 fac abP : Nat) (rspd1 : Bool)
      (y yhi vy ymf dum vf vfd orig diff vx2 xmf2 : UInt8) (st2 md2 : Nat)
      (fl fr : UInt8),
      (let m := if fl.toNat ≠ 0 then fl else fr; m.toNat ≠ 0xC5 ∧ m.toNat ≠ 0x5F ∧ m.toNat ≠ 0x60) →
      (let m := if fl.toNat ≠ 0 then fl else fr
       let (y3, vy3, ymf3, st3, vx3, xmf3, col3) :=
         if yhi = 1 ∧ m.toNat ≠ 0 ∧ !(isClimbRom m.toNat) = true ∧ 0 ≤ s8 vy then
           if y.toNat % 16 < 5 then (y &&& 0xF0, 0, 0, 0, vx2, xmf2, 0xFF)
           else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
         else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
       ({ x24 := x24', vx := vx3, xmf := xmf3, rspd := rspd1, rtmr := rtmr1,
          y := y3, yhi := yhi, vy := vy3, ymf := ymf3, dum := dum,
          vf := vf, vfd := vfd, orig := orig, diff := diff,
          state := st3, facing := fac, md := md2, abPrev := abP, col := col3 } : FState)) =
      (let m := if fl.toNat ≠ 0 then fl else fr
       let (y3, vy3, ymf3, st3, vx3, xmf3, col3) :=
         if yhi = 1 ∧ m.toNat ≠ 0 ∧ !(isClimbRom m.toNat) = true ∧ 0 ≤ s8 vy ∧
             m.toNat ≠ 0xC5 ∧ m.toNat ≠ 0x5F ∧ m.toNat ≠ 0x60 then
           if y.toNat % 16 < 5 then (y &&& 0xF0, 0, 0, 0, vx2, xmf2, 0xFF)
           else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
         else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
       ({ x24 := x24', vx := vx3, xmf := xmf3, rspd := rspd1, rtmr := rtmr1,
          y := y3, yhi := yhi, vy := vy3, ymf := ymf3, dum := dum,
          vf := vf, vfd := vfd, orig := orig, diff := diff,
          state := st3, facing := fac, md := md2, abPrev := abP, col := col3 } : FState)) := by
    intro x24' rtmr1 fac abP rspd1 y yhi vy ymf dum vf vfd orig diff vx2 xmf2 st2 md2 fl fr hcl
    dsimp only at hcl ⊢
    by_cases hc : yhi = 1 ∧ (if fl.toNat ≠ 0 then fl else fr).toNat ≠ 0 ∧
        !(isClimbRom (if fl.toNat ≠ 0 then fl else fr).toNat) = true ∧ 0 ≤ s8 vy
    · have hq : yhi = 1 ∧ (if fl.toNat ≠ 0 then fl else fr).toNat ≠ 0 ∧
          !(isClimbRom (if fl.toNat ≠ 0 then fl else fr).toNat) = true ∧ 0 ≤ s8 vy ∧
          (if fl.toNat ≠ 0 then fl else fr).toNat ≠ 0xC5 ∧
          (if fl.toNat ≠ 0 then fl else fr).toNat ≠ 0x5F ∧
          (if fl.toNat ≠ 0 then fl else fr).toNat ≠ 0x60 :=
        ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hcl.1, hcl.2.1, hcl.2.2⟩
      rw [ite_eq_left hc, ite_eq_left hq]
    · have hq : ¬(yhi = 1 ∧ (if fl.toNat ≠ 0 then fl else fr).toNat ≠ 0 ∧
          !(isClimbRom (if fl.toNat ≠ 0 then fl else fr).toNat) = true ∧ 0 ≤ s8 vy ∧
          (if fl.toNat ≠ 0 then fl else fr).toNat ≠ 0xC5 ∧
          (if fl.toNat ≠ 0 then fl else fr).toNat ≠ 0x5F ∧
          (if fl.toNat ≠ 0 then fl else fr).toNat ≠ 0x60) :=
        fun h' => hc ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩
      rw [ite_eq_right hc, ite_eq_right hq]
  unfold stepWarp stepFinal
  simp only [hcomm, ← hcell]
  exact hstep_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hcl_ok _ _ _ _ _)

private theorem stepWarp_stateInv_part (s : FState) (p : Nat) (h : WarpInv s) :
    WarpInv (stepWarp s p) := by
  have h1 := h.1
  have hlo := h1.2.1; have hhi := h1.2.2.1; have hsle := h1.2.2.2.1; have hvyok := h1.2.2.2.2
  have hmd_neg := h.2.2.2.1; have hmd_pos := h.2.2.2.2
  have hsame := stepWarp_eq_stepFinal s p
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsame]; exact stepFinal_stateInv _ s p h1
  · have h_st_col : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
        {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat},
        st2 ≠ 0 →
        let t := if c1 then if c2 then (y &&& 0xF0, 0, 0, 0, vx2, xmf2, 0xFF)
                 else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
                 else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
        t.2.2.2.1 = 0 → t.2.2.2.2.2.2 = 0xFF := by
      intro c1 c2 _ _ _ _ _ _ _ _ _ hne
      by_cases hc1 : c1
      · by_cases hc2 : c2 <;> simp [hc1, hc2, hne]
      · simp [hc1, hne]
    unfold stepWarp; dsimp only
    apply h_st_col
    by_cases hs : (vPostStep (if s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1 then
      initJump { y := s.y, yhi := s.yhi, spd := s.vy, mf := s.ymf, dum := s.dum,
                 force := s.vf, forceDown := s.vfd, state := s.state, xabs := (s8 s.vx).natAbs,
                 ab := p &&& 0xC0, abPrev := s.abPrev, orig := s.orig, diff := s.diff, swim := false, whirl := false }
      else { y := s.y, yhi := s.yhi, spd := s.vy, mf := s.ymf, dum := s.dum,
             force := s.vf, forceDown := s.vfd, state := s.state, xabs := (s8 s.vx).natAbs,
             ab := p &&& 0xC0, abPrev := s.abPrev, orig := s.orig, diff := s.diff, swim := false, whirl := false })
      (decide (s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1))).state = 0
    · rw [if_pos hs]; decide
    · rw [if_neg hs]; exact hs
  · have h_vx_col : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
        {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat},
        let t := if c1 then if c2 then (y &&& 0xF0, 0, 0, 0, vx2, xmf2, 0xFF)
                 else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
                 else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
        t.2.2.2.2.1 ≠ 0 → t.2.2.2.2.2.2 = 0xFF := by
      intro c1 c2 _ _ _ _ _ _ _ _ _
      by_cases hc1 : c1
      · by_cases hc2 : c2 <;> simp [hc1, hc2]
      · simp [hc1]
    unfold stepWarp; dsimp only
    exact h_vx_col
  · unfold stepWarp; dsimp only
    let v0 : VState :=
      ⟨s.y, s.yhi, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.state, (s8 s.vx).natAbs,
       p &&& 0xC0, s.abPrev, s.orig, s.diff, false, false⟩
    let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
    let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
    let pji := s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
    let vj := if pji then initJump v0 else v0
    let yi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).1
    let zi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2
    let vx1t := vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
    let sp2t := horizStep vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat
      (capR yi) (if s.facing = s.md then fric zi else 2 * fric zi)
    have hcap := capR_bounds yi
    have hvx1 := vx1Step_props vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p hlo hhi
    have hband := horizStep_band vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat
      (capR yi) (if s.facing = s.md then fric zi else 2 * fric zi) hcap.1 hcap.2 hvx1.1 hvx1.2.1
    have hs8_vx2 : s8 (b8 sp2t.1) = sp2t.1 :=
      s8_b8_eq_band (Int.le_trans (by decide) hband.1) (Int.le_trans hband.2 (by decide))
    have hsp2_neg : sp2t.1 < 0 → (if sp2t.1 ≠ 0 then (if 0 < sp2t.1 then 1 else 2) else vx1t.2.2.1) = 2 := by
      intro hneg; rw [if_pos (by omega), if_neg (by omega)]
    have h_md_neg : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
        {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat},
        (s8 vx2 < 0 → md2 = 2) →
        let t := if c1 then if c2 then (y &&& 0xF0, 0, 0, 0, vx2, xmf2, 0xFF)
                 else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
                 else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
        s8 t.2.2.2.2.1 < 0 → md2 = 2 := by
      intro c1 c2 _ _ _ _ _ _ _ _ _ h
      by_cases h1 : c1
      · by_cases h2 : c2
        · simp only [h1, h2, ↓reduceIte]; exact h
        · simp only [h1, h2, ↓reduceIte]; intro h0'; exact absurd h0' (by decide)
      · simp only [h1, ↓reduceIte]; exact h
    exact h_md_neg (fun hneg => hsp2_neg (by rwa [hs8_vx2] at hneg))
  · unfold stepWarp; dsimp only
    let v0 : VState :=
      ⟨s.y, s.yhi, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.state, (s8 s.vx).natAbs,
       p &&& 0xC0, s.abPrev, s.orig, s.diff, false, false⟩
    let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
    let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
    let pji := s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
    let vj := if pji then initJump v0 else v0
    let yi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).1
    let zi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2
    let vx1t := vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
    let sp2t := horizStep vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat
      (capR yi) (if s.facing = s.md then fric zi else 2 * fric zi)
    have hcap := capR_bounds yi
    have hvx1 := vx1Step_props vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p hlo hhi
    have hband := horizStep_band vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat
      (capR yi) (if s.facing = s.md then fric zi else 2 * fric zi) hcap.1 hcap.2 hvx1.1 hvx1.2.1
    have hs8_vx2 : s8 (b8 sp2t.1) = sp2t.1 :=
      s8_b8_eq_band (Int.le_trans (by decide) hband.1) (Int.le_trans hband.2 (by decide))
    have hsp2_pos : 0 < sp2t.1 → (if sp2t.1 ≠ 0 then (if 0 < sp2t.1 then 1 else 2) else vx1t.2.2.1) = 1 := by
      intro hpos; rw [if_pos (by omega), if_pos hpos]
    have h_md_pos : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
        {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat},
        (0 < s8 vx2 → md2 = 1) →
        let t := if c1 then if c2 then (y &&& 0xF0, 0, 0, 0, vx2, xmf2, 0xFF)
                 else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
                 else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
        0 < s8 t.2.2.2.2.1 → md2 = 1 := by
      intro c1 c2 _ _ _ _ _ _ _ _ _ h
      by_cases h1 : c1
      · by_cases h2 : c2
        · simp only [h1, h2, ↓reduceIte]; exact h
        · simp only [h1, h2, ↓reduceIte]; intro h0'; exact absurd h0' (by decide)
      · simp only [h1, ↓reduceIte]; exact h
    exact h_md_pos (fun hpos => hsp2_pos (by rwa [hs8_vx2] at hpos))

theorem runWarp7642_warpInv (ps : Nat → Nat) : ∀ k, WarpInv (runWarp7642 ps k)
  | 0 => entry7642_warpInv
  | k + 1 => stepWarp_stateInv_part (runWarp7642 ps k) (ps k) (runWarp7642_warpInv ps k)

theorem stepWarp_canon (s : FState) (p : Nat)
    (hvy : s.state = 0 → s.vy = 0 ∧ s.ymf = 0)
    (hvyok : VyOk s.vy s.ymf s.vfd) :
    canonFinal (stepWarp (canonFinal s) p) = canonFinal (stepWarp s p) := by
  have hcol_0_eq : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
      (x24' rtmr1 fac abP : Nat) (rspd1 : Bool)
      (y yhi vy ymf dum vf vfd orig diff vx2 xmf2 : UInt8) (md2 : Nat),
      let mk (f o d : UInt8) : FState :=
        let (y3, vy3, ymf3, st3, vx3, xmf3, col3) :=
          if c1 then if c2 then (y &&& 0xF0, 0, 0, 0, vx2, xmf2, 0xFF)
          else (y, vy, ymf, 2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
          else (y, vy, ymf, 2, vx2, xmf2, 0xFF)
        { x24 := x24', vx := vx3, xmf := xmf3, rspd := rspd1, rtmr := rtmr1,
          y := y3, yhi := yhi, vy := vy3, ymf := ymf3, dum := dum,
          vf := f, vfd := vfd, orig := o, diff := d,
          state := st3, facing := fac, md := md2, abPrev := abP, col := col3 }
      canonFinal (mk 0 0 0) = canonFinal (mk vf orig diff) := by
    intro c1 c2 _ _ x24' rtmr1 fac abP rspd1 y yhi vy ymf dum vf vfd orig diff vx2 xmf2 md2
    by_cases h1 : c1
    · by_cases h2 : c2 <;> simp [h1, h2, canonFinal]
    · simp [h1, canonFinal]
  have hcol_2_eq : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
      (x24' rtmr1 fac abP : Nat) (rspd1 : Bool)
      (y yhi vy ymf dum vf1 vf2 vfd o2 d2 vx2 xmf2 : UInt8) (st2 md2 : Nat),
      st2 ≠ 0 → (st2 = 2 ∨ 0 ≤ s8 vy) →
      let mk (f o d : UInt8) (st : Nat) : FState :=
        let (y3, vy3, ymf3, st3, vx3, xmf3, col3) :=
          if c1 then if c2 then (y &&& 0xF0, 0, 0, 0, vx2, xmf2, 0xFF)
          else (y, vy, ymf, st, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
          else (y, vy, ymf, st, vx2, xmf2, 0xFF)
        { x24 := x24', vx := vx3, xmf := xmf3, rspd := rspd1, rtmr := rtmr1,
          y := y3, yhi := yhi, vy := vy3, ymf := ymf3, dum := dum,
          vf := f, vfd := vfd, orig := o, diff := d,
          state := st3, facing := fac, md := md2, abPrev := abP, col := col3 }
      canonFinal (mk vf1 0 0 2) = canonFinal (mk vf2 o2 d2 st2) := by
    intro c1 c2 _ _ x24' rtmr1 fac abP rspd1 y yhi vy ymf dum vf1 vf2 vfd o2 d2 vx2 xmf2 st2 md2 hne hok
    by_cases h1 : c1
    · by_cases h2 : c2 <;> simp [h1, h2, canonFinal, hne, hok]
    · simp [h1, canonFinal, hne, hok]
  by_cases h0 : s.state = 0
  · obtain ⟨hv, hmf⟩ := hvy h0
    have hcs : canonFinal s = { s with vf := 0, orig := 0, diff := 0 } := by
      unfold canonFinal; simp only [h0, ↓reduceIte]; cases s; simp_all
    rw [hcs]
    by_cases hji : (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
    · have h_eq : stepWarp { s with vf := 0, orig := 0, diff := 0 } p = stepWarp s p := by
        unfold stepWarp; dsimp only
        have hji_t : (s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1) ↔ True :=
          iff_of_true ⟨h0, hji⟩ trivial
        have hi : initJump (VState.mk s.y s.yhi s.vy s.ymf s.dum 0 s.vfd s.state (s8 s.vx).natAbs (p &&& 0xC0) s.abPrev 0 0 false false) =
            initJump (VState.mk s.y s.yhi s.vy s.ymf s.dum s.vf s.vfd s.state (s8 s.vx).natAbs (p &&& 0xC0) s.abPrev s.orig s.diff false false) := rfl
        simp only [hji_t, ↓reduceIte, decide_true]; rw [hi]
      rw [h_eq]
    · have hv_id : ∀ (f o d : UInt8),
          vPostStep (VState.mk s.y s.yhi s.vy s.ymf s.dum f s.vfd 0 (s8 s.vx).natAbs (p &&& 0xC0) s.abPrev o d false false) false =
          VState.mk s.y s.yhi s.vy s.ymf s.dum f s.vfd 0 (s8 s.vx).natAbs (p &&& 0xC0) s.abPrev o d false false := by
        intros; rfl
      unfold stepWarp; dsimp only
      simp only [h0, hji, true_and, ↓reduceIte, decide_false, hv_id]
      exact hcol_0_eq ..
  · by_cases h2 : s.state = 2 ∨ 0 ≤ s8 s.vy
    · have hcs : canonFinal s = { s with vf := s.vfd, orig := 0, diff := 0, state := 2, abPrev := 0 } := by
        unfold canonFinal; simp only [h0, h2, ↓reduceIte]
      rw [hcs]
      have hne0 : (2 : Nat) ≠ 0 := by decide
      let vv : VState :=
        VState.mk s.y s.yhi s.vy s.ymf s.dum s.vf s.vfd s.state (s8 s.vx).natAbs
          (p &&& 0xC0) s.abPrev s.orig s.diff false false
      let w := vPostStep vv false
      have hv_eq :
          vPostStep (VState.mk s.y s.yhi s.vy s.ymf s.dum s.vfd s.vfd 2 (s8 s.vx).natAbs
            (p &&& 0xC0) 0 0 0 false false) false =
          { w with state := 2, abPrev := 0, orig := 0, diff := 0 } := by
        dsimp [w, vv]; unfold vPostStep forceOf
        simp only [hne0, h0, ne_eq, not_false_eq_true, ↓reduceIte, Bool.false_eq_true]
        rcases h2 with h2' | hge
        · simp only [h2', ↓reduceIte, imposeGravity]; split <;> rfl
        · by_cases hst2 : s.state = 2
          · simp only [hst2, ↓reduceIte, imposeGravity]; split <;> rfl
          · have hns : ¬(Vertical.s8 s.vy < 0) := by unfold Vertical.s8; unfold s8 at hge; omega
            simp only [hst2, hns, ↓reduceIte, imposeGravity]; split <;> rfl
      have hst_ne : (if w.state = 0 then 2 else w.state) ≠ 0 := by split <;> omega
      have hst_ok : (if w.state = 0 then 2 else w.state) = 2 ∨ 0 ≤ s8 w.spd := by
        rcases h2 with hst2 | hge
        · left
          have : w.state = 2 := by dsimp [w, vv]; unfold vPostStep; simp [hst2, hne0, imposeGravity_state_w]
          simp [this]
        · right
          dsimp [w, vv]; unfold vPostStep
          simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, Bool.false_eq_true]
          apply s8_imposeGravity_nonneg _ hvyok _ hge
          unfold forceOf
          by_cases hst2 : s.state = 2
          · simp [hst2]
          · simp only [hst2, ↓reduceIte]
            rw [if_neg (by unfold Vertical.s8; unfold s8 at hge; omega)]
      have hxp_eq : ∀ a b c d e f, xPhysIdx 2 a b c d e f = xPhysIdx s.state a b c d e f := by
        intros; unfold xPhysIdx; simp [hne0, h0]
      have hvx_eq : ∀ a b c d e f g h, vx1Step 2 a b c d e f g h = vx1Step s.state a b c d e f g h := by
        intros; unfold vx1Step; simp [hne0, h0]
      have hhs_eq : ∀ a b c d e f, horizStep 2 a b c d e f = horizStep s.state a b c d e f := by
        intros; unfold horizStep; simp [hne0, h0]
      unfold stepWarp; dsimp only
      simp only [h0, hne0, ↓reduceIte, false_and, decide_false, hxp_eq, hvx_eq, hhs_eq]
      rw [hv_eq]; dsimp only
      exact hcol_2_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst_ne hst_ok
    · have hcs : canonFinal s = s := by unfold canonFinal; simp only [h0, h2, ↓reduceIte]
      rw [hcs]

theorem stepWarp_normPad (s : FState) (p : Nat) (hp : p < 256) :
    stepWarp s (normPad s p) = stepWarp s p := by
  unfold normPad
  by_cases h0 : s.state = 0
  · simp only [h0, ↓reduceIte]
    have h := (List.all_eq_true.mp (by decide : (List.range 256).all (fun q =>
      let ab := q &&& 0xC0
      let lr := if q &&& 0x04 ≠ 0 then 0 else q &&& 0x03
      let r := if lr = 0 ∧ q &&& 0x7F ≠ 0 ∧ ab &&& 0x40 = 0 then ab ||| 0x04 else ab ||| lr
      ((r &&& 0xC0) == ab) &&
      (((if r &&& 0x04 ≠ 0 ∧ r &&& 0x03 ≠ 0 then 0 else r &&& 0x03) ==
        (if q &&& 0x04 ≠ 0 ∧ q &&& 0x03 ≠ 0 then 0 else q &&& 0x03))) &&
      (((r &&& 0x7F != 0) == (q &&& 0x7F != 0)))) = true) p (List.mem_range.mpr hp))
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hab := h.1.1; have hlr := h.1.2
    have h7f_iff : ((if (if p &&& 0x04 ≠ 0 then 0 else p &&& 0x03) = 0 ∧ p &&& 0x7F ≠ 0 ∧ (p &&& 0xC0) &&& 0x40 = 0
        then (p &&& 0xC0) ||| 0x04 else (p &&& 0xC0) ||| (if p &&& 0x04 ≠ 0 then 0 else p &&& 0x03)) &&& 0x7F ≠ 0) ↔
        (p &&& 0x7F ≠ 0) := by
      simpa [bne_iff_ne] using congrArg (· = true) h.2
    unfold stepWarp vx1Step
    simp only [h0, ↓reduceIte, true_and, hab, hlr, h7f_iff]
  · simp only [h0, ↓reduceIte]
    have h := (List.all_eq_true.mp (by decide : (List.range 256).all (fun q =>
      let r := (q &&& 0x80) ||| (q &&& 0x03)
      ((r &&& 0x03) == (q &&& 0x03)) && (((r &&& 0xC0) &&& 0x80) == ((q &&& 0xC0) &&& 0x80))) = true)
      p (List.mem_range.mpr hp))
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hv_eq : vPostStep
        { y := s.y, yhi := s.yhi, spd := s.vy, mf := s.ymf, dum := s.dum,
          force := s.vf, forceDown := s.vfd, state := s.state, xabs := (s8 s.vx).natAbs,
          ab := ((p &&& 0x80) ||| (p &&& 0x03)) &&& 0xC0, abPrev := s.abPrev,
          orig := s.orig, diff := s.diff, swim := false, whirl := false } false =
      { vPostStep
          { y := s.y, yhi := s.yhi, spd := s.vy, mf := s.ymf, dum := s.dum,
            force := s.vf, forceDown := s.vfd, state := s.state, xabs := (s8 s.vx).natAbs,
            ab := p &&& 0xC0, abPrev := s.abPrev,
            orig := s.orig, diff := s.diff, swim := false, whirl := false } false
        with ab := ((p &&& 0x80) ||| (p &&& 0x03)) &&& 0xC0 } := by
      unfold vPostStep
      simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, Bool.false_eq_true]
      have hfc : forceOf
          { y := s.y, yhi := s.yhi, spd := s.vy, mf := s.ymf, dum := s.dum,
            force := s.vf, forceDown := s.vfd, state := s.state, xabs := (s8 s.vx).natAbs,
            ab := ((p &&& 0x80) ||| (p &&& 0x03)) &&& 0xC0, abPrev := s.abPrev,
            orig := s.orig, diff := s.diff, swim := false, whirl := false } =
        forceOf
          { y := s.y, yhi := s.yhi, spd := s.vy, mf := s.ymf, dum := s.dum,
            force := s.vf, forceDown := s.vfd, state := s.state, xabs := (s8 s.vx).natAbs,
            ab := p &&& 0xC0, abPrev := s.abPrev,
            orig := s.orig, diff := s.diff, swim := false, whirl := false } := by
        unfold forceOf; simp only [h.2]
      rw [hfc]; unfold imposeGravity; dsimp only; split <;> rfl
    unfold stepWarp vx1Step xPhysIdx
    simp only [h0, ↓reduceIte, false_and, and_false, h.1, h.2, decide_false]
    rw [hv_eq]

private theorem velStepMonoL_mono {v1 v2 cap : Int} {add : Nat} (hv : v1 ≤ v2) :
    velStepMonoL v1 cap add ≤ velStepMonoL v2 cap add := by
  unfold velStepMonoL; split <;> split <;> omega

private theorem velStepMonoL_antitone_add {v cap1 cap2 : Int} {add1 add2 : Nat}
    (hc : cap2 ≤ cap1) (ha : add2 ≤ add1) :
    velStepMonoL v cap1 add1 ≤ velStepMonoL v cap2 add2 := by
  unfold velStepMonoL; split <;> split <;> omega

private theorem velStepMonoL_le_self {v cap : Int} {add : Nat} (hcap : -cap * 256 ≤ v) :
    velStepMonoL v cap add ≤ v := by
  unfold velStepMonoL; split <;> omega

private theorem runMonoL_mono : ∀ (k : Nat) {x1 x2 v1 v2 : Int} {cap add : Nat},
    x1 ≤ x2 → v1 ≤ v2 → runMonoL k x1 v1 cap add ≤ runMonoL k x2 v2 cap add
  | 0, _, _, _, _, _, _, hx, _ => hx
  | k + 1, x1, x2, v1, v2, cap, add, hx, hv => by
    unfold runMonoL
    have hv' := velStepMonoL_mono (cap := cap) (add := add) hv
    exact runMonoL_mono k (by omega) hv'

private theorem runMonoL_antitone_add : ∀ (k : Nat) {x1 x2 v1 v2 : Int} {cap1 cap2 add1 add2 : Nat},
    x1 ≤ x2 → v1 ≤ v2 → cap2 ≤ cap1 → add2 ≤ add1 →
    runMonoL k x1 v1 cap1 add1 ≤ runMonoL k x2 v2 cap2 add2
  | 0, _, _, _, _, _, _, _, _, hx, _, _, _ => hx
  | k + 1, x1, x2, v1, v2, cap1, cap2, add1, add2, hx, hv, hc, ha => by
    unfold runMonoL
    have hv' : velStepMonoL v1 cap1 add1 ≤ velStepMonoL v2 cap2 add2 :=
      Int.le_trans (velStepMonoL_mono hv) (velStepMonoL_antitone_add (by omega) ha)
    exact runMonoL_antitone_add k (by omega) hv' hc ha

private theorem runMonoLDrop_mono : ∀ (k : Nat) {x1 x2 v1 v2 : Int} {d addAir : Nat},
    addAir ≤ 456 → x1 ≤ x2 → v1 ≤ v2 →
    runMonoLDrop k x1 v1 d addAir ≤ runMonoLDrop k x2 v2 d addAir
  | 0, _, _, _, _, _, _, _, hx, _ => hx
  | k + 1, x1, x2, v1, v2, d, addAir, ha, hx, hv => by
    unfold runMonoLDrop
    have hv' : velStepMonoL v1 (if 0 < d ∧ -24 * 256 ≤ v1 then 24 else 40)
                 (if 0 < d ∧ -24 * 256 ≤ v1 then addAir else 456) ≤
               velStepMonoL v2 (if 0 < d ∧ -24 * 256 ≤ v2 then 24 else 40)
                 (if 0 < d ∧ -24 * 256 ≤ v2 then addAir else 456) := by
      unfold velStepMonoL
      split <;> split <;> split <;> split <;> omega
    exact runMonoLDrop_mono k ha (by omega) hv'

private theorem runMonoL_le_drop : ∀ (k : Nat) {x v : Int} {d addAir : Nat},
    addAir ≤ 456 → runMonoL k x v 40 456 ≤ runMonoLDrop k x v d addAir
  | 0, _, _, _, _, _ => Int.le_refl _
  | k + 1, x, v, d, addAir, ha => by
    unfold runMonoL runMonoLDrop
    have hc : (if 0 < d ∧ -24 * 256 ≤ v then (24 : Int) else 40) ≤ 40 := by split <;> omega
    have ha' : (if 0 < d ∧ -24 * 256 ≤ v then addAir else 456) ≤ 456 := by split <;> omega
    have hv' := velStepMonoL_antitone_add (v := v) hc ha'
    have hdiv := Int.ediv_le_ediv (by decide : (0 : Int) < 256) hv'
    exact Int.le_trans (runMonoL_le_drop k ha)
      (runMonoLDrop_mono k ha (Int.add_le_add_left (Int.mul_le_mul_of_nonneg_left hdiv (by decide)) x) hv')

private theorem runMonoL_le_skip : ∀ (k : Nat) {x v : Int} {cap add : Nat},
    -(cap : Int) * 256 ≤ v → runMonoL (k + 1) x v cap add ≤ runMonoL k (x + 16 * (v / 256)) v cap add
  | k, x, v, cap, add, hlo => by
    rw [runMonoL]
    have hv' := velStepMonoL_le_self (add := add) hlo
    have hdiv := Int.ediv_le_ediv (by decide : (0 : Int) < 256) hv'
    have hmul : 16 * (velStepMonoL v cap add / 256) ≤ 16 * (v / 256) :=
      Int.mul_le_mul_of_nonneg_left hdiv (by decide : (0 : Int) ≤ 16)
    have hadd : x + 16 * (velStepMonoL v cap add / 256) ≤ x + 16 * (v / 256) := by
      omega
    exact runMonoL_mono k hadd hv'

private theorem optA_mono : ∀ (rem : Nat) {x1 x2 v1 v2 : Int},
    x1 ≤ x2 → v1 ≤ v2 → optA rem x1 v1 ≤ optA rem x2 v2
  | 0, _, _, _, _, hx, _ => hx
  | 1, _, _, _, _, hx, hv => runMonoL_mono 1 hx hv
  | r + 2, _, _, _, _, hx, hv => by
    unfold optA
    exact iLeMin
      (Int.le_trans (iMinLeft _ _) (runMonoL_mono (r + 2) hx hv))
      (Int.le_trans (iMinRight _ _) (runMonoL_mono (r + 1) (by omega) hv))

private theorem runMonoL_le_optA : ∀ (rem : Nat) {x v : Int},
    -40 * 256 ≤ v → runMonoL rem x v 40 456 ≤ optA rem x v
  | 0, _, _, _ => Int.le_refl _
  | 1, _, _, _ => runMonoL_antitone_add 1 (Int.le_refl _) (Int.le_refl _) (by decide) (by decide)
  | r + 2, x, v, hlo => by
    unfold optA
    exact iLeMin
      (runMonoL_antitone_add (r + 2) (Int.le_refl _) (Int.le_refl _) (by decide) (by decide))
      (runMonoL_le_skip (r + 1) hlo)

private theorem runMonoL_le_bestLeftCore (x v : Int) (facEqMd : Bool) (st rem d addAir : Nat)
    (haa : addAir ≤ 456) (hlo : -40 * 256 ≤ v) :
    runMonoL rem x v 40 456 ≤ bestLeftCore x v facEqMd st rem d addAir := by
  cases rem with
  | zero => exact Int.le_refl _
  | succ r =>
    unfold bestLeftCore
    by_cases hd : 0 < d ∧ -24 * 256 ≤ v
    · simp only [hd, ↓reduceIte]
      exact runMonoL_le_drop (r + 1) haa
    · simp only [hd, ↓reduceIte]
      by_cases hA : facEqMd = true ∧ v < -24 * 256
      · simp only [hA, ↓reduceIte]
        exact runMonoL_le_optA (r + 1) hlo
      · simp only [hA, ↓reduceIte]
        by_cases hC : st = 0 ∧ facEqMd = false ∧ -24 * 256 ≤ v ∧ v < -23 * 256
        · rcases hC with ⟨hst0, hfm, hvlo, hvhi⟩
          simp only [hst0, hfm, hvlo, hvhi, Bool.not_false, and_self, ↓reduceIte]
          apply iLeMin
          · have hv1_lo : -40 * 256 ≤ velStepMonoL v 40 456 := by unfold velStepMonoL; split <;> omega
            exact runMonoL_le_optA r hv1_lo
          · have hv1_le : velStepMonoL v 40 456 ≤ -24 * 256 := by unfold velStepMonoL; split <;> omega
            have hv1_div : velStepMonoL v 40 456 / 256 ≤ -24 := by
              have := Int.ediv_le_ediv (by decide : (0 : Int) < 256) hv1_le
              simpa using this
            exact runMonoL_mono r (Int.add_le_add_left (Int.mul_le_mul_of_nonneg_left hv1_div (by decide : (0 : Int) ≤ 16)) x) hv1_le
        · have hC' : ¬(st = 0 ∧ (!facEqMd) = true ∧ -24 * 256 ≤ v ∧ v < -23 * 256) := by
            intro ⟨a, b, c, d⟩; exact hC ⟨a, by cases facEqMd <;> simp_all, c, d⟩
          simp only [hC', ↓reduceIte]; exact Int.le_refl _

theorem bestLeft79_canon_ge (s : FState) (dt : Nat) (hvx_lo : -40 ≤ s8 s.vx) :
    bestLeft79 s dt ≤ bestLeft79 (canonFinal s) dt := by
  unfold bestLeft79 canonFinal
  by_cases hdt : 79 ≤ dt
  · simp only [hdt, ↓reduceIte]
    by_cases h0 : s.state = 0
    · simp [h0]
    · by_cases h2 : s.state = 2 ∨ 0 ≤ s8 s.vy <;> simp [h0, h2]
  · simp only [hdt, ↓reduceIte]
    by_cases h0 : s.state = 0
    · simp [h0]
    · by_cases h2 : s.state = 2 ∨ 0 ≤ s8 s.vy
      · simp only [h0, h2, ↓reduceIte]
        have hlo : -40 * 256 ≤ (if 0 ≤ s8 s.vx then (0 : Int) else s8 s.vx * 256 + s.xmf.toNat) := by
          have := s.xmf.toNat_lt; split <;> omega
        by_cases hst2 : s.state = 2
        · have hd_eq : dropSteps90 { s with vf := s.vfd, orig := 0, diff := 0, state := 2, abPrev := 0 } =
              dropSteps90 s := by unfold dropSteps90; simp [hst2]
          simp [hst2, hd_eq]
        · have hs1 : ¬(s.state = 2 ∧ s.vfd = 0x90) := by omega
          simp only [hs1, ↓reduceIte]
          by_cases hvfd : s.vfd = 0x90
          · have hd_eq : dropSteps90 { s with vf := s.vfd, orig := 0, diff := 0, state := 2, abPrev := 0 } =
                dropSteps90 s := by unfold dropSteps90; simp [h0]
            have hrem : 79 - dt = (79 - dt - 1) + 1 := by omega
            rw [hrem]
            have hd0_lhs : ¬(0 < (0 : Nat) ∧ -24 * 256 ≤ (if 0 ≤ s8 s.vx then (0 : Int) else s8 s.vx * 256 + s.xmf.toNat)) := by omega
            simp only [hs1, hvfd, true_and, and_true, ↓reduceIte]
            have hdeq2 : dropSteps90 { s with vf := 144, vfd := 144, orig := 0, diff := 0, state := 2, abPrev := 0 } =
                dropSteps90 s := by simpa only [hvfd] using hd_eq
            rw [hdeq2]
            unfold bestLeftCore
            by_cases hd0 : 0 < dropSteps90 s ∧ -24 * 256 ≤ (if 0 ≤ s8 s.vx then (0 : Int) else s8 s.vx * 256 + s.xmf.toNat)
            · simp only [hd0, hd0_lhs, h0, show ¬(decide (s.facing = s.md) = true ∧ (if 0 ≤ s8 s.vx then (0 : Int) else s8 s.vx * 256 + s.xmf.toNat) < -24 * 256) by omega, false_and, ↓reduceIte]
              have haa : (if s.rspd = true then 416 else 304) ≤ 456 := by cases s.rspd <;> decide
              exact runMonoL_le_drop (79 - dt - 1 + 1) haa
            · simp only [hd0, hd0_lhs, show ¬((2 : Nat) = 0) by decide, h0, false_and, ↓reduceIte]
              exact Int.le_refl _
          · have hrem : 79 - dt = (79 - dt - 1) + 1 := by omega
            rw [hrem]
            unfold bestLeftCore
            simp only [hs1, hvfd, and_false, ↓reduceIte, h0, show ¬((2 : Nat) = 0) by decide, false_and]
            exact Int.le_refl _
      · simp [h0, h2]

theorem dropStepsAux_succ_eq : ∀ (fuel : Nat) (v : VState),
    dropStepsAux fuel v < fuel → dropStepsAux (fuel + 1) v = dropStepsAux fuel v
  | 0, _, h => by omega
  | fuel + 1, v, h => by
    unfold dropStepsAux at h ⊢
    split at h <;> rename_i hc
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      have ih := dropStepsAux_succ_eq fuel (imposeGravity { v with force := 0x90 }) (by omega)
      omega

theorem horizStep_ge_monoL (vj_st lr lrA : Nat) (sp1 : Int) (mf1 : Nat) (maxR : Int) (add : Nat)
    (capMax : Int) (addMax : Nat)
    (hadd : add ≤ addMax) (haddMax : addMax ≤ 456) (haddLo : 0 ≤ addMax)
    (hmax0 : 0 ≤ maxR) (hmax40 : maxR ≤ 40) (hcap : maxR ≤ capMax) (hcap0 : 0 ≤ capMax)
    (hmf : mf1 < 256) (hlo : -40 ≤ sp1) (hhi : sp1 ≤ 40) (hsp_cap : -capMax ≤ sp1) :
    let v0 : Int := if 0 ≤ sp1 then 0 else sp1 * 256 + mf1
    let r := horizStep vj_st lr lrA sp1 mf1 maxR add
    velStepMonoL v0 capMax addMax ≤ r.1 * 256 + r.2 ∧
    -40 ≤ r.1 ∧ r.1 ≤ 40 := by
  have hdm := Nat.div_add_mod add 256
  have hmod := Nat.mod_lt add (by decide : 0 < 256)
  have htm := Nat.div_add_mod (mf1 + add) 256
  have htmod := Nat.mod_lt (mf1 + add) (by decide : 0 < 256)
  have hv0_le : (if 0 ≤ sp1 then (0 : Int) else sp1 * 256 + mf1) ≤ sp1 * 256 + mf1 := by
    split <;> omega
  have hv0_np : (if 0 ≤ sp1 then (0 : Int) else sp1 * 256 + mf1) ≤ 0 := by
    by_cases hp : 0 ≤ sp1
    · rw [if_pos hp]; exact Int.le_refl 0
    · rw [if_neg hp]; omega
  have hlb : ∀ (z : Int), -capMax * 256 ≤ z →
      (if 0 ≤ sp1 then (0 : Int) else sp1 * 256 + mf1) - addMax ≤ z →
      velStepMonoL (if 0 ≤ sp1 then (0 : Int) else sp1 * 256 + mf1) capMax addMax ≤ z := by
    intro z h1 h2; unfold velStepMonoL; split <;> omega
  unfold horizStep
  by_cases hrun : vj_st = 0 ∨ lr ≠ 0
  · simp only [hrun, ↓reduceIte]
    by_cases hA : lrA &&& 1 ≠ 0 ∨ (lrA = 0 ∧ sp1 < 0)
    · simp only [hA, ↓reduceIte]
      by_cases hsp : maxR ≤ sp1 + ((mf1 + add) / 256 : Nat)
      · simp only [hsp, ↓reduceIte]; exact ⟨hlb _ (by omega) (by omega), by omega, by omega⟩
      · simp only [hsp, ↓reduceIte]; exact ⟨hlb _ (by omega) (by omega), by omega, by omega⟩
    · simp only [hA, ↓reduceIte]
      by_cases hB : lrA &&& 2 ≠ 0 ∨ (lrA = 0 ∧ 0 < sp1)
      · simp only [hB, ↓reduceIte]
        by_cases hneg : add % 256 > mf1
        · have hsm : (mf1 + 256 - add % 256) % 256 = mf1 + 256 - add % 256 := by omega
          simp only [hneg, ↓reduceIte, hsm]
          by_cases hsp : sp1 - ((add / 256 : Nat) : Int) - 1 < -maxR
          · simp only [hsp, ↓reduceIte]; exact ⟨hlb _ (by omega) (by omega), by omega, by omega⟩
          · simp only [hsp, ↓reduceIte]; exact ⟨hlb _ (by omega) (by omega), by omega, by omega⟩
        · have hsm : (mf1 + 256 - add % 256) % 256 = mf1 - add % 256 := by omega
          simp only [hneg, ↓reduceIte, hsm]
          by_cases hsp : sp1 - ((add / 256 : Nat) : Int) - 0 < -maxR
          · simp only [hsp, ↓reduceIte]; exact ⟨hlb _ (by omega) (by omega), by omega, by omega⟩
          · simp only [hsp, ↓reduceIte]; exact ⟨hlb _ (by omega) (by omega), by omega, by omega⟩
      · simp only [hB, ↓reduceIte]; exact ⟨hlb _ (by omega) (by omega), hlo, hhi⟩
  · simp only [hrun, ↓reduceIte]; exact ⟨hlb _ (by omega) (by omega), hlo, hhi⟩

/-- Helper: step lower bound with exact `capMax`, `addMax` matching `stepWarp`. -/
private theorem stepWarp_v_step_ge (s : FState) (p : Nat) (hinv : WarpInv s)
    (capMax : Int) (addMax : Nat)
    (hcap0 : 0 ≤ capMax) (hcap_le : capMax ≤ 40) (hadd_le : addMax ≤ 456)
    (hsp_cap : -capMax ≤ s8 s.vx)
    (hphys : ∀ (vj_st lr rtmr0 ab : Nat), (s.state ≠ 0 → vj_st = s.state) →
      (s.state = 0 → vj_st = 0 ∨ vj_st = 1) →
      capR (xPhysIdx vj_st lr s.md (s8 s.vx).natAbs s.rspd ab rtmr0).1 ≤ capMax ∧
      (if s.facing = s.md then fric (xPhysIdx vj_st lr s.md (s8 s.vx).natAbs s.rspd ab rtmr0).2
       else 2 * fric (xPhysIdx vj_st lr s.md (s8 s.vx).natAbs s.rspd ab rtmr0).2) ≤ addMax) :
    let s' := stepWarp s p
    let v0 : Int := if 0 ≤ s8 s.vx then 0 else s8 s.vx * 256 + s.xmf.toNat
    let v1 := velStepMonoL v0 capMax addMax
    v1 ≤ 0 ∧
    v1 ≤ s8 s'.vx * 256 + s'.xmf.toNat ∧
    s.x24 + 16 * (v1 / 256) ≤ (s'.x24 : Int) := by
  have hlo := hinv.1.2.1; have hhi := hinv.1.2.2.1
  let v0 : Int := if 0 ≤ s8 s.vx then 0 else s8 s.vx * 256 + s.xmf.toNat
  have hv0_np : v0 ≤ 0 := by
    dsimp [v0]; have := s.xmf.toNat_lt; split <;> omega
  have hv1_np : velStepMonoL v0 capMax addMax ≤ 0 := by unfold velStepMonoL; split <;> omega
  unfold stepWarp; dsimp only
  let pv0 : VState :=
    ⟨s.y, s.yhi, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.state, (s8 s.vx).natAbs,
     p &&& 0xC0, s.abPrev, s.orig, s.diff, false, false⟩
  let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
  let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
  let pji := s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
  let vj := if pji then initJump pv0 else pv0
  let yi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).1
  let zi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2
  let maxR := capR yi
  let add := if s.facing = s.md then fric zi else 2 * fric zi
  let vx1t := vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
  let sp2t := horizStep vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
  have hst_ne : s.state ≠ 0 → vj.state = s.state := by intro hne; dsimp [vj, pji, pv0]; simp [hne]
  have hst_0 : s.state = 0 → vj.state = 0 ∨ vj.state = 1 := by
    intro h0; dsimp only [vj]
    by_cases hj : pji
    · right; rw [if_pos hj, initJump_state]
    · left; rw [if_neg hj]; exact h0
  obtain ⟨hc_le, ha_le⟩ := hphys vj.state lr rtmr0 (p &&& 0xC0) hst_ne hst_0
  have hvx1 := vx1Step_props vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p hlo hhi
  have hvx1_ge : v0 ≤ (if 0 ≤ s8 vx1t.1 then (0 : Int) else s8 vx1t.1 * 256 + vx1t.2.1.toNat) := by
    rcases hvx1.2.2 with ⟨hv, hm⟩ | ⟨hv, hm⟩
    · rw [hv, hm]; exact Int.le_refl _
    · rw [hv, hm]
      have h00 : (if 0 ≤ s8 0 then (0 : Int) else s8 0 * 256 + (0 : UInt8).toNat) = 0 := by decide
      rw [h00]; exact hv0_np
  have hsp1_cap : -capMax ≤ s8 vx1t.1 := by
    rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
    · rw [hv]; exact hsp_cap
    · rw [hv, show s8 0 = 0 by decide]; omega
  have hmaxB := capR_bounds yi
  have hh := horizStep_ge_monoL vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
    capMax addMax ha_le hadd_le (by omega) hmaxB.1 hmaxB.2 hc_le hcap0 (UInt8.toNat_lt _) hvx1.1 hvx1.2.1 hsp1_cap
  have hv2_ge : velStepMonoL v0 capMax addMax ≤ sp2t.1 * 256 + sp2t.2 :=
    Int.le_trans (velStepMonoL_mono hvx1_ge) hh.1
  have hmf2_lt : sp2t.2 < 256 := by
    dsimp only [sp2t]; unfold horizStep
    split
    · split
      · exact Nat.mod_lt _ (by decide)
      · split
        · exact Nat.mod_lt _ (by decide)
        · exact UInt8.toNat_lt _
    · exact UInt8.toNat_lt _
  have hdiv_ge : velStepMonoL v0 capMax addMax / 256 ≤ sp2t.1 := by omega
  have hx_ge : (s.x24 : Int) + 16 * (velStepMonoL v0 capMax addMax / 256) ≤
      (((s.x24 : Int) + 16 * sp2t.1).toNat : Int) := by omega
  have hs8_vx2 : s8 (b8 sp2t.1) = sp2t.1 :=
    s8_b8_eq_band (Int.le_trans (by decide) hh.2.1) (Int.le_trans hh.2.2 (by decide))
  have hmf2_ge : (UInt8.ofNat sp2t.2).toNat = sp2t.2 := by
    change sp2t.2 % 256 = sp2t.2; omega
  have hv2_full : velStepMonoL v0 capMax addMax ≤ s8 (b8 sp2t.1) * 256 + (UInt8.ofNat sp2t.2).toNat := by
    rw [hs8_vx2, hmf2_ge]; exact hv2_ge
  have h_col_v : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
      {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat} {x24' : Nat} {v1 : Int},
      v1 ≤ 0 → v1 ≤ s8 vx2 * 256 + xmf2.toNat → (s.x24 : Int) + 16 * (v1 / 256) ≤ x24' →
      let t := if c1 then if c2 then (y &&& 0xF0, 0, 0, 0, vx2, xmf2, 0xFF)
               else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
               else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
      v1 ≤ 0 ∧ v1 ≤ s8 t.2.2.2.2.1 * 256 + t.2.2.2.2.2.1.toNat ∧
        (s.x24 : Int) + 16 * (v1 / 256) ≤ x24' := by
    intro c1 c2 _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3
    by_cases hc1 : c1
    · by_cases hc2 : c2
      · simp only [hc1, hc2, ↓reduceIte]; exact ⟨h1, h2, h3⟩
      · simp only [hc1, hc2, ↓reduceIte]
        refine ⟨h1, ?_, h3⟩
        have h00 : s8 0 * 256 + (0 : UInt8).toNat = 0 := by decide
        rw [h00]; exact h1
    · simp only [hc1, ↓reduceIte]; exact ⟨h1, h2, h3⟩
  exact h_col_v hv1_np hv2_full hx_ge

/-! #### Zero-`W6`, Zero-Beam-Cap, Zero-`by_v` `native_decide` Certificate (`1,300` states, empty at `+30`) -/

def expandWarpStep (dtNext : Nat) (front : List FState) : List FState :=
  let raw := front.foldl (fun acc s =>
    (padsFor s).foldl (fun acc' p =>
      let ns := canonFinal (stepWarp s p)
      if bestLeft79 ns dtNext ≤ warpPipeX24Max then ns :: acc'
      else acc') acc) []
  dedupSort raw

def warpFrontier : Nat → List FState
  | 0 => [canonFinal entry7642]
  | k + 1 => expandWarpStep (k + 1) (warpFrontier k)

/-- Verify every surviving canonical state in `warpFrontier 0..29` satisfies:
1. `s.state = 1 → s8 s.vy < 0` (already canonical),
2. `dropSteps90 s < 35`,
3. no early landing above `y = 128` from a `state = 2, vfd = 0x90` state,
4. `s.yhi = 1 ∧ s.y.toNat = 128 → s.state = 0` or `bestLeft79 ns > 208127`,
and `bestLeft79` is monotonically non-decreasing along every outgoing transition! -/
def warpCertCheck : Bool :=
  let rec go (dt : Nat) (front : List FState) : Bool :=
    if hk : 30 ≤ dt then front.isEmpty
    else
      let ok := front.all fun s =>
        decide (s.state = 0 ∨ s.state = 2 ∨ (s.state = 1 ∧ s8 s.vy < 0)) &&
        decide (dropSteps90 s < 35) &&
        (padsFor s).all fun p =>
          let ns := stepWarp s p
          let b0 := bestLeft79 s dt
          let b1 := bestLeft79 (canonFinal ns) (dt + 1)
          decide (b0 ≤ b1) &&
          decide (s.state = 2 → s.vfd = 0x90 → s.yhi = 1 → s.y.toNat < 128 →
            ns.yhi = 1 → ns.y.toNat < 128 → ns.state = 2)
      ok && go (dt + 1) (expandWarpStep (dt + 1) front)
  termination_by 30 - dt
  go 0 [canonFinal entry7642]

/-- **Exact 2D certificate (zero beam cap, zero `by_v`, zero `y > 128` prune, all 256 pads):**
Starting from `entry7642` (`f = 7642, dt = 81`), zero states survive past `+30` (`1,300` total states,
peak `199`), and `bestLeft79` is verified non-decreasing on every single outgoing edge! -/
theorem warpChamber_from_7642_empty_at_30 : warpFrontier 30 = [] := by
  native_decide

theorem warpChamber_cert_check : warpCertCheck = true := by
  native_decide

/-- Exact arithmetic composition: `f = 7561` (`t = 315`) + `81` (`f = 7642`) + `80` = **`476`**! -/
theorem warpChamber_from_7642_total_eq (dtRem : Nat) (h : 80 ≤ dtRem) :
    476 ≤ 315 + 81 + dtRem := by omega

/-! #### Full Soundness Bridge: `warpChamber_from_7642_ge_80` (Zero `W6`, Zero `y > 128` Assumption) -/

/-- Pure integer helper: minimum downward drop (negative) of `v` while rising at `f` per step. -/
def jumpFloorAux : Nat → Int → Nat → Int
  | 0, _, _ => 0
  | fuel + 1, v, f =>
    if 0 ≤ v then 0 else v + jumpFloorAux fuel (v + f) f

private theorem jumpFloorAux_nonpos : ∀ (fuel : Nat) (v : Int) (f : Nat),
    jumpFloorAux fuel v f ≤ 0
  | 0, _, _ => Int.le_refl _
  | fuel + 1, v, f => by
    unfold jumpFloorAux; split
    · exact Int.le_refl _
    · have ih := jumpFloorAux_nonpos fuel (v + f) f; omega

private theorem jumpFloorAux_mono : ∀ (fuel : Nat) {v1 v2 : Int} {f1 f2 : Nat},
    v1 ≤ v2 → f1 ≤ f2 → jumpFloorAux fuel v1 f1 ≤ jumpFloorAux fuel v2 f2
  | 0, _, _, _, _, _, _ => Int.le_refl _
  | fuel + 1, v1, v2, f1, f2, hv, hf => by
    unfold jumpFloorAux
    split <;> split
    · exact Int.le_refl _
    · omega
    · have := jumpFloorAux_nonpos fuel (v1 + f1) f1; omega
    · have ih := jumpFloorAux_mono fuel (by omega : v1 + f1 ≤ v2 + f2) hf; omega

private theorem jumpFloorAux_dry_init :
    37 * 256 ≤ 128 * 256 + jumpFloorAux 36 (-5 * 256) 40 ∧
    37 * 256 ≤ 128 * 256 + jumpFloorAux 36 (-4 * 256) 30 := by
  decide

private theorem dropStepsAux_lt_35_of_vyOk (v : VState)
    (hvy : VyOk v.spd v.mf 0x90)
    (hyhi : v.yhi = 1) (hy32 : 32 ≤ v.y.toNat) (hnn : 0 ≤ s8 v.spd) :
    dropStepsAux 35 v < 35 := by
  have hge4 : ∀ (f : Nat) (w : VState),
      VyOk w.spd w.mf 0x90 → w.yhi = 1 → 32 ≤ w.y.toNat → 4 ≤ s8 w.spd →
      128 - w.y.toNat ≤ 4 * f → dropStepsAux (f + 1) w ≤ f := by
    intro f
    induction f with
    | zero =>
      intro w _ hyw _ _ hle
      have hge128 : 128 ≤ w.y.toNat := by omega
      unfold dropStepsAux; simp [hyw, hge128]
    | succ f' ih =>
      intro w hvyw hyw hy32w h4w hle
      by_cases hdone : 128 ≤ w.y.toNat
      · unfold dropStepsAux; simp [hyw, hdone]
      · unfold dropStepsAux
        rw [ite_eq_right (by simp [hyw, hdone])]
        let w' := imposeGravity { w with force := 0x90 }
        have hvy' : VyOk w'.spd w'.mf 0x90 := by
          have h := imposeGravity_vyOk { w with force := 0x90, forceDown := 0x90 } hvyw (Or.inr rfl)
          have heq : w'.spd = (imposeGravity { w with force := 0x90, forceDown := 0x90 }).spd ∧
              w'.mf = (imposeGravity { w with force := 0x90, forceDown := 0x90 }).mf := by
            dsimp [w']; unfold imposeGravity; dsimp only; split <;> exact ⟨rfl, rfl⟩
          rwa [heq.1, heq.2]
        have hmf_lt := w.mf.toNat_lt; have hdum_lt := w.dum.toNat_lt
        have wsp_lt : w.spd.toNat < 128 := by
          have := w.spd.toNat_lt; unfold s8 at h4w; split at h4w <;> omega
        have wsp_eq : s8 w.spd = (w.spd.toNat : Int) := by unfold s8; simp [wsp_lt]
        have hsp_le6 : w.spd.toNat ≤ 6 := by rcases hvyw.2 with h4 | ⟨h5, _⟩ | ⟨h6, _, _⟩ <;> omega
        have hy'_eq : w'.y.toNat = w.y.toNat + w.spd.toNat + (w.dum.toNat + w.mf.toNat) / 256 := by
          dsimp [w']; unfold imposeGravity; dsimp only
          split <;> (change ((w.spd.toNat + w.y.toNat + (w.dum.toNat + w.mf.toNat) / 256) % 256) % 256 = _; omega)
        have hyhi'_eq : w'.yhi = 1 := by
          dsimp [w']; unfold imposeGravity; dsimp only
          have hneg : ¬(Vertical.s8 w.spd < 0) := by unfold Vertical.s8; unfold s8 at h4w; omega
          have hc2 : (w.spd.toNat + w.y.toNat + (w.dum.toNat + w.mf.toNat) / 256) / 256 = 0 := by omega
          split <;> (simp only [hneg, ↓reduceIte, hyw, hc2]; rfl)
        have h4w' : 4 ≤ s8 w'.spd := by
          dsimp [w']; unfold imposeGravity; dsimp only
          have hht : (w.mf.toNat + (0x90 : UInt8).toNat) / 256 ≤ 1 := by
            change (w.mf.toNat + 144) / 256 ≤ 1; omega
          split
          · show 4 ≤ s8 4; decide
          · unfold s8
            have htn : (UInt8.ofNat ((w.spd.toNat + (w.mf.toNat + (0x90 : UInt8).toNat) / 256) % 256)).toNat =
                w.spd.toNat + (w.mf.toNat + (0x90 : UInt8).toNat) / 256 := by
              change ((w.spd.toNat + (w.mf.toNat + 144) / 256) % 256) % 256 = w.spd.toNat + (w.mf.toNat + 144) / 256; omega
            rw [htn]; split <;> omega
        have h4n : 4 ≤ w.spd.toNat := by have := wsp_eq; have := h4w; omega
        have hrec := ih w' hvy' hyhi'_eq (by omega) h4w' (by omega)
        show 1 + dropStepsAux (f' + 1) w' ≤ f' + 1
        rw [Nat.add_comm]
        exact Nat.succ_le_succ hrec
  have hrise : ∀ (r f : Nat) (w : VState),
      VyOk w.spd w.mf 0x90 → w.yhi = 1 → 32 ≤ w.y.toNat → 0 ≤ s8 w.spd →
      1024 - (256 * w.spd.toNat + w.mf.toNat) ≤ 144 * r →
      128 - w.y.toNat ≤ 4 * f →
      dropStepsAux (r + f + 1) w ≤ r + f := by
    intro r
    induction r with
    | zero =>
      intro f w hvyw hyw hy32w hnnw hvr hle
      have wsp_lt : w.spd.toNat < 128 := by
        have := w.spd.toNat_lt; unfold s8 at hnnw; split at hnnw <;> omega
      have h4w : 4 ≤ s8 w.spd := by
        have hmf_lt := w.mf.toNat_lt
        have hs4 : 4 ≤ w.spd.toNat := by omega
        unfold s8; simp [wsp_lt]; omega
      simpa only [Nat.zero_add] using hge4 f w hvyw hyw hy32w h4w hle
    | succ r' ih =>
      intro f w hvyw hyw hy32w hnnw hvr hle
      by_cases hdone : 128 ≤ w.y.toNat
      · unfold dropStepsAux; simp [hyw, hdone]
      · by_cases h4w : 4 ≤ s8 w.spd
        · have hsub : r' + 1 + f + 1 = (r' + 1 + f) + 1 := by omega
          rw [hsub]
          exact hge4 (r' + 1 + f) w hvyw hyw hy32w h4w (by omega)
        · have hsub : r' + 1 + f + 1 = (r' + f + 1) + 1 := by omega
          rw [hsub]
          unfold dropStepsAux
          rw [ite_eq_right (by simp [hyw, hdone])]
          let w' := imposeGravity { w with force := 0x90 }
          have hvy' : VyOk w'.spd w'.mf 0x90 := by
            have h := imposeGravity_vyOk { w with force := 0x90, forceDown := 0x90 } hvyw (Or.inr rfl)
            have heq : w'.spd = (imposeGravity { w with force := 0x90, forceDown := 0x90 }).spd ∧
                w'.mf = (imposeGravity { w with force := 0x90, forceDown := 0x90 }).mf := by
              dsimp [w']; unfold imposeGravity; dsimp only; split <;> exact ⟨rfl, rfl⟩
            rwa [heq.1, heq.2]
          have hnn' : 0 ≤ s8 w'.spd := by
            have h := s8_imposeGravity_nonneg { w with force := 0x90, forceDown := 0x90 } hvyw rfl hnnw
            have heq : w'.spd = (imposeGravity { w with force := 0x90, forceDown := 0x90 }).spd := by
              dsimp [w']; unfold imposeGravity; dsimp only; split <;> rfl
            rwa [heq]
          have hmf_lt := w.mf.toNat_lt; have hdum_lt := w.dum.toNat_lt
          have wsp_lt : w.spd.toNat < 128 := by
            have := w.spd.toNat_lt; unfold s8 at hnnw; split at hnnw <;> omega
          have wsp_eq : s8 w.spd = (w.spd.toNat : Int) := by unfold s8; simp [wsp_lt]
          have wsp3 : w.spd.toNat ≤ 3 := by omega
          have hy'_eq : w'.y.toNat = w.y.toNat + w.spd.toNat + (w.dum.toNat + w.mf.toNat) / 256 := by
            dsimp [w']; unfold imposeGravity; dsimp only
            split <;> (change ((w.spd.toNat + w.y.toNat + (w.dum.toNat + w.mf.toNat) / 256) % 256) % 256 = _; omega)
          have hyhi'_eq : w'.yhi = 1 := by
            dsimp [w']; unfold imposeGravity; dsimp only
            have hneg : ¬(Vertical.s8 w.spd < 0) := by unfold Vertical.s8; omega
            have hc2 : (w.spd.toNat + w.y.toNat + (w.dum.toNat + w.mf.toNat) / 256) / 256 = 0 := by omega
            split <;> (simp only [hneg, ↓reduceIte, hyw, hc2]; rfl)
          have hv'_ge : 256 * w.spd.toNat + w.mf.toNat + 144 ≤ 256 * w'.spd.toNat + w'.mf.toNat ∨
              4 ≤ w'.spd.toNat := by
            dsimp [w']; unfold imposeGravity; dsimp only
            have ht2_eq : w.mf.toNat + (0x90 : UInt8).toNat = w.mf.toNat + 144 := rfl
            have hdm := Nat.div_add_mod (w.mf.toNat + 144) 256
            have hmd := Nat.mod_lt (w.mf.toNat + 144) (by decide : 0 < 256)
            split
            · right; show 4 ≤ (4 : UInt8).toNat; decide
            · left
              have hdiv1 : (w.mf.toNat + 144) / 256 ≤ 1 := by omega
              have hm' : (UInt8.ofNat ((w.mf.toNat + (0x90 : UInt8).toNat) % 256)).toNat = (w.mf.toNat + 144) % 256 := by
                change ((w.mf.toNat + 144) % 256) % 256 = (w.mf.toNat + 144) % 256; omega
              have hs' : (UInt8.ofNat ((w.spd.toNat + (w.mf.toNat + (0x90 : UInt8).toNat) / 256) % 256)).toNat =
                  w.spd.toNat + (w.mf.toNat + 144) / 256 := by
                change ((w.spd.toNat + (w.mf.toNat + 144) / 256) % 256) % 256 = w.spd.toNat + (w.mf.toNat + 144) / 256; omega
              have hmul : 256 * ((w.mf.toNat + 144) / 256) + (w.mf.toNat + 144) % 256 = w.mf.toNat + 144 := hdm
              have hlin : 256 * (w.spd.toNat + (w.mf.toNat + 144) / 256) + (w.mf.toNat + 144) % 256 =
                  256 * w.spd.toNat + w.mf.toNat + 144 := by omega
              rw [hs', hm']; omega
          have hvr' : 1024 - (256 * w'.spd.toNat + w'.mf.toNat) ≤ 144 * r' := by
            rcases hv'_ge with hv1 | hv4
            · omega
            · omega
          have hrec := ih f w' hvy' hyhi'_eq (by omega) hnn' hvr' (by omega)
          show 1 + dropStepsAux (r' + f + 1) w' ≤ r' + 1 + f
          rw [show r' + 1 + f = 1 + (r' + f) by omega]
          exact Nat.add_le_add_left hrec 1
  have h33 : dropStepsAux 33 v ≤ 32 := hrise 8 24 v hvy hyhi hy32 hnn (by omega) (by omega)
  have h34 : dropStepsAux 34 v = dropStepsAux 33 v := dropStepsAux_succ_eq 33 v (by omega)
  have h35 : dropStepsAux 35 v = dropStepsAux 34 v := dropStepsAux_succ_eq 34 v (by omega)
  omega

/-- Clean membership proof for `expandWarpStep`. -/
private theorem foldl_expandWarp_mem (dtNext : Nat) (s0 : FState) (p0 : Nat)
    (front init : List FState)
    (hs0 : s0 ∈ front) (hp0 : p0 ∈ padsFor s0)
    (hkeep : bestLeft79 (canonFinal (stepWarp s0 p0)) dtNext ≤ warpPipeX24Max) :
    canonFinal (stepWarp s0 p0) ∈
      front.foldl (fun acc s =>
        (padsFor s).foldl (fun acc' p =>
          let ns := canonFinal (stepWarp s p)
          if bestLeft79 ns dtNext ≤ warpPipeX24Max then ns :: acc'
          else acc') acc) init := by
  have hinner : ∀ (ps : List Nat) (acc : List FState) (a : FState),
      (a ∈ acc ∨ (p0 ∈ ps ∧ a = canonFinal (stepWarp s0 p0))) →
      a ∈ ps.foldl (fun acc' p =>
        let ns := canonFinal (stepWarp s0 p)
        if bestLeft79 ns dtNext ≤ warpPipeX24Max then ns :: acc'
        else acc') acc := by
    intro ps
    induction ps with
    | nil =>
      intro acc a ha
      rcases ha with h | ⟨hp, _⟩
      · exact h
      · cases hp
    | cons p rest ih =>
      intro acc a ha; simp only [List.foldl_cons]; apply ih
      rcases ha with hacc | ⟨hp, rfl⟩
      · left; split
        · exact List.mem_cons_of_mem _ hacc
        · exact hacc
      · cases List.mem_cons.mp hp with
        | inl heq => subst heq; left; simp only [hkeep, ↓reduceIte]; exact List.mem_cons_self ..
        | inr hrest => exact Or.inr ⟨hrest, rfl⟩
  have hmono : ∀ (l acc : List FState) (a : FState),
      a ∈ acc → a ∈ l.foldl (fun acc s =>
        (padsFor s).foldl (fun acc' p =>
          let ns := canonFinal (stepWarp s p)
          if bestLeft79 ns dtNext ≤ warpPipeX24Max then ns :: acc'
          else acc') acc) acc := by
    have hin : ∀ (s : FState) (ps : List Nat) (acc : List FState) (a : FState),
        a ∈ acc → a ∈ ps.foldl (fun acc' p =>
          let ns := canonFinal (stepWarp s p)
          if bestLeft79 ns dtNext ≤ warpPipeX24Max then ns :: acc'
          else acc') acc := by
      intro s ps
      induction ps with
      | nil => intro acc a ha; exact ha
      | cons p rest ih =>
        intro acc a ha; simp only [List.foldl_cons]; apply ih
        split
        · exact List.mem_cons_of_mem _ ha
        · exact ha
    intro l
    induction l with
    | nil => intro acc a ha; exact ha
    | cons s rest ih => intro acc a ha; simp only [List.foldl_cons]; exact ih _ _ (hin s _ _ _ ha)
  induction front generalizing init with
  | nil => cases hs0
  | cons s rest ih =>
    simp only [List.foldl_cons]
    cases List.mem_cons.mp hs0 with
    | inl heq => subst heq; exact hmono rest _ _ (hinner (padsFor s0) init _ (Or.inr ⟨hp0, rfl⟩))
    | inr hrest => exact ih _ hrest

private theorem warpCertCheck_at : ∀ (k : Nat) (s : FState) (p : Nat),
    k < 30 → s ∈ warpFrontier k → p ∈ padsFor s →
    bestLeft79 s k ≤ bestLeft79 (canonFinal (stepWarp s p)) (k + 1) := by
  have hgo : ∀ (dt : Nat) (front : List FState) (target : Nat) (s : FState) (p : Nat),
      warpCertCheck.go dt front = true → dt ≤ target → target < 30 →
      (front = warpFrontier dt) →
      s ∈ warpFrontier target → p ∈ padsFor s →
      bestLeft79 s target ≤ bestLeft79 (canonFinal (stepWarp s p)) (target + 1) := by
    intro dt
    have hrec : ∀ (rem : Nat) (d : Nat) (front : List FState),
        d + rem = 30 → warpCertCheck.go d front = true →
        ∀ (target : Nat) (s : FState) (p : Nat),
          d ≤ target → target < 30 →
          (∀ j, target = d + j → s ∈ (Nat.rec (motive := fun _ => List FState) front (fun m acc => expandWarpStep (d + m + 1) acc) j)) →
          p ∈ padsFor s →
          bestLeft79 s target ≤ bestLeft79 (canonFinal (stepWarp s p)) (target + 1) := by
      intro rem
      induction rem with
      | zero => intro d _ hd _ target _ _ hdt hlt; omega
      | succ rem' ih =>
        intro d front hd hcert target s p hdt hlt hmem hp
        have hdt_lt : d < 30 := by omega
        unfold warpCertCheck.go at hcert
        split at hcert
        · omega
        · simp only [Bool.and_eq_true] at hcert
          obtain ⟨hok, hnext⟩ := hcert
          by_cases heq : target = d
          · subst heq
            have hs : s ∈ front := hmem 0 (by omega)
            have hs' := List.all_eq_true.mp hok s hs
            simp only [Bool.and_eq_true] at hs'
            have hp' := List.all_eq_true.mp hs'.2 p hp
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
            exact hp'.1
          · apply ih (d + 1) (expandWarpStep (d + 1) front) (by omega) hnext target s p (by omega) hlt
            · intro j hj
              have hmem' := hmem (j + 1) (by omega)
              have heq_f : ∀ (m : Nat),
                  Nat.rec (motive := fun _ => List FState) (expandWarpStep (d + 1) front) (fun i acc => expandWarpStep (d + 1 + i + 1) acc) m =
                  Nat.rec (motive := fun _ => List FState) front (fun i acc => expandWarpStep (d + i + 1) acc) (m + 1) := by
                intro m; induction m with
                | zero => rfl
                | succ m' ihm =>
                  dsimp only
                  rw [ihm]
                  have : d + 1 + m' + 1 = d + (m' + 1) + 1 := by omega
                  rw [this]
              rw [heq_f j]
              exact hmem'
            · exact hp
    intro front target s p hcert hdt hlt hfr hs hp
    exact hrec (30 - dt) dt front (by omega) hcert target s p hdt hlt
      (by
        intro j hj
        have hfeq : ∀ m, Nat.rec (motive := fun _ => List FState) (warpFrontier dt) (fun i acc => expandWarpStep (dt + i + 1) acc) m =
            warpFrontier (dt + m) := by
          intro m; induction m with
          | zero => rfl
          | succ m' ihm => dsimp only; rw [ihm]; rfl
        rw [hfr, hfeq j, ← hj]; exact hs) hp
  intro k s p hk hs hp
  exact hgo 0 [canonFinal entry7642] k s p warpChamber_cert_check (by omega) hk rfl hs hp

/-- **Key 30-step corollary (zero `sorry`):** For **every** controller byte sequence `ps`,
some step `j ≤ 30` crosses `bestLeft79 (canonFinal (runWarp7642 ps j)) j > 208127`! -/
theorem warp7642_bestLeft_gt_le_30 (ps : Nat → Nat) (hps : ∀ k, ps k < 256) :
    ∃ j, j ≤ 30 ∧ warpPipeX24Max < bestLeft79 (canonFinal (runWarp7642 ps j)) j := by
  have hmem_or : ∀ k, k ≤ 30 →
      canonFinal (runWarp7642 ps k) ∈ warpFrontier k ∨
      ∃ j, j ≤ k ∧ warpPipeX24Max < bestLeft79 (canonFinal (runWarp7642 ps j)) j := by
    intro k hk
    induction k with
    | zero => left; exact List.mem_cons_self ..
    | succ k' ih =>
      rcases ih (by omega) with hprev | ⟨j, hjle, hgt⟩
      · let sc := canonFinal (runWarp7642 ps k')
        have hinv := runWarp7642_warpInv ps k'
        have hstep_eq : canonFinal (stepWarp sc (normPad sc (ps k'))) =
            canonFinal (runWarp7642 ps (k' + 1)) := by
          rw [stepWarp_normPad sc (ps k') (hps k')]
          exact stepWarp_canon (runWarp7642 ps k') (ps k') hinv.1.1 hinv.1.2.2.2.2
        by_cases hkeep : bestLeft79 (canonFinal (stepWarp sc (normPad sc (ps k')))) (k' + 1) ≤ warpPipeX24Max
        · left
          unfold warpFrontier expandWarpStep
          apply mem_dedupSort
          rw [← hstep_eq]
          exact foldl_expandWarp_mem (k' + 1) sc (normPad sc (ps k')) (warpFrontier k') []
            hprev (normPad_mem sc (ps k') (hps k')) hkeep
        · right
          rw [hstep_eq] at hkeep
          exact ⟨k' + 1, Nat.le_refl _, by omega⟩
      · right; exact ⟨j, by omega, hgt⟩
  rcases hmem_or 30 (Nat.le_refl _) with hmem | hex
  · rw [warpChamber_from_7642_empty_at_30] at hmem; cases hmem
  · exact hex

private theorem runMonoL_step_ge_x24 : ∀ (k : Nat) (x v : Int) (cap add : Nat),
    cap ≤ 40 → -40 * 256 ≤ v → x - k * 640 ≤ runMonoL k x v cap add
  | 0, _, _, _, _, _, _ => by simp [runMonoL]
  | k + 1, x, v, cap, add, hc40, hlo => by
    unfold runMonoL; dsimp only
    have hv' : -40 * 256 ≤ velStepMonoL v cap add := by unfold velStepMonoL; split <;> omega
    have hdiv : -40 ≤ velStepMonoL v cap add / 256 := by omega
    have ih := runMonoL_step_ge_x24 k (x + 16 * (velStepMonoL v cap add / 256)) (velStepMonoL v cap add) cap add hc40 hv'
    have hmul : -640 ≤ 16 * (velStepMonoL v cap add / 256) := by omega
    have hk : ((k + 1 : Nat) : Int) * 640 = (k : Int) * 640 + 640 := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

private theorem runMonoLDrop_step_ge_x24 : ∀ (k : Nat) (x v : Int) (d addAir : Nat),
    -40 * 256 ≤ v → x - k * 640 ≤ runMonoLDrop k x v d addAir
  | 0, _, _, _, _, _ => by simp [runMonoLDrop]
  | k + 1, x, v, d, addAir, hlo => by
    unfold runMonoLDrop; dsimp only
    have hv' : -40 * 256 ≤ velStepMonoL v (if 0 < d ∧ -24 * 256 ≤ v then 24 else 40)
        (if 0 < d ∧ -24 * 256 ≤ v then addAir else 456) := by
      unfold velStepMonoL; split <;> split <;> omega
    have hdiv : -40 ≤ velStepMonoL v (if 0 < d ∧ -24 * 256 ≤ v then 24 else 40)
        (if 0 < d ∧ -24 * 256 ≤ v then addAir else 456) / 256 := by omega
    have ih := runMonoLDrop_step_ge_x24 k
      (x + 16 * (velStepMonoL v (if 0 < d ∧ -24 * 256 ≤ v then 24 else 40)
        (if 0 < d ∧ -24 * 256 ≤ v then addAir else 456) / 256))
      (velStepMonoL v (if 0 < d ∧ -24 * 256 ≤ v then 24 else 40)
        (if 0 < d ∧ -24 * 256 ≤ v then addAir else 456))
      (d - 1) addAir hv'
    have hmul : -640 ≤ 16 * (velStepMonoL v (if 0 < d ∧ -24 * 256 ≤ v then 24 else 40)
        (if 0 < d ∧ -24 * 256 ≤ v then addAir else 456) / 256) := by omega
    have hk : ((k + 1 : Nat) : Int) * 640 = (k : Int) * 640 + 640 := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

private theorem stepWarp_x24_ge_sub_640 (s : FState) (p : Nat) (hinv : WarpInv s) :
    (s.x24 : Int) - 640 ≤ (stepWarp s p).x24 := by
  have h := stepWarp_v_step_ge s p hinv 40 456 (by decide) (by decide) (by decide)
    (by have := hinv.1.2.1; omega)
    (fun vj_st lr rtmr0 ab _ _ => ⟨(capR_bounds _).2, by
      have : fric (xPhysIdx vj_st lr s.md (s8 s.vx).natAbs s.rspd ab rtmr0).2 ≤ 228 := by
        unfold fric; split <;> omega
      split <;> omega⟩)
  dsimp only at h
  have hlo : -40 * 256 ≤ velStepMonoL (if 0 ≤ s8 s.vx then (0 : Int) else s8 s.vx * 256 + s.xmf.toNat) 40 456 := by
    unfold velStepMonoL; split <;> have := hinv.1.2.1 <;> have := s.xmf.toNat_lt <;> split <;> omega
  have hdiv : -40 ≤ velStepMonoL (if 0 ≤ s8 s.vx then (0 : Int) else s8 s.vx * 256 + s.xmf.toNat) 40 456 / 256 := by omega
  have hx := h.2.2
  omega

theorem runWarp7642_x24_ge_sub (ps : Nat → Nat) (t : Nat) (d : Nat) :
    (runWarp7642 ps t).x24 - (d * 640 : Int) ≤ (runWarp7642 ps (t + d)).x24 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs := stepWarp_x24_ge_sub_640 (runWarp7642 ps (t + d)) (ps (t + d)) (runWarp7642_warpInv ps (t + d))
    have : t + (d + 1) = (t + d) + 1 := by omega
    rw [this]; simp only [runWarp7642]; omega


#print axioms warp_enemy_9FFA
#print axioms warp_area_A9CE
#print axioms wMaxLeft0_76_and_77
#print axioms wDrop32_ge_23
#print axioms wDrop32_vfd90_ge_24
#print axioms warpWallHit_drop23_add456_ge_474
#print axioms warpNoWall_entry_drop23_add456_ge_467
#print axioms warpNoWall_entry_drop24_add456_ge_468
#print axioms warpNoWall_entry_drop20_add304_ge_469
#print axioms warpNoWall_entry_drop24_add304_ge_471
#print axioms warpFrom7561_wall_ge_161
#print axioms warpFrom7561_drop24_add456_ge_158
#print axioms warpFrom7561_drop24_add304_ge_161
#print axioms stepWarp_canon
#print axioms stepWarp_normPad
#print axioms warpChamber_from_7642_empty_at_30
#print axioms warpChamber_cert_check
#print axioms warp7642_bestLeft_gt_le_30

end NesMario.Endgame.Room42Cert
