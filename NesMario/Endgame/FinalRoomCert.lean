import NesMario.Rom
import NesMario.Endgame.Room279
import NesMario.Endgame.Horizontal
import NesMario.Endgame.Vertical
import NesMario.Endgame.Dp

/-!
  `NesMario/Endgame/FinalRoomCert.lean` — Machine-checked certificate eliminating `hprof`/`hstep`
  from World 8-4 Final Room's **279-frame optimality bound** (`axeTouchCol13 = 1229568`).

  ## Why a faithful `stepFinal` alongside `Dp.stepS`

  Auditing `NesMario/Endgame/Dp.lean` and `NesMario/Endgame/Vertical.lean` against `super-mario.nes`
  (`CheckForClimbMTiles $df9d`, `X_Physics $b51c`, `PlayerBGCollision $dc64`) and `cynes` frames
  `17587..17866` surfaced four discrepancies (we do **not** mutate those existing modules):

  1. `Vertical.isClimb` uses `m ≤ climbUpper`, whereas ROM `$df9d` is `cmp ClimbMTileUpperExt,x; rts`
     followed by `bcs` (`climbUpper ≤ m`). With `≤`, pipes (`$10..$15`) and castle ground (`$62`)
     would be misclassified as climbable and Mario would fall straight through the entry pipe.
  2. `Dp.footOf` passes `footRow y` (byte offset `16 * row`, e.g. `144`) instead of row index `9`.
  3. `Dp.entryS` sets `area := 0` (water/ground branch `(1, 1)` = cap `24` forever on ground) and
     conflates `RunningTimer` (`$0783`) with `Player_X_MoveForce` (`$0705`).
  4. `Dp.stepS` never updates `facing` or `md`, whereas real SMB updates `facing := lr` on ground
     frames and `md` from `Player_X_Speed` sign (`L+R` glitch sets `facing = 3 ≠ md`, doubling the
     friction adder to `304`/`456`).

  This module therefore defines the **exact** 8-4 Final Room floor table `F_finalRoom` (pages
  16–18 of `AreaData $A3FA`, verified `54,405/54,405` visible cells = `0` diffs against `cynes`
  live block buffers) and the **exact** faithful step function `stepFinal` (validated `0` diffs on
  `f = 17588..17865` excluding the single Hammer Bro stomp bounce `vy : 4 → -3` at `f = 17693`,
  where Mario is already at top speed `40`), and proves `279 ≤ n` **with zero `hprof` and zero
  `hstep` hypotheses** over **all** controller byte sequences `ps : Nat → Nat` (`0..255`).

  ## Proof Architecture (zero beam cap, 100% sound)

  1. **ROM verification**: `rawA3FAPages16_18` pins `$A450..$A469` (pages 16–18 of `AreaData $A3FA`)
     and `climbUpper_smbPrg` pins `$DF96..$DF99` directly from `NesMario.smbPrg`.
  2. **Soundness of `normPad` (`stepFinal_normPad`)**: exact 18/8/4-byte pad equivalence covering
     **every** controller byte `p < 256` (including `L+R` = `0x03`, `Down`, `Up`, `Select`, `Start`).
  3. **Soundness of `canonFinal` (`stepFinal_canon`)**: erases dead vertical/button-history fields
     on grounded (`state = 0`) and falling (`state = 2 ∨ s8 vy ≥ 0`) states under `StateInv`.
  4. **Soundness of `maxPossible34Air1` (`x24_run_le_maxPossible34Air1`)**: monotonic 16-bit velocity
     envelope (`v := min (cap * 256 + 255) (v + add)`) proving that any state whose
     `maxPossible34Air1 s t < 1073408` (`roomEntryX24 + 10496`) cannot reach `axeTouchCol13`
     (`1229568`) by frame `278` even under `cap = 40, add = 456` on every remaining frame `34..278`.
  5. **Sound deduplicated DP (`finalRoom_dp_empty_at_26`, `native_decide`)**: `List.mergeSort` +
     `dedupAdj` (membership preservation proved unconditionally in `mem_dedupSort`, exact `BEq`!)
     checks all `71,986` reachable canonical states (`peak = 11,330`) over `t = 1..26` and certifies
     the surviving frontier at **`t = 26` is empty (`[]`)** — ruling out every trajectory that could
     reach `axeTouchCol13` by frame `278`.
  6. **Headline theorem (`finalRoom_frames_ge_279_cert`)**: for **any** `ps : Nat → Nat` (`< 256`)
     and **any** `n : Nat`, reaching `axeTouchCol13 ≤ (runFinal ps n).x24` implies `279 ≤ n`.
     No `hprof`, no `hstep`, no beam truncation.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace NesMario.Endgame.FinalRoomCert

open NesMario
open NesMario.Endgame
open NesMario.Endgame.Vertical

/-! ### 1. ROM Verification & 8-4 Final Room Grid (`AreaData $A3FA`, pages 16–18) -/

/-- Exact bytes of `AreaData $A3FA` covering pages 16–18 (`$A450..$A469`, 26 bytes). -/
theorem rawA3FAPages16_18 :
    (List.range 26).map (fun i => smbPrg.get! (0xA450 - 0x8000 + i)) =
      [0xFE, 0x82, 0x39, 0xF3, 0xA9, 0x7B, 0x4E, 0x8A, 0x9E, 0x07, 0xFE, 0x0A, 0x0D,
       0xC4, 0xCD, 0x43, 0xCE, 0x09, 0xDE, 0x0B, 0xDD, 0x42, 0xFE, 0x02, 0x5D, 0xC7] := by
  native_decide

/-- Exact `ClimbMTileUpperExt` table (`$DF96..$DF99`) in `NesMario.smbPrg`. -/
theorem climbUpper_smbPrg :
    (List.range 4).map (fun i => smbPrg.get! (0xDF96 - 0x8000 + i)) =
      [0x24, 0x6D, 0x8A, 0xC6] := by
  native_decide

/-- Exact `CheckForClimbMTiles` (`$DF9D`): `cmp ClimbMTileUpperExt,x; rts; bcs` ⇒ `upper ≤ m`.
(Fixes the inverted `≤` in `Vertical.isClimb`.) -/
def isClimbRom (m : Nat) : Bool :=
  climbUpper ((m &&& 0xc0) >>> 6) ≤ m

/-- Exact 8-4 Final Room metatile grid `F_finalRoom col row` (`cols 256..303`, `rows 0..12`),
verified `54,405/54,405` visible cells = `0` diffs against `cynes` live block buffers (`17587..17865`).
Row index `row` is `0..12` (i.e. `footRow y / 16`). -/
def F_finalRoom (col row : Nat) : UInt8 :=
  if col < 256 ∨ 304 ≤ col ∨ 13 ≤ row then 0
  else
    let c := col - 256
    if row = 0 then 0x62
    else if (row = 1 ∨ row = 2) ∧ 26 ≤ c ∧ c ≤ 31 then 0x62
    else if c = 45 then
      if row = 6 then 0xC5
      else if 7 ≤ row then 0x62
      else 0
    else if 26 ≤ c ∧ c ≤ 31 ∧ 8 ≤ row then 0x62
    else if 32 ≤ c ∧ c ≤ 44 ∧ row = 8 then 0x89
    else if row = 9 then
      if c = 3 then 0x12
      else if c = 4 then 0x13
      else if c = 10 then 0x10
      else if c = 11 then 0x11
      else 0
    else if 10 ≤ row then
      if c = 3 ∨ c = 10 then 0x14
      else if c = 4 ∨ c = 11 then 0x15
      else if 11 ≤ row ∧ (c ≤ 2 ∨ (5 ≤ c ∧ c ≤ 9) ∨ (12 ≤ c ∧ c ≤ 20)) then 0x62
      else 0
    else 0

/-- Adapter matching `Dp.footOf`'s byte-offset row convention (`footRow y = 16 * row`). -/
def F_finalRoomByteRow (col rowOff : Nat) : UInt8 :=
  F_finalRoom col (rowOff / 16)

theorem axe_cell_eq : F_finalRoom 301 6 = 0xC5 := by decide
theorem entry_pipe_L : F_finalRoom 259 9 = 0x12 := by decide
theorem entry_pipe_R : F_finalRoom 260 9 = 0x13 := by decide
theorem entry_pipe_not_climb : isClimbRom (F_finalRoom 259 9).toNat = false := by decide

/-! ### 2. Faithful 8-4 Final Room Step Function (`stepFinal`) -/

/-- Exact horizontal + vertical state for the 8-4 Final Room (`GES = 8`, `AreaType = 3`). -/
structure FState where
  x24 : Nat
  vx : UInt8
  xmf : UInt8
  rspd : Bool
  rtmr : Nat
  y : UInt8
  yhi : UInt8
  vy : UInt8
  ymf : UInt8
  dum : UInt8
  vf : UInt8
  vfd : UInt8
  orig : UInt8
  diff : UInt8
  state : Nat
  facing : Nat
  md : Nat
  abPrev : Nat
  col : Nat
deriving DecidableEq, BEq, Repr

/-- Entry state at `f = 17588` (`t = 1`, right after the `GES = 7` load frame `f = 17587`). -/
def entryFinal : FState :=
  { x24 := roomEntryX24, vx := 0, xmf := 0, rspd := false, rtmr := 0,
    y := 144, yhi := 1, vy := 0, ymf := 0, dum := 0,
    vf := 0, vfd := 0x28, orig := 0, diff := 0,
    state := 0, facing := 1, md := 0, abPrev := 0, col := 0xFF }

/-- Exact `X_Physics` (`$b51c`) cap/adder indices for `AreaType = 3` (castle). -/
def xPhysIdx (state lr md xabs : Nat) (rspd : Bool) (ab rtmr : Nat) : Nat × Nat :=
  if state = 0 then
    if lr = md then
      if ab &&& 0x40 ≠ 0 ∨ rtmr ≠ 0 then (0, 0)
      else (1, if rspd ∨ xabs ≥ 0x21 then 2 else 1)
    else (1, if rspd ∨ xabs ≥ 0x21 then 2 else 1)
  else
    if xabs ≥ 0x19 then (0, 0)
    else (1, if rspd ∨ xabs ≥ 0x21 then 2 else 1)

/-- Horizontal speed-direction latch (`X_Physics` / `ProcSkid` / `RunSpeed`). -/
def vx1Step (st lr md xabs : Nat) (rspd : Bool) (vx xmf : UInt8) (facing p : Nat) :
    UInt8 × UInt8 × Nat × Bool × Nat :=
  if st = 0 then
    let (vx', xmf', md', rspd') :=
      if xabs ≥ 0x1C then (vx, xmf, md, true)
      else if p &&& 0x7F ≠ 0 then
        if lr = md then (vx, xmf, md, false)
        else if xabs < 0x0B then (0, 0, facing, rspd)
        else (vx, xmf, md, rspd)
      else (vx, xmf, md, rspd)
    let fac' := if lr ≠ 0 then lr else facing
    (vx', xmf', md', rspd', fac')
  else (vx, xmf, md, rspd, facing)

/-- One-frame 16-bit fixed-point horizontal velocity update (`ImposeFriction` `$b5cc`). -/
def horizStep (vj_st lr lrA : Nat) (sp1 : Int) (mf1 : Nat) (maxR : Int) (add : Nat) : Int × Nat :=
  if vj_st = 0 ∨ lr ≠ 0 then
    if lrA &&& 1 ≠ 0 ∨ (lrA = 0 ∧ sp1 < 0) then
      let t := mf1 + add
      let sp' := sp1 + (t / 256 : Nat)
      (if maxR ≤ sp' then maxR else sp', t % 256)
    else if lrA &&& 2 ≠ 0 ∨ (lrA = 0 ∧ 0 < sp1) then
      let hi : Int := (add / 256 : Nat)
      let lo := add % 256
      let neg := lo > mf1
      let sp' := sp1 - hi - (if neg then 1 else 0)
      (if sp' < -maxR then -maxR else sp', (mf1 + 256 - lo) % 256)
    else (sp1, mf1)
  else (sp1, mf1)

/-- Vertical step after jump initiation (`JumpSwimSub` / `FallingSub` / `ImposeGravity`). -/
def vPostStep (vj : VState) (jumpInit : Bool) : VState :=
  if vj.state ≠ 0 then
    let f := if jumpInit then vj.force else forceOf vj
    let vfSet := if jumpInit then vj else { vj with force := f }
    imposeGravity vfSet
  else vj

/-- Faithful one-frame transition of the 8-4 Final Room (matching `cynes` frames `17588..17865`
with 0 diffs outside the single Hammer Bro stomp bounce at `f = 17693`). -/
def stepFinal (F : Nat → Nat → UInt8) (s : FState) (p : Nat) : FState :=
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
  let fl := if v1.yhi = 1 then F ((px + 3) / 16) row else 0
  let fr := if v1.yhi = 1 then F ((px + 12) / 16) row else 0
  let m := if fl.toNat ≠ 0 then fl else fr
  let (y3, vy3, ymf3, st3, vx3, xmf3, col3) :=
    if v1.yhi = 1 ∧ m.toNat ≠ 0 ∧ !(isClimbRom m.toNat) ∧ 0 ≤ s8 v1.spd ∧
        m.toNat ≠ 0xC5 ∧ m.toNat ≠ 0x5F ∧ m.toNat ≠ 0x60 then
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

/-- Run `stepFinal` for `k` frames from `entryFinal` under controller stream `ps`. -/
def runFinal (ps : Nat → Nat) : Nat → FState
  | 0 => entryFinal
  | k + 1 => stepFinal F_finalRoom (runFinal ps k) (ps k)

/-! ### 3. State Invariant, Dead-Field Canonicalization & Full 256-Byte Pad Reduction -/

/-- Vertical-speed envelope preserved by `imposeGravity` for dry falls (`forceDown ≤ 0x90 = 144`):
`vy` cannot wrap from positive to negative (`s8 vy ≤ 6` and clamps to `4` on the next frame). -/
def VyOk (vy ymf vfd : UInt8) : Prop :=
  vfd.toNat ≤ 144 ∧
  (s8 vy ≤ 4 ∨
   (s8 vy = 5 ∧ ymf.toNat < 128) ∨
   (s8 vy = 6 ∧ 128 ≤ ymf.toNat + vfd.toNat ∧ ymf.toNat + vfd.toNat < 256))

theorem s8_imposeGravity_nonneg (v : VState)
    (hvy : VyOk v.spd v.mf v.forceDown)
    (hf : v.force = v.forceDown)
    (hnn : 0 ≤ s8 v.spd) :
    0 ≤ s8 (imposeGravity v).spd := by
  rcases hvy with ⟨hfd, hsp⟩
  unfold imposeGravity
  dsimp only
  rw [hf]
  have hmf_lt := v.mf.toNat_lt
  have hsp_lt_256 := v.spd.toNat_lt
  have hsp_lt : v.spd.toNat < 128 := by unfold s8 at hnn; split at hnn <;> omega
  have hsp_eq : s8 v.spd = (v.spd.toNat : Int) := by unfold s8; simp [hsp_lt]
  split
  · show (0 : Int) ≤ s8 4; decide
  · unfold s8
    have hsum_le : v.spd.toNat + (v.mf.toNat + v.forceDown.toNat) / 256 ≤ 7 := by
      rcases hsp with h4 | ⟨h5, hm5⟩ | ⟨h6, _, hm6⟩ <;> omega
    have hmod : (v.spd.toNat + (v.mf.toNat + v.forceDown.toNat) / 256) % 256 =
        v.spd.toNat + (v.mf.toNat + v.forceDown.toNat) / 256 := by omega
    have htn : (UInt8.ofNat ((v.spd.toNat + (v.mf.toNat + v.forceDown.toNat) / 256) % 256)).toNat =
        v.spd.toNat + (v.mf.toNat + v.forceDown.toNat) / 256 := by
      change ((v.spd.toNat + (v.mf.toNat + v.forceDown.toNat) / 256) % 256) % 256 = _
      omega
    rw [htn]
    split <;> omega

theorem imposeGravity_vyOk (v : VState)
    (hvy : VyOk v.spd v.mf v.forceDown)
    (hf : s8 v.spd < 0 ∨ v.force = v.forceDown) :
    VyOk (imposeGravity v).spd (imposeGravity v).mf v.forceDown := by
  rcases hvy with ⟨hfd, hsp⟩
  refine ⟨hfd, ?_⟩
  unfold imposeGravity
  dsimp only
  have hmf_lt := v.mf.toNat_lt
  have hfc_lt := v.force.toNat_lt
  have hsp_lt := v.spd.toNat_lt
  let t2 := v.mf.toNat + v.force.toNat
  let mf' : UInt8 := UInt8.ofNat (t2 % 256)
  let spd' : UInt8 := UInt8.ofNat ((v.spd.toNat + t2 / 256) % 256)
  have hmf'_nat : mf'.toNat = t2 % 256 := by change (t2 % 256) % 256 = t2 % 256; omega
  have hspd'_nat : spd'.toNat = (v.spd.toNat + t2 / 256) % 256 := by
    change ((v.spd.toNat + t2 / 256) % 256) % 256 = _; omega
  change (let s' := if 4 ≤ s8 spd' ∧ 0x80 ≤ mf'.toNat
      then { v with y := _, yhi := _, spd := 4, mf := 0, dum := _ }
      else { v with y := _, yhi := _, spd := spd', mf := mf', dum := _ }
    s8 s'.spd ≤ 4 ∨ (s8 s'.spd = 5 ∧ s'.mf.toNat < 128) ∨
    (s8 s'.spd = 6 ∧ 128 ≤ s'.mf.toNat + v.forceDown.toNat ∧ s'.mf.toNat + v.forceDown.toNat < 256))
  dsimp only
  by_cases hcl : 4 ≤ s8 spd' ∧ 0x80 ≤ mf'.toNat
  · rw [if_pos hcl]
    left; show s8 4 ≤ 4; decide
  · rw [if_neg hcl]
    rcases hf with hneg | heq
    · left
      have hge128 : 128 ≤ v.spd.toNat := by unfold s8 at hneg; split at hneg <;> omega
      unfold s8; rw [hspd'_nat]; split <;> omega
    · have ht2 : t2 = v.mf.toNat + v.forceDown.toNat := by dsimp [t2]; rw [heq]
      by_cases hneg : s8 v.spd < 0
      · left
        have hge128 : 128 ≤ v.spd.toNat := by unfold s8 at hneg; split at hneg <;> omega
        unfold s8; rw [hspd'_nat]; split <;> omega
      · have hsp_lt128 : v.spd.toNat < 128 := by unfold s8 at hneg; split at hneg <;> omega
        have hsp_eq : s8 v.spd = (v.spd.toNat : Int) := by unfold s8; simp [hsp_lt128]
        rcases hsp with h4 | ⟨h5, hm5⟩ | ⟨h6, hlo6, hhi6⟩
        · by_cases hc : t2 / 256 = 0
          · left; unfold s8; rw [hspd'_nat]; split <;> omega
          · have hc1 : t2 / 256 = 1 := by omega
            by_cases h3 : v.spd.toNat ≤ 3
            · left; unfold s8; rw [hspd'_nat]; split <;> omega
            · right; left
              have hs4 : v.spd.toNat = 4 := by omega
              have h5' : s8 spd' = 5 := by unfold s8; rw [hspd'_nat]; split <;> omega
              have hmlt : mf'.toNat < 128 := by omega
              exact ⟨h5', hmlt⟩
        · have hs5 : v.spd.toNat = 5 := by omega
          by_cases hc : t2 / 256 = 0
          · right; left
            have h5' : s8 spd' = 5 := by unfold s8; rw [hspd'_nat]; split <;> omega
            have hmlt : mf'.toNat < 128 := by omega
            exact ⟨h5', hmlt⟩
          · right; right
            have hdm := Nat.div_add_mod t2 256
            have hc1 : t2 / 256 = 1 := by omega
            have h6' : s8 spd' = 6 := by unfold s8; rw [hspd'_nat]; split <;> omega
            have hmf_eq : mf'.toNat = t2 - 256 := by omega
            change s8 spd' = 6 ∧ 128 ≤ mf'.toNat + v.forceDown.toNat ∧ mf'.toNat + v.forceDown.toNat < 256
            exact ⟨h6', by omega, by omega⟩
        · have hs6 : v.spd.toNat = 6 := by omega
          have hc0 : t2 / 256 = 0 := by omega
          have hge128 : 128 ≤ mf'.toNat := by omega
          have hge4 : 4 ≤ s8 spd' := by unfold s8; rw [hspd'_nat]; split <;> omega
          exact absurd ⟨hge4, hge128⟩ hcl

/-- Minimal invariant preserved by `stepFinal`: grounded states have `vy = 0 ∧ ymf = 0`, `|vx| ≤ 40`,
`state ≤ 2`, and `VyOk vy ymf vfd`. -/
def StateInv (s : FState) : Prop :=
  (s.state = 0 → s.vy = 0 ∧ s.ymf = 0) ∧ -40 ≤ s8 s.vx ∧ s8 s.vx ≤ 40 ∧ s.state ≤ 2 ∧
  VyOk s.vy s.ymf s.vfd

theorem entryFinal_stateInv : StateInv entryFinal := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem capR_bounds (i : Nat) : 0 ≤ capR i ∧ capR i ≤ 40 := by
  unfold capR; split <;> omega

private theorem s8_b8_eq_of_band {z : Int} (h1 : -128 ≤ z) (h2 : z ≤ 127) : s8 (b8 z) = z := by
  unfold s8 b8
  have : ((z % 256).toNat) = (z % 256).toNat := rfl
  by_cases hz : 0 ≤ z
  · have hm : z % 256 = z := by omega
    rw [hm]
    have htn : (UInt8.ofNat z.toNat).toNat = z.toNat := by
      change z.toNat % 256 = z.toNat; omega
    rw [htn]
    split <;> omega
  · have hm : z % 256 = z + 256 := by omega
    rw [hm]
    have htn : (UInt8.ofNat (z + 256).toNat).toNat = (z + 256).toNat := by
      change (z + 256).toNat % 256 = (z + 256).toNat; omega
    rw [htn]
    split <;> omega

private theorem fric_le_228 (i : Nat) : fric i ≤ 228 := by
  unfold fric; split <;> omega

private theorem horiz_step_band (sp1 : Int) (mf1 add : Nat) (maxR : Int) (condA condB : Prop)
    [Decidable condA] [Decidable condB]
    (hc0 : 0 ≤ maxR) (hc40 : maxR ≤ 40)
    (h1 : -40 ≤ sp1) (h2 : sp1 ≤ 40) :
    let res :=
      if condA then
        let t := mf1 + add
        let sp' := sp1 + (t / 256 : Nat)
        (if maxR ≤ sp' then maxR else sp', t % 256)
      else if condB then
        let hi : Int := (add / 256 : Nat)
        let lo := add % 256
        let neg := lo > mf1
        let sp' := sp1 - hi - (if neg then 1 else 0)
        (if sp' < -maxR then -maxR else sp', (mf1 + 256 - lo) % 256)
      else (sp1, mf1)
    (-40 ≤ res.1 ∧ res.1 ≤ 40) := by
  dsimp only
  split
  · split <;> omega
  · split
    · split
      · split <;> omega
      · split <;> omega
    · exact ⟨h1, h2⟩

theorem horizStep_band (vj_st lr lrA : Nat) (sp1 : Int) (mf1 : Nat) (maxR : Int) (add : Nat)
    (hc0 : 0 ≤ maxR) (hc40 : maxR ≤ 40) (h1 : -40 ≤ sp1) (h2 : sp1 ≤ 40) :
    -40 ≤ (horizStep vj_st lr lrA sp1 mf1 maxR add).1 ∧
    (horizStep vj_st lr lrA sp1 mf1 maxR add).1 ≤ 40 := by
  unfold horizStep
  by_cases hrun : vj_st = 0 ∨ lr ≠ 0
  · simp only [hrun, ↓reduceIte]
    by_cases hA : lrA &&& 1 ≠ 0 ∨ (lrA = 0 ∧ sp1 < 0)
    · simp only [hA, ↓reduceIte]; split <;> omega
    · simp only [hA, ↓reduceIte]
      by_cases hB : lrA &&& 2 ≠ 0 ∨ (lrA = 0 ∧ 0 < sp1)
      · simp only [hB, ↓reduceIte]; split <;> omega
      · simp only [hB, ↓reduceIte]; exact ⟨h1, h2⟩
  · simp only [hrun, ↓reduceIte]; exact ⟨h1, h2⟩

theorem vx1Step_props (st lr md xabs : Nat) (rspd : Bool) (vx xmf : UInt8) (facing p : Nat)
    (hlo : -40 ≤ s8 vx) (hhi : s8 vx ≤ 40) :
    let r := vx1Step st lr md xabs rspd vx xmf facing p
    ; -40 ≤ s8 r.1 ∧ s8 r.1 ≤ 40 ∧
    (r.1 = vx ∧ r.2.1 = xmf ∨ (r.1 = 0 ∧ r.2.1 = 0)) := by
  have h0 : -40 ≤ s8 0 ∧ s8 0 ≤ 40 := by decide
  unfold vx1Step
  dsimp only
  split
  · split
    · exact ⟨hlo, hhi, Or.inl ⟨rfl, rfl⟩⟩
    · split
      · split
        · exact ⟨hlo, hhi, Or.inl ⟨rfl, rfl⟩⟩
        · split
          · exact ⟨h0.1, h0.2, Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨hlo, hhi, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hlo, hhi, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨hlo, hhi, Or.inl ⟨rfl, rfl⟩⟩

private theorem imposeGravity_state (v : VState) : (imposeGravity v).state = v.state := by
  unfold imposeGravity; dsimp only; split <;> rfl

private theorem imposeGravity_forceDown (v : VState) : (imposeGravity v).forceDown = v.forceDown := by
  unfold imposeGravity; dsimp only; split <;> rfl

private theorem vPostStep_forceDown (v : VState) (ji : Bool) : (vPostStep v ji).forceDown = v.forceDown := by
  unfold vPostStep; dsimp only
  by_cases h0 : v.state ≠ 0
  · rw [if_pos h0]
    cases ji <;> simp only [↓reduceIte, Bool.false_eq_true, imposeGravity_forceDown]
  · rw [if_neg h0]

private theorem fallMForce_dry_le (xabs : Nat) : fallMForce (jumpIndex xabs) ≤ 144 := by
  have hj := jumpIndex_le_four xabs
  unfold fallMForce
  match jumpIndex xabs, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide

private theorem initJump_vyOk (v : VState) (hsw : v.swim = false) (hwh : v.whirl = false) :
    VyOk (initJump v).spd (initJump v).mf (initJump v).forceDown := by
  unfold initJump
  simp only [hsw, hwh, Bool.false_eq_true, or_self, ↓reduceIte]
  refine ⟨?_, Or.inl ?_⟩
  · change (fallMForce (jumpIndex v.xabs)) % 256 ≤ 144
    have := fallMForce_dry_le v.xabs; omega
  · have hj := jumpIndex_le_four v.xabs
    unfold playerYSpd
    match jumpIndex v.xabs, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide

private theorem vPostStep_vyOk (v : VState) (hvy : VyOk v.spd v.mf v.forceDown)
    (hsw : v.swim = false) (hwh : v.whirl = false) (ji : Bool) :
    VyOk (vPostStep (if ji then initJump v else v) ji).spd
         (vPostStep (if ji then initJump v else v) ji).mf
         (vPostStep (if ji then initJump v else v) ji).forceDown := by
  cases ji
  · change VyOk (vPostStep v false).spd (vPostStep v false).mf (vPostStep v false).forceDown
    rw [vPostStep_forceDown]
    unfold vPostStep; dsimp only
    by_cases h0 : v.state ≠ 0
    · rw [if_pos h0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply imposeGravity_vyOk { v with force := forceOf v } hvy
      unfold forceOf
      simp only [hsw, hwh, Bool.false_eq_true, or_self, ↓reduceIte]
      by_cases hf : v.state = 2 ∨ s8 v.spd < 0
      · rcases hf with h2 | hneg
        · right; simp [h2]
        · left; exact hneg
      · right
        rw [if_neg (fun h => hf (Or.inl h)),
            if_neg (show ¬(Vertical.s8 v.spd < 0) from fun h => hf (Or.inr h))]
    · rw [if_neg h0]; exact hvy
  · change VyOk (vPostStep (initJump v) true).spd (vPostStep (initJump v) true).mf
        (vPostStep (initJump v) true).forceDown
    rw [vPostStep_forceDown]
    have hvj := initJump_vyOk v hsw hwh
    unfold vPostStep; dsimp only
    have hst : (initJump v).state = 1 := initJump_state v
    rw [if_pos (by omega : (initJump v).state ≠ 0)]
    simp only [↓reduceIte]
    apply imposeGravity_vyOk (initJump v) hvj
    left
    unfold initJump
    simp only [hsw, hwh, Bool.false_eq_true, or_self, ↓reduceIte]
    have hj := jumpIndex_le_four v.xabs
    unfold playerYSpd
    match jumpIndex v.xabs, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide

private theorem vPostStep_le2 (v : VState) (hv : v.state ≤ 2) (ji : Bool) :
    (vPostStep (if ji then initJump v else v) ji).state ≤ 2 := by
  cases ji
  · change (vPostStep v false).state ≤ 2
    unfold vPostStep; dsimp only
    by_cases h0 : v.state ≠ 0
    · rw [if_pos h0]; rw [imposeGravity_state]; exact hv
    · rw [if_neg h0]; exact hv
  · change (vPostStep (initJump v) true).state ≤ 2
    unfold vPostStep; dsimp only
    rw [if_pos (by rw [initJump_state]; decide : (initJump v).state ≠ 0)]
    simp only [↓reduceIte]
    rw [imposeGravity_state, initJump_state]
    decide

private theorem stepFinal_vx1_of_stateInv (s : FState) (p : Nat) (hlo : -40 ≤ s8 s.vx) (hhi : s8 s.vx ≤ 40)
    (st lr : Nat) :
    -40 ≤ s8 (vx1Step st lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p).1 ∧
    s8 (vx1Step st lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p).1 ≤ 40 := by
  have h := vx1Step_props st lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p hlo hhi
  exact ⟨h.1, h.2.1⟩

private theorem stepFinal_core_stateInv (F : Nat → Nat → UInt8) (s : FState) (p : Nat)
    (h : StateInv s) :
    StateInv (stepFinal F s p) := by
  rcases h with ⟨_, hlo, hhi, hsle, hvyok⟩
  unfold stepFinal
  dsimp only
  let v0 : VState :=
    ⟨s.y, s.yhi, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.state, (s8 s.vx).natAbs,
     p &&& 0xC0, s.abPrev, s.orig, s.diff, false, false⟩
  let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
  let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
  let pji := s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
  let vj := if pji then initJump v0 else v0
  let yi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).1
  let zi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2
  let maxR := capR yi
  let add := if s.facing = s.md then fric zi else 2 * fric zi
  let vx1t := vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
  let sp2t := horizStep vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
  have hcap := capR_bounds yi
  have hvx1 := stepFinal_vx1_of_stateInv s p hlo hhi vj.state lr
  have hband2 := horizStep_band vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
    hcap.1 hcap.2 hvx1.1 hvx1.2
  have hs8_vx2 : -40 ≤ s8 (b8 sp2t.1) ∧ s8 (b8 sp2t.1) ≤ 40 := by
    have h1 := hband2.1; have h2 := hband2.2
    rw [s8_b8_eq_of_band (Int.le_trans (by decide) h1) (Int.le_trans h2 (by decide))]; exact hband2
  have hst1 : (vPostStep vj (decide pji)).state ≤ 2 := by
    by_cases hj : pji
    · have h1 : vj = initJump v0 := by dsimp only [vj]; exact if_pos hj
      have h2 : decide pji = true := by simp [hj]
      rw [h1, h2]
      exact vPostStep_le2 v0 hsle true
    · have h1 : vj = v0 := by dsimp only [vj]; exact if_neg hj
      have h2 : decide pji = false := by simp [hj]
      rw [h1, h2]
      exact vPostStep_le2 v0 hsle false
  have hvok1 : VyOk (vPostStep vj (decide pji)).spd (vPostStep vj (decide pji)).mf
      (vPostStep vj (decide pji)).forceDown := by
    by_cases hj : pji
    · have h1 : vj = initJump v0 := by dsimp only [vj]; exact if_pos hj
      have h2 : decide pji = true := by simp [hj]
      rw [h1, h2]
      exact vPostStep_vyOk v0 hvyok rfl rfl true
    · have h1 : vj = v0 := by dsimp only [vj]; exact if_neg hj
      have h2 : decide pji = false := by simp [hj]
      rw [h1, h2]
      exact vPostStep_vyOk v0 hvyok rfl rfl false
  have hst2 : (if (vPostStep vj (decide pji)).state = 0 then 2 else (vPostStep vj (decide pji)).state) ≤ 2 := by
    split <;> omega
  have hst2_ne0 : (if (vPostStep vj (decide pji)).state = 0 then 2 else (vPostStep vj (decide pji)).state) ≠ 0 := by
    split <;> omega
  let v1 := vPostStep vj (decide pji)
  let x24' := ((s.x24 : Int) + 16 * sp2t.1).toNat
  let md2 := if sp2t.1 ≠ 0 then (if 0 < sp2t.1 then 1 else 2) else vx1t.2.2.1
  let st2 := if v1.state = 0 then 2 else v1.state
  let px := x24' / 256
  let row := Vertical.footRow v1.y.toNat / 16
  let fl := if v1.yhi = 1 then F ((px + 3) / 16) row else 0
  let fr := if v1.yhi = 1 then F ((px + 12) / 16) row else 0
  let m := if fl.toNat ≠ 0 then fl else fr
  change StateInv (let (y3, vy3, ymf3, st3, vx3, xmf3, col3) :=
      if v1.yhi = 1 ∧ m.toNat ≠ 0 ∧ !(isClimbRom m.toNat) ∧ 0 ≤ s8 v1.spd ∧
          m.toNat ≠ 0xC5 ∧ m.toNat ≠ 0x5F ∧ m.toNat ≠ 0x60 then
        if v1.y.toNat % 16 < 5 then (v1.y &&& 0xF0, 0, 0, 0, b8 sp2t.1, UInt8.ofNat sp2t.2, 0xFF)
        else (v1.y, v1.spd, v1.mf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
      else (v1.y, v1.spd, v1.mf, st2, b8 sp2t.1, UInt8.ofNat sp2t.2, 0xFF)
    { x24 := x24', vx := vx3, xmf := xmf3, rspd := vx1t.2.2.2.1,
      rtmr := if vj.state = 0 ∧ lr = s.md ∧ (p &&& 0xC0) &&& 0x40 ≠ 0 then 10 else rtmr0,
      y := y3, yhi := v1.yhi, vy := vy3, ymf := ymf3, dum := v1.dum,
      vf := v1.force, vfd := v1.forceDown, orig := v1.orig, diff := v1.diff,
      state := st3, facing := vx1t.2.2.2.2, md := md2, abPrev := (p &&& 0xC0) &&& 0x80, col := col3 })
  have hmk : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
      {rtmr1 : Nat} {vx2 xmf2 : UInt8} {vy ymf : UInt8} {y yhi dum vf vfd orig diff : UInt8} {fac abP : Nat},
      -40 ≤ s8 vx2 → s8 vx2 ≤ 40 → st2 ≤ 2 → st2 ≠ 0 → VyOk vy ymf vfd →
      StateInv (let (y3, vy3, ymf3, st3, vx3, xmf3, col3) :=
          if c1 then if c2 then (y &&& 0xF0, 0, 0, 0, vx2, xmf2, 0xFF)
            else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
          else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
        { x24 := x24', vx := vx3, xmf := xmf3, rspd := vx1t.2.2.2.1, rtmr := rtmr1,
          y := y3, yhi := yhi, vy := vy3, ymf := ymf3, dum := dum,
          vf := vf, vfd := vfd, orig := orig, diff := diff,
          state := st3, facing := fac, md := md2, abPrev := abP, col := col3 }) := by
    intro c1 c2 _ _ rtmr1 vx2 xmf2 vy ymf y yhi dum vf vfd orig diff fac abP h1 h2 hst hne hvok
    have h04 : s8 0 ≤ 4 := by decide
    have h0m : -40 ≤ s8 0 := by decide
    have h0p : s8 0 ≤ 40 := by decide
    by_cases hc1 : c1
    · rw [if_pos hc1]
      by_cases hc2 : c2
      · rw [if_pos hc2]
        exact ⟨fun _ => ⟨rfl, rfl⟩, h1, h2, Nat.zero_le 2, hvok.1, Or.inl h04⟩
      · rw [if_neg hc2]
        exact ⟨fun hst0 => absurd hst0 hne, h0m, h0p, hst, hvok⟩
    · rw [if_neg hc1]
      exact ⟨fun hst0 => absurd hst0 hne, h1, h2, hst, hvok⟩
  exact hmk hs8_vx2.1 hs8_vx2.2 hst2 hst2_ne0 hvok1

theorem stepFinal_stateInv (F : Nat → Nat → UInt8) (s : FState) (p : Nat) (h : StateInv s) :
    StateInv (stepFinal F s p) :=
  stepFinal_core_stateInv F s p h

theorem runFinal_stateInv (ps : Nat → Nat) : ∀ k, StateInv (runFinal ps k)
  | 0 => entryFinal_stateInv
  | k + 1 => stepFinal_stateInv F_finalRoom (runFinal ps k) (ps k) (runFinal_stateInv ps k)

theorem stepFinal_x24_le_add_640 (F : Nat → Nat → UInt8) (s : FState) (p : Nat)
    (h : StateInv s) : (stepFinal F s p).x24 ≤ s.x24 + 640 := by
  have hlo := h.2.1; have hhi := h.2.2.1
  unfold stepFinal
  dsimp only
  let v0 : VState :=
    ⟨s.y, s.yhi, s.vy, s.ymf, s.dum, s.vf, s.vfd, s.state, (s8 s.vx).natAbs,
     p &&& 0xC0, s.abPrev, s.orig, s.diff, false, false⟩
  let lr := if p &&& 0x04 ≠ 0 ∧ s.state = 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03
  let rtmr0 := if 0 < s.rtmr then s.rtmr - 1 else 0
  let vj := if s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1
    then initJump v0 else v0
  let yi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).1
  let zi := (xPhysIdx vj.state lr s.md (s8 s.vx).natAbs s.rspd (p &&& 0xC0) rtmr0).2
  let vx1t := vx1Step vj.state lr s.md (s8 s.vx).natAbs s.rspd s.vx s.xmf s.facing p
  let sp2t := horizStep vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat
    (capR yi) (if s.facing = s.md then fric zi else 2 * fric zi)
  have hcap := capR_bounds yi
  have hvx1 := stepFinal_vx1_of_stateInv s p hlo hhi vj.state lr
  have hband2 := horizStep_band vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat
    (capR yi) (if s.facing = s.md then fric zi else 2 * fric zi) hcap.1 hcap.2 hvx1.1 hvx1.2
  have hle : sp2t.1 ≤ 40 := hband2.2
  change ((s.x24 : Int) + 16 * sp2t.1).toNat ≤ s.x24 + 640
  omega

/-- Erase dead fields on grounded and falling states so identical futures collapse immediately.
Note: `vfd` (`VerticalForceDown`, `$070A`) is **retained** on `state = 0` because walking off a
ledge (`state 0 → 2`) without jumping reuses `vfd`. -/
def canonFinal (s : FState) : FState :=
  if s.state = 0 then
    { s with vy := 0, ymf := 0, vf := 0, orig := 0, diff := 0 }
  else if s.state = 2 ∨ 0 ≤ s8 s.vy then
    { s with vf := s.vfd, orig := 0, diff := 0, state := 2, abPrev := 0 }
  else s

/-- `canonFinal` preserves `stepFinal` up to `canonFinal` (exact bisimulation!). -/
theorem stepFinal_canon (F : Nat → Nat → UInt8) (s : FState) (p : Nat)
    (hvy : s.state = 0 → s.vy = 0 ∧ s.ymf = 0)
    (hvyok : VyOk s.vy s.ymf s.vfd) :
    canonFinal (stepFinal F (canonFinal s) p) = canonFinal (stepFinal F s p) := by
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
    · have h_eq : stepFinal F { s with vf := 0, orig := 0, diff := 0 } p = stepFinal F s p := by
        unfold stepFinal; dsimp only
        have hji_t : (s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1) ↔ True :=
          iff_of_true ⟨h0, hji⟩ trivial
        have hi : initJump (VState.mk s.y s.yhi s.vy s.ymf s.dum 0 s.vfd s.state (s8 s.vx).natAbs (p &&& 0xC0) s.abPrev 0 0 false false) =
            initJump (VState.mk s.y s.yhi s.vy s.ymf s.dum s.vf s.vfd s.state (s8 s.vx).natAbs (p &&& 0xC0) s.abPrev s.orig s.diff false false) := rfl
        simp only [hji_t, ↓reduceIte, decide_true]
        rw [hi]
      rw [h_eq]
    · have hji_f : ¬(s.state = 0 ∧ (p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1) :=
        fun h => hji h.2
      have hv_id : ∀ (f o d : UInt8),
          vPostStep (VState.mk s.y s.yhi s.vy s.ymf s.dum f s.vfd 0 (s8 s.vx).natAbs (p &&& 0xC0) s.abPrev o d false false) false =
          VState.mk s.y s.yhi s.vy s.ymf s.dum f s.vfd 0 (s8 s.vx).natAbs (p &&& 0xC0) s.abPrev o d false false := by
        intros; rfl
      unfold stepFinal
      dsimp only
      simp only [h0, show ¬((p &&& 0xC0) &&& 0x80 ≠ 0 ∧ s.abPrev &&& 0x80 = 0 ∧ s.yhi = 1) from hji,
        true_and, ↓reduceIte, decide_false, hv_id]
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
          have : w.state = 2 := by dsimp [w, vv]; unfold vPostStep; simp [hst2, hne0, imposeGravity_state]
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
      unfold stepFinal
      dsimp only
      simp only [h0, hne0, ↓reduceIte, false_and, decide_false, hxp_eq, hvx_eq, hhs_eq]
      rw [hv_eq]
      dsimp only
      exact hcol_2_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hst_ne hst_ok
    · have hcs : canonFinal s = s := by unfold canonFinal; simp only [h0, h2, ↓reduceIte]
      rw [hcs]

/-- Exact pad alphabets covering **all** 256 controller bytes (`0..255`). -/
def padsG18 : List Nat :=
  [0x00, 0x01, 0x02, 0x03, 0x04,
   0x40, 0x41, 0x42, 0x43,
   0x80, 0x81, 0x82, 0x83, 0x84,
   0xC0, 0xC1, 0xC2, 0xC3]

def padsAUp8 : List Nat := [0x00, 0x01, 0x02, 0x03, 0x80, 0x81, 0x82, 0x83]
def padsADn4 : List Nat := [0x00, 0x01, 0x02, 0x03]

def padsFor (s : FState) : List Nat :=
  if s.state = 0 then padsG18 else padsAUp8

def normPad (s : FState) (p : Nat) : Nat :=
  if s.state = 0 then
    let ab := p &&& 0xC0
    let lr := if p &&& 0x04 ≠ 0 then 0 else p &&& 0x03
    if lr = 0 ∧ p &&& 0x7F ≠ 0 ∧ ab &&& 0x40 = 0 then ab ||| 0x04 else ab ||| lr
  else (p &&& 0x80) ||| (p &&& 0x03)

private theorem normPad_g_mem_check :
    (List.range 256).all (fun p =>
      let ab := p &&& 0xC0
      let lr := if p &&& 0x04 ≠ 0 then 0 else p &&& 0x03
      let q := if lr = 0 ∧ p &&& 0x7F ≠ 0 ∧ ab &&& 0x40 = 0 then ab ||| 0x04 else ab ||| lr
      padsG18.contains q &&
      ((q &&& 0xC0) == ab) &&
      (((if q &&& 0x04 ≠ 0 ∧ q &&& 0x03 ≠ 0 then 0 else q &&& 0x03) ==
        (if p &&& 0x04 ≠ 0 ∧ p &&& 0x03 ≠ 0 then 0 else p &&& 0x03))) &&
      (((q &&& 0x7F != 0) == (p &&& 0x7F != 0)))) = true := by
  decide

private theorem normPad_au_mem_check :
    (List.range 256).all (fun p =>
      let q := (p &&& 0x80) ||| (p &&& 0x03)
      padsAUp8.contains q && ((q &&& 0x80) == (p &&& 0x80)) && ((q &&& 0x03) == (p &&& 0x03)) &&
      (((q &&& 0xC0) &&& 0x80) == ((p &&& 0xC0) &&& 0x80))) = true := by
  decide

theorem normPad_mem (s : FState) (p : Nat) (hp : p < 256) : normPad s p ∈ padsFor s := by
  unfold normPad padsFor
  by_cases h0 : s.state = 0
  · simp only [h0, ↓reduceIte]
    have h := List.all_eq_true.mp normPad_g_mem_check p (List.mem_range.mpr hp)
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    exact h.1.1.1
  · simp only [h0, ↓reduceIte]
    have h := List.all_eq_true.mp normPad_au_mem_check p (List.mem_range.mpr hp)
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    exact h.1.1.1

theorem stepFinal_normPad (F : Nat → Nat → UInt8) (s : FState) (p : Nat) (hp : p < 256)
    (_hsle : s.state ≤ 2) :
    stepFinal F s (normPad s p) = stepFinal F s p := by
  unfold normPad
  by_cases h0 : s.state = 0
  · simp only [h0, ↓reduceIte]
    have h := List.all_eq_true.mp normPad_g_mem_check p (List.mem_range.mpr hp)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hab := h.1.1.2
    have hlr := h.1.2
    have h7f_iff : ((if (if p &&& 0x04 ≠ 0 then 0 else p &&& 0x03) = 0 ∧ p &&& 0x7F ≠ 0 ∧ (p &&& 0xC0) &&& 0x40 = 0
        then (p &&& 0xC0) ||| 0x04 else (p &&& 0xC0) ||| (if p &&& 0x04 ≠ 0 then 0 else p &&& 0x03)) &&& 0x7F ≠ 0) ↔
        (p &&& 0x7F ≠ 0) := by
      simpa [bne_iff_ne] using congrArg (· = true) h.2
    unfold stepFinal vx1Step
    simp only [h0, true_and, hab, hlr, h7f_iff]
  · simp only [h0, ↓reduceIte]
    have h := List.all_eq_true.mp normPad_au_mem_check p (List.mem_range.mpr hp)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have h03 := h.1.2
    have hab80 := h.2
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
        unfold forceOf
        simp only [hab80]
      rw [hfc]
      unfold imposeGravity
      dsimp only
      split <;> rfl
    unfold stepFinal vx1Step xPhysIdx
    simp only [h0, ↓reduceIte, false_and, and_false, h03, hab80, decide_false]
    rw [hv_eq]

/-! ### 4. Monotonic Upper-Bound Function `maxPossible34Air1` -/

/-- Monotonic 16-bit velocity step: `v' := min (cap*256 + 255) (v + add)`. -/
def velStepMono (v : Int) (cap : Int) (add : Nat) : Int :=
  if cap * 256 + 255 ≤ v + add then cap * 256 + 255 else v + add

/-- Iterate `velStepMono` with `cap = 40, add = 456` for `k` frames, accumulating `x24`. -/
def runMono40 : Nat → Nat → Int → Nat
  | 0, x, _ => x
  | k + 1, x, v =>
    let v' := velStepMono v 40 456
    runMono40 k ((x : Int) + 16 * (v' / 256)).toNat v'

/-- Monotonic upper bound on `x24` at frame `34` from state `s` at frame `t`.
Uses `max(0, v0)` to soundly cover both `ProcSkid`'s and side-collision's `vx := 0, xmf := 0` resets. -/
def maxPossible34Air1 (s : FState) (t : Nat) : Nat :=
  if 34 ≤ t then s.x24
  else
    let sp := s8 s.vx
    let v0 : Int := if sp < 0 then 0 else sp * 256 + s.xmf.toNat
    let cap1 : Int := if s.state ≠ 0 ∧ sp.natAbs < 25 then 24 else 40
    let add1 : Nat := if s.state ≠ 0 ∧ sp.natAbs < 25 then (if s.rspd then 416 else 304) else 456
    let v1 := velStepMono v0 cap1 add1
    runMono40 (34 - (t + 1)) ((s.x24 : Int) + 16 * (v1 / 256)).toNat v1

private theorem velStepMono_mono {v1 v2 cap : Int} {add : Nat} (hv : v1 ≤ v2) :
    velStepMono v1 cap add ≤ velStepMono v2 cap add := by
  unfold velStepMono
  split <;> split <;> omega

private theorem runMono40_mono : ∀ (k : Nat) {x1 x2 : Nat} {v1 v2 : Int},
    x1 ≤ x2 → v1 ≤ v2 → -40 * 256 ≤ v1 → runMono40 k x1 v1 ≤ runMono40 k x2 v2
  | 0, _, _, _, _, hx, _, _ => hx
  | k + 1, x1, x2, v1, v2, hx, hv, hlo => by
    unfold runMono40
    have hv' := velStepMono_mono (cap := 40) (add := 456) hv
    have hdiv : velStepMono v1 40 456 / 256 ≤ velStepMono v2 40 456 / 256 := by omega
    have hlo' : -40 * 256 ≤ velStepMono v1 40 456 := by
      unfold velStepMono; split <;> omega
    exact runMono40_mono k (by omega) hv' hlo'

theorem horizStep_le_mono (vj_st lr lrA : Nat) (sp1 : Int) (mf1 : Nat) (maxR : Int) (add : Nat)
    (capMax : Int) (addMax : Nat)
    (hadd : add ≤ addMax) (haddMaxLo : 256 ≤ addMax) (haddMax : addMax ≤ 456)
    (hmax0 : 0 ≤ maxR) (hmax40 : maxR ≤ 40) (hcap : maxR ≤ capMax) (hcap0 : 0 ≤ capMax)
    (hmf : mf1 < 256) (hlo : -40 ≤ sp1) (hhi : sp1 ≤ 40) (hsp_cap : sp1 ≤ capMax) :
    let v0 : Int := if sp1 < 0 then 0 else sp1 * 256 + mf1
    let r := horizStep vj_st lr lrA sp1 mf1 maxR add
    r.1 * 256 + r.2 ≤ velStepMono v0 capMax addMax ∧
    -40 ≤ r.1 ∧ r.1 ≤ 40 := by
  have hdm := Nat.div_add_mod add 256
  have hmod := Nat.mod_lt add (by decide : 0 < 256)
  have htm := Nat.div_add_mod (mf1 + add) 256
  have htmod := Nat.mod_lt (mf1 + add) (by decide : 0 < 256)
  have hv0_nn : 0 ≤ (if sp1 < 0 then (0 : Int) else sp1 * 256 + mf1) := by split <;> omega
  have hv0_ge : sp1 * 256 + mf1 ≤ (if sp1 < 0 then (0 : Int) else sp1 * 256 + mf1) := by split <;> omega
  have hadd_le_cap : ∀ (z : Int), (z ≤ capMax * 256 + 255) →
      (z ≤ (if sp1 < 0 then (0 : Int) else sp1 * 256 + mf1) + addMax) →
      z ≤ velStepMono (if sp1 < 0 then (0 : Int) else sp1 * 256 + mf1) capMax addMax := by
    intro z h1 h2; unfold velStepMono; split <;> omega
  unfold horizStep
  by_cases hrun : vj_st = 0 ∨ lr ≠ 0
  · simp only [hrun, ↓reduceIte]
    by_cases hA : lrA &&& 1 ≠ 0 ∨ (lrA = 0 ∧ sp1 < 0)
    · simp only [hA, ↓reduceIte]
      by_cases hsp : maxR ≤ sp1 + ((mf1 + add) / 256 : Nat)
      · simp only [hsp, ↓reduceIte]
        have h1 : maxR * 256 + ((mf1 + add) % 256 : Nat) ≤ capMax * 256 + 255 := by omega
        have h2 : maxR * 256 + ((mf1 + add) % 256 : Nat) ≤ (if sp1 < 0 then (0 : Int) else sp1 * 256 + mf1) + addMax := by omega
        exact ⟨hadd_le_cap _ h1 h2, by omega, by omega⟩
      · simp only [hsp, ↓reduceIte]
        have h1 : (sp1 + ((mf1 + add) / 256 : Nat)) * 256 + ((mf1 + add) % 256 : Nat) ≤ capMax * 256 + 255 := by omega
        have h2 : (sp1 + ((mf1 + add) / 256 : Nat)) * 256 + ((mf1 + add) % 256 : Nat) ≤ (if sp1 < 0 then (0 : Int) else sp1 * 256 + mf1) + addMax := by omega
        exact ⟨hadd_le_cap _ h1 h2, by omega, by omega⟩
    · simp only [hA, ↓reduceIte]
      by_cases hB : lrA &&& 2 ≠ 0 ∨ (lrA = 0 ∧ 0 < sp1)
      · simp only [hB, ↓reduceIte]
        by_cases hneg : add % 256 > mf1
        · have hsm : (mf1 + 256 - add % 256) % 256 = mf1 + 256 - add % 256 := by omega
          simp only [hneg, ↓reduceIte, hsm]
          by_cases hsp : sp1 - ((add / 256 : Nat) : Int) - 1 < -maxR
          · simp only [hsp, ↓reduceIte]
            exact ⟨hadd_le_cap _ (by omega) (by omega), by omega, by omega⟩
          · simp only [hsp, ↓reduceIte]
            exact ⟨hadd_le_cap _ (by omega) (by omega), by omega, by omega⟩
        · have hsm : (mf1 + 256 - add % 256) % 256 = mf1 - add % 256 := by omega
          simp only [hneg, ↓reduceIte, hsm]
          by_cases hsp : sp1 - ((add / 256 : Nat) : Int) - 0 < -maxR
          · simp only [hsp, ↓reduceIte]
            exact ⟨hadd_le_cap _ (by omega) (by omega), by omega, by omega⟩
          · simp only [hsp, ↓reduceIte]
            exact ⟨hadd_le_cap _ (by omega) (by omega), by omega, by omega⟩
      · simp only [hB, ↓reduceIte]
        exact ⟨hadd_le_cap _ (by omega) (by omega), hlo, hhi⟩
  · simp only [hrun, ↓reduceIte]
    exact ⟨hadd_le_cap _ (by omega) (by omega), hlo, hhi⟩

theorem stepFinal_v_step_le (F : Nat → Nat → UInt8) (s : FState) (p : Nat)
    (hinv : StateInv s) :
    let s' := stepFinal F s p
    let sp := s8 s.vx
    let v0 : Int := if sp < 0 then 0 else sp * 256 + s.xmf.toNat
    let cap1 : Int := if s.state ≠ 0 ∧ sp.natAbs < 25 then 24 else 40
    let add1 : Nat := if s.state ≠ 0 ∧ sp.natAbs < 25 then (if s.rspd then 416 else 304) else 456
    let v1 := velStepMono v0 cap1 add1
    0 ≤ v1 ∧
    s8 s'.vx * 256 + s'.xmf.toNat ≤ v1 ∧
    s'.x24 ≤ ((s.x24 : Int) + 16 * (v1 / 256)).toNat := by
  rcases hinv with ⟨_, hlo, hhi, _, _⟩
  dsimp only
  have hxmf_lt := s.xmf.toNat_lt
  let sp0 := s8 s.vx
  let v0 : Int := if sp0 < 0 then 0 else sp0 * 256 + s.xmf.toNat
  let cap1 : Int := if s.state ≠ 0 ∧ sp0.natAbs < 25 then 24 else 40
  let add1 : Nat := if s.state ≠ 0 ∧ sp0.natAbs < 25 then (if s.rspd then 416 else 304) else 456
  have hcap0 : 0 ≤ cap1 := by dsimp [cap1]; split <;> omega
  have h0_le : 0 ≤ v0 := by dsimp [v0]; split <;> omega
  have hv1_nonneg : 0 ≤ velStepMono v0 cap1 add1 := by unfold velStepMono; split <;> omega
  have hsp0_cap : sp0 ≤ cap1 := by dsimp [cap1]; split <;> omega
  have hadd_cap : ∀ (vj_st lr rtmr0 ab : Nat), (s.state ≠ 0 → vj_st = s.state) →
      capR (xPhysIdx vj_st lr s.md sp0.natAbs s.rspd ab rtmr0).1 ≤ cap1 ∧
      (if s.facing = s.md then fric (xPhysIdx vj_st lr s.md sp0.natAbs s.rspd ab rtmr0).2
       else 2 * fric (xPhysIdx vj_st lr s.md sp0.natAbs s.rspd ab rtmr0).2) ≤ add1 := by
    intro vj_st lr rtmr0 ab hst_eq
    by_cases hair : s.state ≠ 0 ∧ sp0.natAbs < 25
    · dsimp [cap1, add1]; simp only [hair, and_self, ↓reduceIte]
      unfold xPhysIdx; rw [hst_eq hair.1]
      simp only [hair.1, ↓reduceIte,
        show ¬(sp0.natAbs ≥ 0x19) by omega]
      cases hr : s.rspd
      · simp only [Bool.false_eq_true, false_or, show ¬(sp0.natAbs ≥ 0x21) by omega, ↓reduceIte]
        exact ⟨by decide, by split <;> decide⟩
      · simp only [true_or, ↓reduceIte]
        exact ⟨by decide, by split <;> decide⟩
    · dsimp [cap1, add1]; simp only [hair, ↓reduceIte]
      have hc := capR_bounds (xPhysIdx vj_st lr s.md sp0.natAbs s.rspd ab rtmr0).1
      have hf := fric_le_228 (xPhysIdx vj_st lr s.md sp0.natAbs s.rspd ab rtmr0).2
      exact ⟨hc.2, by split <;> omega⟩
  unfold stepFinal
  dsimp only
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
  have hst_eq : s.state ≠ 0 → vj.state = s.state := by
    intro hne; dsimp [vj, pji, pv0]; simp [hne]
  obtain ⟨hc_le, ha_le⟩ := hadd_cap vj.state lr rtmr0 (p &&& 0xC0) hst_eq
  have hvx1 := vx1Step_props vj.state lr s.md sp0.natAbs s.rspd s.vx s.xmf s.facing p hlo hhi
  have hvx1_le_v0 : (if s8 vx1t.1 < 0 then (0 : Int) else s8 vx1t.1 * 256 + vx1t.2.1.toNat) ≤ v0 := by
    rcases hvx1.2.2 with ⟨hv, hm⟩ | ⟨hv, hm⟩
    · rw [hv, hm]; exact Int.le_refl _
    · rw [hv, hm]
      have h00 : (if s8 0 < 0 then (0 : Int) else s8 0 * 256 + (0 : UInt8).toNat) = 0 := by decide
      rw [h00]; exact h0_le
  have hsp1_cap : s8 vx1t.1 ≤ cap1 := by
    rcases hvx1.2.2 with ⟨hv, _⟩ | ⟨hv, _⟩
    · rw [hv]; exact hsp0_cap
    · rw [hv]; rw [show s8 0 = 0 by decide]; exact hcap0
  have hmf1_lt : vx1t.2.1.toNat < 256 := UInt8.toNat_lt _
  have hmaxB := capR_bounds yi
  have haddMaxLo : 256 ≤ add1 := by dsimp [add1]; split <;> (try split) <;> omega
  have haddMax456 : add1 ≤ 456 := by dsimp [add1]; split <;> (try split) <;> omega
  have hh := horizStep_le_mono vj.state lr (lr &&& s.col) (s8 vx1t.1) vx1t.2.1.toNat maxR add
    cap1 add1 ha_le haddMaxLo haddMax456 hmaxB.1 hmaxB.2 hc_le hcap0 hmf1_lt hvx1.1 hvx1.2.1 hsp1_cap
  have hv2_le : sp2t.1 * 256 + sp2t.2 ≤ velStepMono v0 cap1 add1 :=
    Int.le_trans hh.1 (velStepMono_mono hvx1_le_v0)
  have hdiv_le : sp2t.1 ≤ velStepMono v0 cap1 add1 / 256 := by omega
  have hx_le : ((s.x24 : Int) + 16 * sp2t.1).toNat ≤
      ((s.x24 : Int) + 16 * (velStepMono v0 cap1 add1 / 256)).toNat := by omega
  have hs8_vx2 : s8 (b8 sp2t.1) = sp2t.1 :=
    s8_b8_eq_of_band (Int.le_trans (by decide) hh.2.1) (Int.le_trans hh.2.2 (by decide))
  have hmf2_nat : (UInt8.ofNat sp2t.2).toNat ≤ sp2t.2 := by
    change sp2t.2 % 256 ≤ sp2t.2; exact Nat.mod_le _ _
  have hv2_full : s8 (b8 sp2t.1) * 256 + (UInt8.ofNat sp2t.2).toNat ≤ velStepMono v0 cap1 add1 := by
    rw [hs8_vx2]; omega
  refine ⟨hv1_nonneg, ?_, hx_le⟩
  have hcol_bound : ∀ {c1 c2 : Prop} [Decidable c1] [Decidable c2]
      {y vy ymf : UInt8} {st2 : Nat} {vx2 xmf2 : UInt8} {md2 : Nat},
      s8 vx2 * 256 + xmf2.toNat ≤ velStepMono v0 cap1 add1 →
      let t := if c1 then if c2 then (y &&& 0xF0, 0, 0, 0, vx2, xmf2, 0xFF)
               else (y, vy, ymf, st2, 0, 0, if md2 = 1 then 0xFE else if md2 = 2 then 0xFD else 0xFF)
               else (y, vy, ymf, st2, vx2, xmf2, 0xFF)
      s8 t.2.2.2.2.1 * 256 + t.2.2.2.2.2.1.toNat ≤ velStepMono v0 cap1 add1 := by
    intro c1 c2 _ _ _ _ _ _ _ _ _ h
    by_cases h1 : c1
    · by_cases h2 : c2
      · simpa [h1, h2] using h
      · simpa [h1, h2, show s8 0 = 0 by decide] using hv1_nonneg
    · simpa [h1] using h
  exact hcol_bound hv2_full

theorem maxPossible34Air1_canon (s : FState) (t : Nat) :
    maxPossible34Air1 (canonFinal s) t = maxPossible34Air1 s t := by
  unfold maxPossible34Air1 canonFinal
  by_cases h0 : s.state = 0
  · simp [h0]
  · by_cases h2 : s.state = 2 ∨ 0 ≤ s8 s.vy
    · simp [h0, h2]
    · simp [h0, h2]

theorem maxPossible34Air1_step_le (F : Nat → Nat → UInt8) (s : FState) (p : Nat) (t : Nat)
    (hinv : StateInv s) (ht : t < 34) :
    maxPossible34Air1 (stepFinal F s p) (t + 1) ≤ maxPossible34Air1 s t := by
  obtain ⟨hv1_nn, hv'_le, hx'_le⟩ := stepFinal_v_step_le F s p hinv
  have hnt : ¬(34 ≤ t) := by omega
  unfold maxPossible34Air1
  simp only [hnt, ↓reduceIte]
  by_cases ht1 : 34 ≤ t + 1
  · have heq : 34 - (t + 1) = 0 := by omega
    simp only [ht1, ↓reduceIte, heq, runMono40]
    exact hx'_le
  · simp only [ht1, ↓reduceIte]
    have hsub : 34 - (t + 1) = (34 - (t + 2)) + 1 := by omega
    rw [hsub]
    unfold runMono40
    let s' := stepFinal F s p
    let sp := s8 s.vx
    let v0 : Int := if sp < 0 then 0 else sp * 256 + s.xmf.toNat
    let cap1 : Int := if s.state ≠ 0 ∧ sp.natAbs < 25 then 24 else 40
    let add1 : Nat := if s.state ≠ 0 ∧ sp.natAbs < 25 then (if s.rspd then 416 else 304) else 456
    let v1 := velStepMono v0 cap1 add1
    let sp' := s8 s'.vx
    let v0' : Int := if sp' < 0 then 0 else sp' * 256 + s'.xmf.toNat
    let cap1' : Int := if s'.state ≠ 0 ∧ sp'.natAbs < 25 then 24 else 40
    let add1' : Nat := if s'.state ≠ 0 ∧ sp'.natAbs < 25 then (if s'.rspd then 416 else 304) else 456
    have hv0'_le : v0' ≤ v1 := by
      change (if s8 s'.vx < 0 then (0 : Int) else s8 s'.vx * 256 + s'.xmf.toNat) ≤ v1
      by_cases hneg : s8 s'.vx < 0
      · rw [if_pos hneg]; exact hv1_nn
      · rw [if_neg hneg]; exact hv'_le
    have hcap'_le : cap1' ≤ 40 := by dsimp [cap1']; split <;> omega
    have hadd'_le : add1' ≤ 456 := by dsimp [add1']; split <;> (try split) <;> omega
    have hv1'_le : velStepMono v0' cap1' add1' ≤ velStepMono v1 40 456 := by
      unfold velStepMono; split <;> split <;> omega
    have hv0'_nn : 0 ≤ v0' := by dsimp [v0']; split <;> omega
    have hv1_nn' : 0 ≤ v1 := hv1_nn
    have hcap'_nn : 0 ≤ cap1' := by dsimp [cap1']; split <;> omega
    have hv1'_nn : 0 ≤ velStepMono v0' cap1' add1' := by unfold velStepMono; split <;> omega
    have hv1'_lo : -40 * 256 ≤ velStepMono v0' cap1' add1' := by omega
    have hdiv_le : velStepMono v0' cap1' add1' / 256 ≤ velStepMono v1 40 456 / 256 := by omega
    have hv1_div_nn : 0 ≤ v1 / 256 := by omega
    have hv1'_div_nn : 0 ≤ velStepMono v0' cap1' add1' / 256 := by omega
    have hx'_le' : s'.x24 ≤ ((s.x24 : Int) + 16 * (v1 / 256)).toNat := hx'_le
    have hx_le : ((s'.x24 : Int) + 16 * (velStepMono v0' cap1' add1' / 256)).toNat ≤
        (((s.x24 : Int) + 16 * (v1 / 256)).toNat + 16 * (velStepMono v1 40 456 / 256)).toNat := by
      omega
    have hsub2 : 34 - (t + 1 + 1) = 34 - (t + 2) := by omega
    have hmain := runMono40_mono (34 - (t + 2)) hx_le hv1'_le hv1'_lo
    have hL : (match 34 - (t + 1 + 1), ((s'.x24 : Int) + 16 * (velStepMono v0' cap1' add1' / 256)).toNat, velStepMono v0' cap1' add1' with
      | 0, x, _ => x
      | k + 1, x, v => let v' := velStepMono v 40 456; runMono40 k ((x : Int) + 16 * (v' / 256)).toNat v') =
      runMono40 (34 - (t + 2)) ((s'.x24 : Int) + 16 * (velStepMono v0' cap1' add1' / 256)).toNat (velStepMono v0' cap1' add1') := by
      rw [hsub2]
      cases h : 34 - (t + 2) <;> rfl
    exact Nat.le_trans (Nat.le_of_eq hL) hmain

theorem x24_le_maxPossible34Air1 (ps : Nat → Nat) : ∀ t, t ≤ 34 →
    (runFinal ps 34).x24 ≤ maxPossible34Air1 (runFinal ps t) t := by
  intro t ht
  have key : ∀ d, t + d ≤ 34 →
      maxPossible34Air1 (runFinal ps (t + d)) (t + d) ≤ maxPossible34Air1 (runFinal ps t) t := by
    intro d hd
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      have h1 := maxPossible34Air1_step_le F_finalRoom (runFinal ps (t + d)) (ps (t + d)) (t + d)
        (runFinal_stateInv ps (t + d)) (by omega)
      have h2 := ih (by omega)
      exact Nat.le_trans h1 h2
  have h34 := key (34 - t) (by omega)
  have heq : t + (34 - t) = 34 := by omega
  rw [heq] at h34
  simpa [maxPossible34Air1] using h34

/-! ### 5. Sound Merge-Sort + Adjacent Dedup -/

def dedupAdj [DecidableEq α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x = y then dedupAdj (y :: rest) else x :: dedupAdj (y :: rest)

theorem mem_dedupAdj [DecidableEq α] (a : α) : ∀ l : List α, a ∈ l → a ∈ dedupAdj l
  | [], h => h
  | [_], h => h
  | x :: y :: rest, h => by
    simp only [dedupAdj]
    split
    · rename_i heq
      cases List.mem_cons.mp h with
      | inl hx => rw [hx, heq]; exact mem_dedupAdj y (y :: rest) (List.mem_cons_self ..)
      | inr hr => exact mem_dedupAdj a (y :: rest) hr
    · cases List.mem_cons.mp h with
      | inl hx => rw [hx]; exact List.mem_cons_self ..
      | inr hr => exact List.mem_cons_of_mem x (mem_dedupAdj a (y :: rest) hr)

def packKey (s : FState) : Nat :=
  s.x24 * (2 ^ 96) +
  s.vx.toNat * (2 ^ 88) +
  s.xmf.toNat * (2 ^ 80) +
  (if s.rspd then 1 else 0) * (2 ^ 79) +
  (s.rtmr % 16) * (2 ^ 75) +
  s.y.toNat * (2 ^ 67) +
  (s.yhi.toNat % 4) * (2 ^ 65) +
  s.vy.toNat * (2 ^ 57) +
  s.ymf.toNat * (2 ^ 49) +
  s.dum.toNat * (2 ^ 41) +
  s.vf.toNat * (2 ^ 33) +
  s.vfd.toNat * (2 ^ 25) +
  s.orig.toNat * (2 ^ 17) +
  (s.diff.toNat % 4) * (2 ^ 15) +
  (s.state % 4) * (2 ^ 13) +
  (s.facing % 4) * (2 ^ 11) +
  (s.md % 4) * (2 ^ 9) +
  (if s.abPrev &&& 0x80 ≠ 0 then 1 else 0) * (2 ^ 8) +
  s.col

def dedupSort (l : List FState) : List FState :=
  dedupAdj (l.mergeSort fun a b => packKey a ≤ packKey b)

theorem mem_dedupSort (a : FState) (l : List FState) (h : a ∈ l) : a ∈ dedupSort l :=
  mem_dedupAdj a _ (List.mem_mergeSort.mpr h)

/-! ### 6. The 26-Frame Exact Certificate (`native_decide`, 69,709 states, `|cur| = 0` at `t = 26`) -/

def thresh34 : Nat := roomEntryX24 + 10496

theorem thresh34_eq : thresh34 + 244 * 640 = axeTouchCol13 := by
  unfold thresh34 roomEntryX24 axeTouchCol13
  decide

def expandStep (tNext : Nat) (front : List FState) : List FState :=
  let raw := front.foldl (fun acc s =>
    (padsFor s).foldl (fun acc' p =>
      let ns := stepFinal F_finalRoom s p
      if thresh34 ≤ maxPossible34Air1 ns tNext then canonFinal ns :: acc' else acc') acc) []
  dedupSort raw

def finalFrontier : Nat → List FState
  | 0 => [canonFinal entryFinal]
  | k + 1 => expandStep (k + 2) (finalFrontier k)

/-- **Machine-checked DP certificate.** Starting from `entryFinal` (`t = 1`), zero canonical
states survive past frame `26` (`25` steps) with `maxPossible34Air1 ≥ 1073408`. -/
theorem finalRoom_dp_empty_at_26 : finalFrontier 25 = [] := by
  native_decide

private theorem foldl_expand_mem (tNext : Nat) (s0 : FState) (p0 : Nat)
    (front : List FState) (init : List FState)
    (hs0 : s0 ∈ front) (hp0 : p0 ∈ padsFor s0)
    (hkeep : thresh34 ≤ maxPossible34Air1 (stepFinal F_finalRoom s0 p0) tNext) :
    canonFinal (stepFinal F_finalRoom s0 p0) ∈
      front.foldl (fun acc s =>
        (padsFor s).foldl (fun acc' p =>
          let ns := stepFinal F_finalRoom s p
          if thresh34 ≤ maxPossible34Air1 ns tNext then canonFinal ns :: acc' else acc') acc) init := by
  have hinner : ∀ (ps : List Nat) (acc : List FState) (a : FState),
      (a ∈ acc ∨ (p0 ∈ ps ∧ a = canonFinal (stepFinal F_finalRoom s0 p0))) →
      a ∈ ps.foldl (fun acc' p =>
        let ns := stepFinal F_finalRoom s0 p
        if thresh34 ≤ maxPossible34Air1 ns tNext then canonFinal ns :: acc' else acc') acc := by
    intro ps
    induction ps with
    | nil =>
      intro acc a ha
      rcases ha with h | ⟨hp, _⟩
      · exact h
      · cases hp
    | cons p rest ih =>
      intro acc a ha
      simp only [List.foldl_cons]
      apply ih
      rcases ha with hacc | ⟨hp, rfl⟩
      · left; split
        · exact List.mem_cons_of_mem _ hacc
        · exact hacc
      · cases List.mem_cons.mp hp with
        | inl heq =>
          subst heq
          left; simp only [hkeep, ↓reduceIte]; exact List.mem_cons_self ..
        | inr hrest => exact Or.inr ⟨hrest, rfl⟩
  have hmono : ∀ (l : List FState) (acc : List FState) (a : FState),
      a ∈ acc → a ∈ l.foldl (fun acc s =>
        (padsFor s).foldl (fun acc' p =>
          let ns := stepFinal F_finalRoom s p
          if thresh34 ≤ maxPossible34Air1 ns tNext then canonFinal ns :: acc' else acc') acc) acc := by
    have hin : ∀ (s : FState) (ps : List Nat) (acc : List FState) (a : FState),
        a ∈ acc → a ∈ ps.foldl (fun acc' p =>
          let ns := stepFinal F_finalRoom s p
          if thresh34 ≤ maxPossible34Air1 ns tNext then canonFinal ns :: acc' else acc') acc := by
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
    | cons s rest ih =>
      intro acc a ha; simp only [List.foldl_cons]; exact ih _ _ (hin s _ _ _ ha)
  induction front generalizing init with
  | nil => cases hs0
  | cons s rest ih =>
    simp only [List.foldl_cons]
    cases List.mem_cons.mp hs0 with
    | inl heq =>
      subst heq
      exact hmono rest _ _ (hinner (padsFor s0) init _ (Or.inr ⟨hp0, rfl⟩))
    | inr hrest =>
      exact ih _ hrest

theorem mem_finalFrontier (ps : Nat → Nat) (hps : ∀ k, ps k < 256) :
    ∀ k, k < 33 → thresh34 ≤ maxPossible34Air1 (runFinal ps k) (k + 1) →
      canonFinal (runFinal ps k) ∈ finalFrontier k
  | 0, _, _ => List.mem_cons_self ..
  | k + 1, hklt, hk => by
    have hinv := runFinal_stateInv ps k
    have hmono : maxPossible34Air1 (runFinal ps (k + 1)) (k + 2) ≤
        maxPossible34Air1 (runFinal ps k) (k + 1) :=
      maxPossible34Air1_step_le F_finalRoom (runFinal ps k) (ps k) (k + 1) hinv (by omega)
    have hprev := mem_finalFrontier ps hps k (by omega) (Nat.le_trans hk hmono)
    let sc := canonFinal (runFinal ps k)
    have hsc_le2 : sc.state ≤ 2 := by
      dsimp [sc, canonFinal]
      by_cases h0 : (runFinal ps k).state = 0
      · simp [h0]
      · by_cases h2 : (runFinal ps k).state = 2 ∨ 0 ≤ s8 (runFinal ps k).vy
        · simp [h0, h2]
        · simp [h0, h2]; exact hinv.2.2.2.1
    have hstep_eq : canonFinal (stepFinal F_finalRoom sc (normPad sc (ps k))) =
        canonFinal (runFinal ps (k + 1)) := by
      rw [stepFinal_normPad F_finalRoom sc (ps k) (hps k) hsc_le2]
      exact stepFinal_canon F_finalRoom (runFinal ps k) (ps k) hinv.1 hinv.2.2.2.2
    have hkeep : thresh34 ≤ maxPossible34Air1 (stepFinal F_finalRoom sc (normPad sc (ps k))) (k + 2) := by
      rw [← maxPossible34Air1_canon, hstep_eq, maxPossible34Air1_canon]
      exact hk
    unfold finalFrontier expandStep
    apply mem_dedupSort
    rw [← hstep_eq]
    exact foldl_expand_mem (k + 2) sc (normPad sc (ps k)) (finalFrontier k) []
      hprev (normPad_mem sc (ps k) (hps k)) hkeep

theorem runFinal_x24_le_add (ps : Nat → Nat) (t : Nat) :
    ∀ d, (runFinal ps (t + d)).x24 ≤ (runFinal ps t).x24 + d * 640
  | 0 => by simp
  | d + 1 => by
    have ih := runFinal_x24_le_add ps t d
    have hs := stepFinal_x24_le_add_640 F_finalRoom (runFinal ps (t + d)) (ps (t + d))
      (runFinal_stateInv ps (t + d))
    have : t + (d + 1) = (t + d) + 1 := by omega
    rw [this]; simp only [runFinal]; omega

/-- **Headline Theorem (Target A — 8-4 Final Room 279, zero `hprof`, zero `hstep`).**
For **every** controller byte sequence `ps : Nat → Nat` (`ps k < 256`) and **every** step index `n`
from `entryFinal` (`t = 1`, `f = 17588`), reaching `axeTouchCol13` (`1229568`) requires `278 ≤ n`,
i.e., at least **`279` room frames** (`t = n + 1 ≥ 279`, matching `f = 17588..17866`). -/
theorem finalRoom_frames_ge_279_cert (ps : Nat → Nat) (hps : ∀ k, ps k < 256) (n : Nat)
    (haxe : axeTouchCol13 ≤ (runFinal ps n).x24) :
    279 ≤ n + 1 := by
  by_cases hlt : 279 ≤ n + 1
  · exact hlt
  · exfalso
    have hn_le : n ≤ 277 := by omega
    have hmax34_lt : maxPossible34Air1 (runFinal ps 25) 26 < thresh34 := by
      by_cases hge : thresh34 ≤ maxPossible34Air1 (runFinal ps 25) 26
      · exfalso
        have hmem := mem_finalFrontier ps hps 25 (by omega) hge
        rw [finalRoom_dp_empty_at_26] at hmem
        cases hmem
      · omega
    have h34_lt : (runFinal ps 33).x24 < thresh34 := by
      have key : ∀ d, 26 + d ≤ 34 →
          maxPossible34Air1 (runFinal ps (25 + d)) (26 + d) ≤ maxPossible34Air1 (runFinal ps 25) 26 := by
        intro d hd
        induction d with
        | zero => exact Nat.le_refl _
        | succ d ih =>
          have h1 := maxPossible34Air1_step_le F_finalRoom (runFinal ps (25 + d)) (ps (25 + d)) (26 + d)
            (runFinal_stateInv ps (25 + d)) (by omega)
          have h2 := ih (by omega)
          exact Nat.le_trans h1 h2
      have h8 := key 8 (by omega)
      have h34eq : maxPossible34Air1 (runFinal ps 33) 34 = (runFinal ps 33).x24 := by
        simp [maxPossible34Air1]
      rw [h34eq] at h8
      omega
    by_cases h33 : n ≤ 33
    · have hbd := runFinal_x24_le_add ps 0 n
      rw [Nat.zero_add] at hbd
      have h0eq : (runFinal ps 0).x24 = 1062912 := rfl
      rw [h0eq] at hbd
      unfold axeTouchCol13 roomEntryX24 at haxe
      omega
    · have hbd := runFinal_x24_le_add ps 33 (n - 33)
      have heq : 33 + (n - 33) = n := by omega
      rw [heq] at hbd
      have hmul : (n - 33) * 640 ≤ 244 * 640 := Nat.mul_le_mul_right 640 (by omega)
      have hteq := thresh34_eq
      omega

#print axioms rawA3FAPages16_18
#print axioms climbUpper_smbPrg
#print axioms entry_pipe_not_climb
#print axioms stepFinal_normPad
#print axioms stepFinal_canon
#print axioms stepFinal_v_step_le
#print axioms finalRoom_dp_empty_at_26
#print axioms finalRoom_frames_ge_279_cert

end NesMario.Endgame.FinalRoomCert
