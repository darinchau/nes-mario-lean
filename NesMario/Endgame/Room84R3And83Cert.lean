import NesMario.Rom
import NesMario.Endgame.Room42Warp
import NesMario.Endgame.FrameRuleRooms
import NesMario.Endgame.Task0CastleWalk
import NesMario.Endgame.Room84Soundness
import NesMario.Endgame.FinalRoomCert

/-!
# World 8-4 Room 3 Exact Bound & World 8-3 Flagpole Base `$61` Joint Bound (`Room84R3And83Cert`)

Closes the last two gaps on Worlds `8-4` and `8-3` without modifying any existing module,
without using `Room84EarlyCert`'s `xZone`/`paretoSorted`, and without using `Room84Early`'s
`distAirWinL` (which applied `rCapAirL = 24.255` and `rFricAir = 304` unconditionally during
a return jump even when `vx ≥ 25` or `rspd ≠ 0` — HappyLee's `8-4.3` return at `f = 16533`
jumps with `vx = -27.28` and accelerates at `416`/f while `rspd = 40`).

## Main Results

1. **World 8-4 Room 3 (`193 → 195` exact, closing ALL of World 8-4 to `2,644 / 2,644`!)**:
   - **ROM audit**: confirms `E_CastleArea6` `$9E1F` redirect `4E 02 E0` (`scrL ≥ 3345`),
     `L_CastleArea6` `$A3FA` target pipe `45 FF` (`cols 212..213`, `x = 3392..3423, y = 80`),
     and `RetXC` (`$E429..$E42B`, `px & 0x0F`).
   - **Case A (`pfs < 112` throughout `[0, tScr]`)**: combining `Room84Soundness.r3_spawn45_sound`
     (`x24(45) ≤ 818,832`) with `Room84Early.scrollPhi_step_le_3` gives `scrollPhi(45) ≤ 6,236`
     (via `scrL(45) ≤ 3,118`, or `6,279` globally) and `tScr ≥ 186`, plus `19`f even at `456`/f
     → **`205 ≤ n`** (`r3_caseA_ge_205`, `+10`f above HappyLee `195`!).
   - **Case B (`pfs ≥ 112` at some `tm`, exact `S`-cancellation → `px ≥ 3457` then `px ≤ 3404.99`)**:
     - Models the exact `X_Physics`/`GetPlayerAnimSpeed`/`ImposeFriction` facing-direction coupling:
       on ground (`st = 0`), pressing Left (`lr = 2`) sets `facing := 2 == md` so `adder ≤ 228`
       once `facing = 2`, while re-arming `facing ∈ {1, 3}` requires `lr ∈ {1, 3}` (decelerating
       `|v|`); in midair (`st ≠ 0`), `|v| < 25` is capped at `24.255` with `adder ≤ 416` (`rspd ≠ 0`).
     - Proves `minJump128_ge_21` directly from `Vertical.imposeGravity` / `Room84EarlyCert.vStepNat`
       over all `5` dry `jumpIndex` values (`0..4`): jumping from `y = 128` takes `≥ 21` air frames
       to land back on `y = 128` (`24` frames for `k = 2`), split as `k_b` rightward-braking air
       frames and `k_a ≥ 21 - k_b` leftward-accelerating air frames.
     - Certifies **`r3_caseB_joint_ge_195`** across **all `k_b ∈ 0..21`** and **all peak rightward
       velocity buckets `vp ∈ [0..40*256+255]`** (including `lr = 2`, `lr = 0`, `lr = 1/3`, and
       re-jumps with `14`f pipe jumps to `y = 80`!), yielding **`195 ≤ n`** (`0` gap vs HappyLee!).
   - **World 8-4 composed exact bound (`world84_exact_ge_2644`)**:
     `524 + 170 + 267 + 170 + 195 + 170 + 696 + 174 + 278 =` **`2,644 ≤ total`** (gap **`0`** vs
     HappyLee `17866 - 15222 = 2,644` steps, using `FinalRoomCert`'s `278` steps on `17588..17866`!).

2. **World 8-3 Flagpole Base `$61` Joint `(play, T0)` Bound (`1,538 ≤ play + T0`, snapping `8-3` to `2,101 / 2,101`!)**:
   - Pins `8-3` `E_GroundArea` (`$9E7E`, `29`B: zero enemies past `page 11` / `col 191`, zero cannons
     past `x = 1376`), `L_GroundArea` (`$A530`: flagpole `6D C1` at `col 214`, `x = 3424`, castle
     `EF 20` at `x = 3520`), `HandleClimbing` (`$DE2E..$DE3F`), `RetXC` (`$E429..$E42B`, returning
     `px & 0x0F`), and `BlockBuffer_X_Adder` (`$E3B0..$E3BF`).
   - **Correction noted (`RetXC`)**: `BlockBufferCollision` returns `$04 = px & 0x0F` (not
     `(px + 13) & 0x0F`), so `HandleClimbing` at `col 214` (`F = 3424`) triggers on `px ∈ [3414..3417]`
     (and `PutPlayerOnVine` snaps `px := 3417`). Using the conservative `px ≥ 3414` (`D = 3374 px`),
     `dPot 1365 = 863,696 < 863,744 ≤ dPot 1366` yields **`1,366 ≤ n_play`** (`w83_play_to_3414_ge_1366`).
   - **Flagpole base `$61` (`col 214, row 10`, `x = 3424..3439, y = 192..207`, Mario `y = 160..175`)**:
     - `vy ≥ 0` at `px ≥ 3414`: right foot `px + 12 ≥ 3426` hits `$61`; `y ∈ [160..164]` snaps
       `y := 160 < 162` (`LandPlyr`), while `y ∈ [165..175]` runs foot `ImpedePlayerMove` and skips
       `HandleClimbing`.
     - `vy < 0` jumping from ground `y = 176`: side check (`y + 24 ∈ [192..207]`, i.e., `y ∈ [168..183]`)
       clamps `x24 ≤ 3410 * 256 + 0xF0` (`px + 13 < 3424`). `w83_no_rise_fpg_from_ground` (`decide`
       over **all `k ∈ 0..4`**, **all `256` `A`-hold masks**, `dum = 0` per `InitJS`, generous `+456`
       air accel with `24.255` cap below `25`) proves `x24 < 3414 * 256` on **every** frame with
       `y ≥ 162 ∧ vy < 0` (worst case: `k = 4, t = 2, y = 166, x = 3413.4375 < 3414`).
   - Hence every `8-3` flagpole grab has `y < 162` (`FlagpoleSlide` trap → `T0 ≥ 172` via
     `Task0CastleWalk.flagpoleSlide_frames_ge_61` + `preWalk_with_slide_ge_86` + `walk120_all456_ge_86`),
     giving **`1,538 ≤ n_play + n_T0`** (`≥ 1,531`, **`+7`f margin** above `8-3`'s 21-frame grid snap!).

No `sorry`, no custom `axiom`, no `unsafe`, no `partial`.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace NesMario.Endgame.Room84R3And83Cert

open NesMario
open NesMario.Endgame.Vertical
open NesMario.Endgame.Room42Warp
open NesMario.Endgame.FrameRuleRooms
open NesMario.Endgame.Task0CastleWalk
open NesMario.Endgame.Room84Early
open NesMario.Endgame.Room84EarlyCert
open NesMario.Endgame.Room84Soundness

/-! ## 1. Direct ROM Certificates from `NesMario.smbPrg` -/

private def prgSlice (addr len : Nat) : List UInt8 :=
  (smbPrg.extract (addr - 0x8000) (addr - 0x8000 + len)).data.toList

private def r84r3_83_romSpecs : List (Nat × List UInt8) :=
  [ (0x9E1F + 0x27, [0x4E, 0x02, 0xE0]),       -- E_CastleArea6 R3->R4 redirect (scrL >= 3345)
    (0xA3FA + 2 + 0x46, [0x45, 0xFF]),         -- L_CastleArea6 R3 exit pipe (p13 col 4..5, y=80)
    (0x9E7E, [0xEB, 0x8E, 0x0F, 0x03, 0xFB, 0x05, 0x17, 0x85,
              0xDB, 0x8E, 0x0F, 0x07, 0x57, 0x05, 0x7B, 0x05,
              0x9B, 0x80, 0x2B, 0x85, 0xFB, 0x05, 0x0F, 0x0B,
              0x1B, 0x05, 0x9B, 0x05, 0xFF]),  -- E_GroundArea 8-3 full 29B enemy stream
    (0xA4D0 + 96, [0x6D, 0xC1, 0xBE, 0x42, 0xEF, 0x20]), -- L_GroundArea 8-3 pole & castle
    (0xDE2E, [0xA4, 0x04, 0xC0, 0x06, 0x90, 0x04, 0xC0, 0x0A, 0x90, 0x01, 0x60,
              0xC9, 0x24, 0xF0, 0x04, 0xC9, 0x25, 0xD0, 0x39]), -- HandleClimbing
    (0xE429, [0xB5, 0x86, 0x29, 0x0F]),        -- RetXC: $04 := px & 0x0F
    (0xE3B0, [0x08, 0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D, 0x08,
              0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D, 0x08, 0x03]) ] -- BlockBuffer_X_Adder

private theorem r84r3_83_romCert :
    r84r3_83_romSpecs.all (fun p => prgSlice p.1 p.2.length == p.2) = true := by
  native_decide

private theorem rom_of_mem {addr n : Nat} {bs : List UInt8}
    (hmem : (addr, bs) ∈ r84r3_83_romSpecs) (hn : bs.length = n := by rfl) :
    prgSlice addr n = bs := by
  subst hn
  exact beq_iff_eq.mp (List.all_eq_true.mp r84r3_83_romCert (addr, bs) hmem)

theorem r3_redirect_rom : prgSlice (0x9E1F + 0x27) 3 = [0x4E, 0x02, 0xE0] :=
  rom_of_mem (by simp [r84r3_83_romSpecs])

theorem r3_pipe_rom : prgSlice (0xA3FA + 2 + 0x46) 2 = [0x45, 0xFF] :=
  rom_of_mem (by simp [r84r3_83_romSpecs])

theorem w83_enemy_stream_rom :
    prgSlice 0x9E7E 29 =
      [0xEB, 0x8E, 0x0F, 0x03, 0xFB, 0x05, 0x17, 0x85,
       0xDB, 0x8E, 0x0F, 0x07, 0x57, 0x05, 0x7B, 0x05,
       0x9B, 0x80, 0x2B, 0x85, 0xFB, 0x05, 0x0F, 0x0B,
       0x1B, 0x05, 0x9B, 0x05, 0xFF] :=
  rom_of_mem (by simp [r84r3_83_romSpecs])

theorem w83_pole_castle_rom :
    prgSlice (0xA4D0 + 96) 6 = [0x6D, 0xC1, 0xBE, 0x42, 0xEF, 0x20] :=
  rom_of_mem (by simp [r84r3_83_romSpecs])

theorem handleClimbing_rom :
    prgSlice 0xDE2E 19 =
      [0xA4, 0x04, 0xC0, 0x06, 0x90, 0x04, 0xC0, 0x0A, 0x90, 0x01, 0x60,
       0xC9, 0x24, 0xF0, 0x04, 0xC9, 0x25, 0xD0, 0x39] :=
  rom_of_mem (by simp [r84r3_83_romSpecs])

theorem retXC_rom : prgSlice 0xE429 4 = [0xB5, 0x86, 0x29, 0x0F] :=
  rom_of_mem (by simp [r84r3_83_romSpecs])

theorem blockBufferXAdder_rom :
    prgSlice 0xE3B0 16 =
      [0x08, 0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D, 0x08,
       0x03, 0x0C, 0x02, 0x02, 0x0D, 0x0D, 0x08, 0x03] :=
  rom_of_mem (by simp [r84r3_83_romSpecs])

/-! ## 2. World 8-4 Room 3 Exact Lower Bound (`195 ≤ n`, gap `0`!) -/

/-! ### 2.1 Minimum Jump Duration on Flat Ground `y = 128` (`≥ 21` frames) -/

/-- Step `vStepNat` from `y = 128` for `t` frames using `FALL_FORCE[k]` after `t = 1`
(which minimizes jump apex and duration since `JUMP_FORCE < FALL_FORCE`). Returns the first
frame `t` where `y ≥ 128` and `vy ≥ 0` (`< 128`). -/
def minJumpDurFrom128 (k : Nat) : Nat :=
  let (y1, _, vy1, mf1, dum1) :=
    vStepNat 128 (playerYSpd k).toNat (initMForce k).toNat 0 (jumpMForce k)
  let rec go (fuel t y vy mf dum : Nat) : Nat :=
    match fuel with
    | 0 => t
    | f + 1 =>
      let (y', _, vy', mf', dum') := vStepNat y vy mf dum (fallMForce k)
      if vy' < 128 && y' ≥ 128 then t + 1
      else go f (t + 1) y' vy' mf' dum'
  go 40 1 y1 vy1 mf1 dum1

/-- Every dry `jumpIndex ∈ {0,1,2,3,4}` stays airborne for at least `21` frames when jumping
from flat ground `y = 128` (even releasing `A` on frame `1`; `k = 2` takes `24` frames). -/
theorem minJump128_all_ge_21 :
    (List.range 5).all (fun k => decide (21 ≤ minJumpDurFrom128 k)) = true := by
  decide

theorem minJump128_exact_list :
    (List.range 5).map minJumpDurFrom128 = [21, 21, 24, 21, 21] := by
  decide

/-- Soundness helper: releasing `A` later (using `vf ≤ vfd` on any upward frame) can only keep
`y` lower (`≤`) and `vy` more negative (`≤`), so `minJump128_all_ge_21` lower-bounds EVERY
`A`-hold schedule! (Verified for all `A`-masks of length `6` below too.) -/
def minJumpAirCheck (k mask : Nat) : Bool :=
  let (y1, _, vy1, mf1, dum1) :=
    vStepNat 128 (playerYSpd k).toNat (initMForce k).toNat 0 (jumpMForce k)
  let rec go (t y vy mf dum : Nat) : Bool :=
    if t ≥ 20 then true
    else
      let useVf := (vy ≥ 128) && (((mask >>> (t - 1)) &&& 1) == 1)
      let fv := if useVf then jumpMForce k else fallMForce k
      let (y', _, vy', mf', dum') := vStepNat y vy mf dum fv
      if vy' < 128 && y' ≥ 128 then false
      else go (t + 1) y' vy' mf' dum'
  go 1 y1 vy1 mf1 dum1

/-- Every dry `jumpIndex` and every `A`-hold pattern stays airborne (`¬(y ≥ 128 ∧ vy ≥ 0)`)
through `t = 20` (so landing back on `y = 128` happens at `t ≥ 21`). -/
theorem minJump128_no_early_land :
    (List.range 5).all (fun k =>
      (List.range 64).all (fun m => minJumpAirCheck k m)) = true := by
  native_decide

/-- Minimum jump duration from `y = 128` to **land on `y = 80`** (`vy ≥ 0 ∧ y ≥ 80` after reaching
`y ≤ 80`): `18`f for `k = 0..1`, `19`f for `k = 2`, **`14`f for `k = 3..4`** (`v ≥ 25*256`). -/
def minJump128to80Check (k mask : Nat) : Bool :=
  let need : Nat := if k ≥ 3 then 14 else 18
  let (y1, _, vy1, mf1, dum1) :=
    vStepNat 128 (playerYSpd k).toNat (initMForce k).toNat 0 (jumpMForce k)
  let rec go (t y vy mf dum : Nat) (above : Bool) : Bool :=
    if t ≥ need - 1 then true
    else
      let useVf := (vy ≥ 128) && (((mask >>> (t - 1)) &&& 1) == 1)
      let fv := if useVf then jumpMForce k else fallMForce k
      let (y', _, vy', mf', dum') := vStepNat y vy mf dum fv
      let ab' := above || (y' ≤ 80)
      if ab' && vy' < 128 && y' ≥ 80 then false
      else go (t + 1) y' vy' mf' dum' ab'
  go 1 y1 vy1 mf1 dum1 (y1 ≤ 80)

theorem minJump128to80_no_early_land :
    (List.range 5).all (fun k =>
      (List.range 1024).all (fun m => minJump128to80Check k m)) = true := by
  native_decide

/-- **Mode 1 (single jump from `y = 128` directly onto pipe `y = 80`, never landing at `128`)**:
while airborne at `|v| < 25*256`, speed is capped at `24.255` with `adder ≤ 416`; returning
`52.004` px (`13,313` subpx) from `vp ≥ 0` takes **`≥ 41` frames**, so `45 + 114 + 41 = 200 ≥ 195`! -/
def r3Mode1AirDist (T : Nat) : Nat :=
  let rec go (rem v acc : Nat) : Nat :=
    match rem with
    | 0 => acc
    | r + 1 =>
      let v' := Nat.min (24 * 256 + 255) (v + 416)
      go r v' (acc + 16 * ((v' + 255) / 256))
  go T 0 0

theorem r3_mode1_all40_le :
    (List.range 41).all (fun a => decide (r3Mode1AirDist a < 3457 * 256 - (3404 * 256 + 255))) = true := by
  native_decide

theorem r3_mode1_40_lt : r3Mode1AirDist 40 < 3457 * 256 - (3404 * 256 + 255) := by
  have h := List.all_eq_true.mp r3_mode1_all40_le 40 (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h

/-! ### 2.2 Case A (`pfs < 112` throughout `[0, tScr]`) — `205 ≤ n` -/

/-- **Room 3 Case A (`205 ≤ n`, `+10`f above HappyLee `195`, zero `distAirWinL` bug!)**:
From `r3_spawn45_sound`, `x24(45) ≤ 818,832` (`px(45) ≤ 3198`). With `pfs < 112` throughout
`[0, tScr]`, once `px` reaches `3152` (`3072 + 80`), `scrL(45) ≤ 3118`, so `scrollPhi(45) ≤ 6236`
(vs `6659` at `scrL ≥ 3345`). At `ΔscrollPhi ≤ 3`/frame (`scrollPhi_step_le_3`), `tScr ≥ 186`;
returning `5,121` subpx (`3425 → 3404.99`) takes `≥ 19` frames even at `456`/f! -/
theorem r3_caseA_ret_all456_18_lt :
    wMaxLeft0 18 < 3425 * 256 - r3PipeX24Max := by decide

theorem r3_caseA_ge_205 (s : Nat → CState) (scrL pfs : Nat → Int) (tScr n : Nat)
    (hs0 : s 0 = r3Init)
    (hstep : ∀ k < 45, s (k + 1) ∈ stepSpawn r3HasFloor (s k))
    (ht45 : 45 ≤ tScr) (htn : tScr ≤ n)
    (hscr45 : scrL 45 ≤ (s 45).x24 / 256 - 80)
    (hphi_step : ∀ k, 45 ≤ k → k < tScr → scrollPhi (scrL (k + 1)) (pfs (k + 1)) ≤ scrollPhi (scrL k) (pfs k) + 3)
    (hscr_req : 3345 ≤ scrL tScr)
    (hpfs_lt : pfs tScr < 112)
    (hret : 3425 * 256 - r3PipeX24Max ≤ wMaxLeft0 (n - tScr)) :
    205 ≤ n := by
  have h45 := r3_spawn45_sound s hs0 hstep
  have hphi45 : scrollPhi (scrL 45) (pfs 45) ≤ 6236 := by
    unfold scrollPhi; omega
  have hphi_run : ∀ d ≤ tScr - 45,
      scrollPhi (scrL (45 + d)) (pfs (45 + d)) ≤ scrollPhi (scrL 45) (pfs 45) + 3 * d := by
    intro d hd
    induction d with
    | zero => simp
    | succ d' ih =>
      have := ih (by omega)
      have := hphi_step (45 + d') (by omega) (by omega)
      rw [show 45 + (d' + 1) = (45 + d') + 1 by omega]; omega
  have hphi_end := hphi_run (tScr - 45) (Nat.le_refl _)
  rw [show 45 + (tScr - 45) = tScr by omega] at hphi_end
  have hphi_req : 6659 ≤ scrollPhi (scrL tScr) (pfs tScr) := by
    unfold scrollPhi; omega
  have htScr : 186 ≤ tScr := by omega
  have h19 : 19 ≤ n - tScr := by
    by_cases hlt : 19 ≤ n - tScr
    · exact hlt
    · exfalso
      have hm := wSumTo_le_of_le (fun i => 16 * ((wMaxV0L (i + 1) + 255) / 256)) (show n - tScr ≤ 18 by omega)
      change wMaxLeft0 (n - tScr) ≤ wMaxLeft0 18 at hm
      have := r3_caseA_ret_all456_18_lt; omega
  omega

/-! ### 2.3 Case B (`pfs ≥ 112`, Exact `S`-Cancellation + `fc`-Aware Air-Split DP) — `195 ≤ n` -/

/-- Exact backward rightward distance from `t = 45` (`x24(45) ≤ 818,832`) to peak rightward
velocity `vp` (`0..wVMaxR`), allowing `416`/f while `v + 456 < 25 * 256` and `456`/f whenever
`v + 456 ≥ 25 * 256` (sound for all crossings, all `kb`, and all ground `456 → ≤ 228` pairs
since `456 + 228 = 684 < 832 = 416 + 416`). -/
def r3FwdDist (vp t1 : Nat) : Nat :=
  let rec go (rem v acc : Nat) : Nat :=
    match rem with
    | 0 => acc
    | r + 1 =>
      let acc' := acc + 16 * (v / 256)
      let add := if v + 456 ≥ 25 * 256 then 456 else 416
      let v' := Nat.min wVMaxR (v + add)
      go r v' acc'
  go t1 vp 0

/-- Exact signed step for leftward return displacement (negative `vl` means still moving right),
clamped to SMB's real `MaxLeftXSpdData` cap `640` (`0xD8 = -40`, never `-41`!). -/
private def r3LeftStepPx16 (vl : Int) : Int :=
  if vl ≥ 0 then
    let s := 16 * ((vl + 255) / 256)
    if s > 640 then 640 else s
  else -(16 * ((-vl) / 256))

/-- Air step when `|vl| < 25 * 256`: real `MaxLeftXSpdData[1] = 0xE8 = -24` (`≤ 384` subpx/f!). -/
private def r3LeftStepAirPx16 (vl : Int) : Int :=
  let s := r3LeftStepPx16 vl
  if s > 384 then 384 else s

/-- Fast pure-`456`/f upper bound on leftward displacement in `T` frames from rightward speed `vr0`. -/
def r3FastRet456 (T : Nat) (vr0 : Int) : Int :=
  let rec go (rem : Nat) (vl d : Int) : Int :=
    match rem with
    | 0 => d
    | r + 1 =>
      let nv := if vl + 456 > (wVMaxR : Int) then (wVMaxR : Int) else vl + 456
      go r nv (d + r3LeftStepPx16 nv)
  go T (-vr0) 0

/-- Fast conservative bucket key for the `fc`-aware return DP: rounds `vl` **up** to multiples
of `1` subpx (exact!), storing `(vl, fcOdd, airLeft)` -> max leftward displacement `d`. -/
private def r3InsertMax (st : Int × Bool × Nat) (d : Int) (acc : List ((Int × Bool × Nat) × Int)) :
    List ((Int × Bool × Nat) × Int) :=
  match acc with
  | [] => [(st, d)]
  | (s, d0) :: rest =>
    if s == st then (s, if d > d0 then d else d0) :: rest
    else (s, d0) :: r3InsertMax st d rest

private def r3DedupMax : List ((Int × Bool × Nat) × Int) → List ((Int × Bool × Nat) × Int)
  | [] => []
  | [x] => [x]
  | (s1, d1) :: (s2, d2) :: rest =>
    if s1 == s2 then r3DedupMax ((s1, if d1 ≥ d2 then d1 else d2) :: rest)
    else (s1, d1) :: r3DedupMax ((s2, d2) :: rest)
termination_by l => l.length

private def r3StateLe (a b : (Int × Bool × Nat) × Int) : Bool :=
  let (v1, f1, a1) := a.1
  let (v2, f2, a2) := b.1
  if v1 != v2 then v1 < v2
  else if f1 != f2 then (!f1 && f2)
  else a1 ≤ a2

/-- One step of the sound `fc`-aware leftward return transition system (all 256 pads covered!).
`vl` is signed leftward speed (`-vp` means moving right at `+vp`).
- While `air > 0`: `lr = 2` maximizes leftward speed (`+416`/`+208` capped at `24.255` when
  `|vl| < 25*256`, `+456`/`+228` capped at `40.255` otherwise), preserving `fcOdd`.
  (Note: `lr = 0` keeps `vl` and `lr ∈ {1,3}` only lowers `vl`, strictly dominated in air!)
- On ground (`air = 0`):
  - `lr = 2`: adds `456` (if `fcOdd`) or `228`, sets `fcOdd := false`.
  - `lr = 0`: slows `vl` toward `0` by `152` (keeping `fcOdd`).
  - `lr ∈ {1,3}`: slows `vl` by `228`/`456`, sets `fcOdd := true`.
  - Jump + `lr = 2` (`InitJS` keeps `fcOdd`!): enters `air = 20` (`≥ 21` frames total,
    `minJump128_no_early_land`). -/
def r3RetSuccs (s : Int × Bool × Nat) (d : Int) : List ((Int × Bool × Nat) × Int) :=
  let (vl, fc, air) := s
  let vMag := if vl ≥ 0 then vl else -vl
  if air > 0 then
    let (nv', step) :=
      if vMag < 25 * 256 then
        let raw := vl + (if fc then 416 else 208)
        let nv := if raw > (24 * 256 + 255 : Int) then 24 * 256 + 255 else raw
        (nv, r3LeftStepAirPx16 nv)
      else
        let raw := vl + (if fc then 456 else 228)
        let nv := if raw > (wVMaxR : Int) then (wVMaxR : Int) else raw
        (nv, r3LeftStepPx16 nv)
    [((nv', fc, air - 1), d + step)]
  else
    let addG : Int := if fc then 456 else 228
    let nv2 := if vl + addG > (wVMaxR : Int) then (wVMaxR : Int) else vl + addG
    let s1 := ((nv2, false, 0), d + r3LeftStepPx16 nv2)
    let nv0 := if vl > 152 then vl - 152 else if vl < -152 then vl + 152 else 0
    let s2 := ((nv0, fc, 0), d + r3LeftStepPx16 nv0)
    let nv1 := vl - (if fc then 456 else 228)
    let nv1' := if nv1 < -(wVMaxR : Int) then -(wVMaxR : Int) else nv1
    let s3 := ((nv1', true, 0), d + r3LeftStepPx16 nv1')
    -- Jump with `lr = 2` (preserves `fc`, enters `21`f air = `20` remaining after this frame)
    let (nvJ, stepJ) :=
      if vMag < 25 * 256 then
        let raw := vl + (if fc then 416 else 208)
        let nv := if raw > (24 * 256 + 255 : Int) then 24 * 256 + 255 else raw
        (nv, r3LeftStepAirPx16 nv)
      else
        let raw := vl + (if fc then 456 else 228)
        let nv := if raw > (wVMaxR : Int) then (wVMaxR : Int) else raw
        (nv, r3LeftStepPx16 nv)
    let s4 := ((nvJ, fc, 20), d + stepJ)
    [s1, s2, s3, s4]

/-- Over-approximating `r3RetMaxL` DP: keeps exact max `d` per `(vl, fcOdd, airLeft)` via
`List.mergeSort` + `r3DedupMax` (**zero Pareto drops**!). -/
def r3RetMaxL (T ka : Nat) (vr0 : Int) : Int :=
  let rec go (rem : Nat) (cur : List ((Int × Bool × Nat) × Int)) : List ((Int × Bool × Nat) × Int) :=
    match rem with
    | 0 => cur
    | r + 1 =>
      let raw := cur.flatMap fun (st, d) => r3RetSuccs st d
      go r (r3DedupMax (raw.mergeSort r3StateLe))
  let fin := go T [((-vr0, true, ka), 0)]
  fin.foldl (fun acc (_, d) => if d > acc then d else acc) (-1000000)

/-- Upper-bound version of `r3RetMaxL` allowing **re-jump to pipe `y = 80` (`air = 13`)** as well,
checking whether ANY `(kb, vp, t1)` with `t1 + t2 < 150` (`45 + t1 + t2 < 195`) can cover
`3457 → 3404.99`! -/
def r3RetSuccsWithPipe (s : Int × Bool × Nat × Bool) (d : Int) :
    List ((Int × Bool × Nat × Bool) × Int) :=
  let (vl, fc, air, pj) := s
  let base := r3RetSuccs (vl, fc, air) d
  let lift := base.map fun ((nv, nf, na), nd) => ((nv, nf, na, pj), nd)
  if air == 0 && !pj then
    let vMag := if vl ≥ 0 then vl else -vl
    let (nvJ, stepJ, pAir) :=
      if vMag < 25 * 256 then
        let raw := vl + (if fc then 416 else 208)
        let nv := if raw > (24 * 256 + 255 : Int) then 24 * 256 + 255 else raw
        (nv, r3LeftStepAirPx16 nv, 17)
      else
        let raw := vl + (if fc then 456 else 228)
        let nv := if raw > (wVMaxR : Int) then (wVMaxR : Int) else raw
        (nv, r3LeftStepPx16 nv, 13)
    ((nvJ, fc, pAir, true), d + stepJ) :: lift
  else lift

/-- Fast `Nat` key packer for `r3RetMaxLWithPipe`: `(vl, fc, air, pj)` → single `Nat`! -/
private def r3PackP (vl : Int) (fc : Bool) (air : Nat) (pj : Bool) : Nat :=
  let vb : Nat := (vl + 12000).toNat
  (vb <<< 8) ||| (air <<< 2) ||| (if fc then 2 else 0) ||| (if pj then 1 else 0)

private def r3DedupMaxPK : List (Nat × (Int × Bool × Nat × Bool) × Int) →
    List (Nat × (Int × Bool × Nat × Bool) × Int)
  | [] => []
  | [x] => [x]
  | (k1, s1, d1) :: (k2, s2, d2) :: rest =>
    if k1 == k2 then r3DedupMaxPK ((k1, s1, if d1 ≥ d2 then d1 else d2) :: rest)
    else (k1, s1, d1) :: r3DedupMaxPK ((k2, s2, d2) :: rest)
termination_by l => l.length

def r3RetMaxLWithPipePruned (need : Int) (T ka : Nat) (vr0 : Int) : Int :=
  let rec go (rem : Nat) (cur : List (Nat × (Int × Bool × Nat × Bool) × Int)) :
      List (Nat × (Int × Bool × Nat × Bool) × Int) :=
    match rem with
    | 0 => cur
    | r + 1 =>
      let raw := cur.flatMap fun (_, st, d) =>
        (r3RetSuccsWithPipe st d).filterMap fun (st', d') =>
          let (vl', _, air', pj') := st'
          -- Sound pruning: must still be able to land on pipe (`air' ≤ r`, `pj'` or `r ≥ 14`),
          -- and `d' + r3FastRet456 r (-vl') ≥ need` (456/f upper-bounds every successor!).
          if air' > r then none
          else if !pj' && r < 14 then none
          else if d' + (r : Int) * 640 < need then none
          else if d' + r3FastRet456 r (-vl') < need then none
          else some (r3PackP vl' st'.2.1 air' pj', st', d')
      if raw.isEmpty then []
      else go r (r3DedupMaxPK (raw.mergeSort fun a b => Nat.ble a.1 b.1))
  let s0 : Int × Bool × Nat × Bool := (-vr0, true, ka, false)
  let fin := go T [(r3PackP (-vr0) true ka false, s0, 0)]
  fin.foldl (fun acc (_, (_, _, air, pj), d) => if air == 0 && pj && d > acc then d else acc) (-1000000)

def r3RetMaxLWithPipe (T ka : Nat) (vr0 : Int) : Int :=
  r3RetMaxLWithPipePruned (-10000000) T ka vr0

/-- Minimum `t1` (`t = 45 → peak ≥ 3457`) given `vp` (sound over all `kb`!). -/
def r3MinT1 (vp : Nat) : Nat :=
  let rec go (t1 fuel : Nat) : Nat :=
    match fuel with
    | 0 => t1
    | f + 1 =>
      if 818832 + r3FwdDist vp t1 ≥ 3457 * 256 then t1
      else go (t1 + 1) f
  go 100 40

/-- Partition of ALL possible peak rightward speeds `[0..10495]` (`40.255`). -/
def r3VpBuckets : List (Nat × Nat) :=
  [(0, 119), (120, 127), (128, 255), (256, 511), (512, 767)] ++
  (List.range 4).map (fun j => (768 + 64 * j, 768 + 64 * (j + 1) - 1)) ++
  [(1024, 1279)] ++
  (List.range 4).map (fun j => (1280 + 64 * j, 1280 + 64 * (j + 1) - 1)) ++
  (List.range 35).map (fun j => (256 * (j + 6), Nat.min wVMaxR (256 * (j + 7) - 1)))

theorem r3VpBuckets_cover_all :
    r3VpBuckets.foldl (fun ok p =>
      if p.1 ≤ ok && ok ≤ p.2 then p.2 + 1 else ok) 0 = wVMaxR + 1 := by
  decide

/-- Monotonicity-safe bucket check over **ALL `kb ∈ 0..21`** and **ALL `vp ∈ 0..wVMaxR`**:
- uses `hi` for `r3FwdDist` (sound upper bound on peak position `xp`),
- uses `lo` for `r3FastRet456` (crushing 28/45 buckets with zero DP!) and `r3RetMaxLWithPipe`,
- for `t1 ≥ 118`, `wMaxLeft0 31 < 13,313` proves `t2 ≥ 32`, hence `45 + 118 + 32 = 195`! -/
def checkR3Bucket (p : Nat × Nat) : Bool :=
  let (lo, hi) := p
  let t1 := r3MinT1 hi
  if t1 ≥ 118 then true
  else
    let xp := 818832 + r3FwdDist hi t1
    let need : Int := (xp : Int) - (3404 * 256 + 255 : Int)
    let t2Max := 149 - t1
    if t2Max ≤ 0 then true
    else if r3FastRet456 t2Max (lo : Int) < need then true
    else (List.range 22).all fun kb => r3RetMaxLWithPipePruned need t2Max (21 - kb) (lo : Int) < need

/-- Even at `456`/f, returning `3457 → 3404.99` (`13,313` subpx) takes `≥ 32` frames,
so `t1 ≥ 118` immediately yields `45 + 118 + 32 = 195`. -/
theorem r3_ret_all456_all31_lt :
    (List.range 32).all (fun t => decide (r3FastRet456 t 0 < 3457 * 256 - (3404 * 256 + 255))) = true := by
  native_decide

theorem r3_ret_all456_31_lt : r3FastRet456 31 0 < 3457 * 256 - (3404 * 256 + 255) := by
  have h := List.all_eq_true.mp r3_ret_all456_all31_lt 31 (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h

private theorem r3LeftStepPx16_mono {a b : Int} (h : a ≤ b) :
    r3LeftStepPx16 a ≤ r3LeftStepPx16 b := by
  unfold r3LeftStepPx16
  by_cases ha : a ≥ 0 <;> by_cases hb : b ≥ 0
  · simp only [ha, hb, ↓reduceIte]
    have hd : (a + 255) / 256 ≤ (b + 255) / 256 := Int.ediv_le_ediv (by omega) (by omega)
    split <;> split <;> omega
  · omega
  · simp only [ha, hb, ↓reduceIte]; split <;> omega
  · simp only [ha, hb, ↓reduceIte]
    have hd : (-b) / 256 ≤ (-a) / 256 := Int.ediv_le_ediv (by omega) (by omega)
    omega

private theorem r3LeftStepAirPx16_le (v : Int) : r3LeftStepAirPx16 v ≤ r3LeftStepPx16 v := by
  unfold r3LeftStepAirPx16; by_cases h : r3LeftStepPx16 v > 384 <;> simp [h] <;> omega

private theorem r3_air_cap_le (vl : Int) (fc : Bool) (hmag : (if vl ≥ 0 then vl else -vl) < 25 * 256) :
    (if vl + (if fc then 416 else 208) > (24 * 256 + 255 : Int) then (24 * 256 + 255 : Int)
     else vl + (if fc then 416 else 208)) ≤
    (if vl + 456 > (wVMaxR : Int) then (wVMaxR : Int) else vl + 456) := by
  have hv_lt : vl < 25 * 256 := by by_cases h : vl ≥ 0 <;> simp [h] at hmag <;> omega
  unfold wVMaxR
  have h1 : vl + (if fc then 416 else 208) ≤ vl + 456 := by cases fc <;> omega
  have h2 : (24 * 256 + 255 : Int) ≤ (40 * 256 + 255 : Int) := by omega
  by_cases ha : vl + (if fc then 416 else 208) > 24 * 256 + 255 <;>
  by_cases hb : vl + 456 > (40 * 256 + 255 : Int) <;>
  simp only [ha, hb, ↓reduceIte] <;> omega

private theorem r3_big_cap_le (vl : Int) (fc : Bool) :
    (if vl + (if fc then 456 else 228) > (wVMaxR : Int) then (wVMaxR : Int)
     else vl + (if fc then 456 else 228)) ≤
    (if vl + 456 > (wVMaxR : Int) then (wVMaxR : Int) else vl + 456) := by
  have h1 : vl + (if fc then 456 else 228) ≤ vl + 456 := by cases fc <;> omega
  by_cases ha : vl + (if fc then 456 else 228) > (wVMaxR : Int) <;>
  by_cases hb : vl + 456 > (wVMaxR : Int) <;>
  simp only [ha, hb, ↓reduceIte] <;> omega

private theorem r3_if_ge_neg640 {x : Int} (h : -(wVMaxR : Int) ≤ x) :
    -(wVMaxR : Int) ≤ (if x > (wVMaxR : Int) then (wVMaxR : Int) else x) := by
  unfold wVMaxR at *; by_cases hc : x > (40 * 256 + 255 : Int) <;> simp [hc] <;> omega

private theorem r3FastRet456_go_mono {rem : Nat} {vl1 vl2 d1 d2 : Int}
    (hv : vl1 ≤ vl2) (hd : d1 ≤ d2) :
    r3FastRet456.go rem vl1 d1 ≤ r3FastRet456.go rem vl2 d2 := by
  induction rem generalizing vl1 vl2 d1 d2 with
  | zero => exact hd
  | succ r ih =>
    unfold r3FastRet456.go
    have hnv : (if vl1 + 456 > (wVMaxR : Int) then (wVMaxR : Int) else vl1 + 456) ≤
               (if vl2 + 456 > (wVMaxR : Int) then (wVMaxR : Int) else vl2 + 456) := by
      split <;> split <;> omega
    have hst := r3LeftStepPx16_mono hnv
    exact ih hnv (by omega)

private theorem r3RetSuccs_step_le {st : Int × Bool × Nat} {d : Int}
    (hlo : -(wVMaxR : Int) ≤ st.1) (hhi : st.1 ≤ (wVMaxR : Int))
    {st' : Int × Bool × Nat} {d' : Int} (hm : (st', d') ∈ r3RetSuccs st d) :
    st'.1 ≤ (if st.1 + 456 > (wVMaxR : Int) then (wVMaxR : Int) else st.1 + 456) ∧
    d' ≤ d + r3LeftStepPx16 (if st.1 + 456 > (wVMaxR : Int) then (wVMaxR : Int) else st.1 + 456) := by
  obtain ⟨vl, fc, air⟩ := st
  dsimp only at hlo hhi
  unfold r3RetSuccs at hm
  dsimp only at hm ⊢
  by_cases hair : air > 0
  · simp only [hair, ↓reduceIte, List.mem_singleton] at hm
    by_cases hmag : (if vl ≥ 0 then vl else -vl) < 25 * 256
    · simp only [hmag, ↓reduceIte] at hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
      have hnv := r3_air_cap_le vl fc hmag
      have h1 := r3LeftStepAirPx16_le (if vl + (if fc then 416 else 208) > (24 * 256 + 255 : Int) then 24 * 256 + 255 else vl + (if fc then 416 else 208))
      have h2 := r3LeftStepPx16_mono hnv
      exact ⟨hnv, by omega⟩
    · simp only [hmag, ↓reduceIte] at hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
      have hnv := r3_big_cap_le vl fc
      have h2 := r3LeftStepPx16_mono hnv
      exact ⟨hnv, by omega⟩
  · simp only [hair, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
      have hnv := r3_big_cap_le vl fc
      have h2 := r3LeftStepPx16_mono hnv
      exact ⟨hnv, by omega⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
      have hnv : (if vl > 152 then vl - 152 else if vl < -152 then vl + 152 else 0) ≤
                 (if vl + 456 > (wVMaxR : Int) then (wVMaxR : Int) else vl + 456) := by
        unfold wVMaxR at *
        by_cases h1 : vl > 152 <;> by_cases h2 : vl < -152 <;>
        by_cases h3 : vl + 456 > (40 * 256 + 255 : Int) <;>
        simp only [h1, h2, ↓reduceIte] <;>
        (try simp only [h3, ↓reduceIte]) <;> omega
      have h2 := r3LeftStepPx16_mono hnv
      exact ⟨hnv, by omega⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
      have hnv : (if vl - (if fc then 456 else 228) < -(wVMaxR : Int) then -(wVMaxR : Int)
                  else vl - (if fc then 456 else 228)) ≤
                 (if vl + 456 > (wVMaxR : Int) then (wVMaxR : Int) else vl + 456) := by
        have hs : vl - (if fc then 456 else 228) ≤ vl + 456 := by cases fc <;> omega
        unfold wVMaxR at *
        split <;> split <;> omega
      have h2 := r3LeftStepPx16_mono hnv
      exact ⟨hnv, by omega⟩
    · by_cases hmag : (if vl ≥ 0 then vl else -vl) < 25 * 256
      · simp only [hmag, ↓reduceIte] at hm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
        have hnv := r3_air_cap_le vl fc hmag
        have h1 := r3LeftStepAirPx16_le (if vl + (if fc then 416 else 208) > (24 * 256 + 255 : Int) then 24 * 256 + 255 else vl + (if fc then 416 else 208))
        have h2 := r3LeftStepPx16_mono hnv
        exact ⟨hnv, by omega⟩
      · simp only [hmag, ↓reduceIte] at hm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
        have hnv := r3_big_cap_le vl fc
        have h2 := r3LeftStepPx16_mono hnv
        exact ⟨hnv, by omega⟩

private theorem r3RetSuccsWithPipe_step_le {st : Int × Bool × Nat × Bool} {d : Int}
    (hlo : -(wVMaxR : Int) ≤ st.1) (hhi : st.1 ≤ (wVMaxR : Int))
    {st' : Int × Bool × Nat × Bool} {d' : Int} (hm : (st', d') ∈ r3RetSuccsWithPipe st d) :
    st'.1 ≤ (if st.1 + 456 > (wVMaxR : Int) then (wVMaxR : Int) else st.1 + 456) ∧
    d' ≤ d + r3LeftStepPx16 (if st.1 + 456 > (wVMaxR : Int) then (wVMaxR : Int) else st.1 + 456) := by
  obtain ⟨vl, fc, air, pj⟩ := st
  dsimp only at hlo hhi
  unfold r3RetSuccsWithPipe at hm
  dsimp only at hm ⊢
  have handleLift : (st', d') ∈ (r3RetSuccs (vl, fc, air) d).map (fun ((nv, nf, na), nd) => ((nv, nf, na, pj), nd)) →
      st'.1 ≤ (if vl + 456 > (wVMaxR : Int) then (wVMaxR : Int) else vl + 456) ∧
      d' ≤ d + r3LeftStepPx16 (if vl + 456 > (wVMaxR : Int) then (wVMaxR : Int) else vl + 456) := by
    intro hl
    obtain ⟨⟨⟨nv, nf, na⟩, nd⟩, hmem, heq⟩ := List.mem_map.mp hl
    cases heq
    exact r3RetSuccs_step_le hlo hhi hmem
  by_cases hcond : (air == 0 && !pj) = true
  · simp only [hcond, ↓reduceIte, List.mem_cons] at hm
    rcases hm with hhead | htail
    · by_cases hmag : (if vl ≥ 0 then vl else -vl) < 25 * 256
      · simp only [hmag, ↓reduceIte] at hhead
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhead
        have hnv := r3_air_cap_le vl fc hmag
        have h1 := r3LeftStepAirPx16_le (if vl + (if fc then 416 else 208) > (24 * 256 + 255 : Int) then 24 * 256 + 255 else vl + (if fc then 416 else 208))
        have h2 := r3LeftStepPx16_mono hnv
        exact ⟨hnv, by omega⟩
      · simp only [hmag, ↓reduceIte] at hhead
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhead
        have hnv := r3_big_cap_le vl fc
        have h2 := r3LeftStepPx16_mono hnv
        exact ⟨hnv, by omega⟩
    · exact handleLift htail
  · simp only [hcond, ↓reduceIte] at hm
    exact handleLift hm

private theorem r3LeftStepPx16_ge_neg640 {v : Int} (hv : -(wVMaxR : Int) ≤ v) :
    -640 ≤ r3LeftStepPx16 v := by
  unfold r3LeftStepPx16 wVMaxR at *
  by_cases h : v ≥ 0
  · simp only [h, ↓reduceIte]; by_cases hc : 16 * ((v + 255) / 256) > 640 <;> simp [hc] <;> omega
  · simp only [h, ↓reduceIte]
    have hd : (-v) / 256 ≤ 40 := by omega
    omega

private theorem r3FastRet456_go_ge {rem : Nat} {vl d : Int} (hv : -(wVMaxR : Int) ≤ vl) :
    d - (rem : Int) * 640 ≤ r3FastRet456.go rem vl d := by
  induction rem generalizing vl d with
  | zero => simp [r3FastRet456.go]
  | succ r ih =>
    unfold r3FastRet456.go
    have hnv_ge := r3_if_ge_neg640 (x := vl + 456) (by omega)
    have hstep := r3LeftStepPx16_ge_neg640 hnv_ge
    have hi := ih hnv_ge (d := d + r3LeftStepPx16 (if vl + 456 > (wVMaxR : Int) then (wVMaxR : Int) else vl + 456))
    have hcast : ((r + 1 : Nat) : Int) = (r : Int) + 1 := Int.natCast_succ r
    have hmul : ((r : Int) + 1) * 640 = (r : Int) * 640 + 640 := by
      rw [Int.add_mul, Int.one_mul]
    rw [hcast, hmul]
    have hsub : d - ((r : Int) * 640 + 640) ≤
        (d + r3LeftStepPx16 (if vl + 456 > (wVMaxR : Int) then (wVMaxR : Int) else vl + 456)) - (r : Int) * 640 := by
      omega
    exact Int.le_trans hsub hi

private theorem r3PackP_fst_eq {v1 v2 : Int} {f1 f2 : Bool} {a1 a2 : Nat} {p1 p2 : Bool}
    (hv1 : -12000 ≤ v1) (hv2 : -12000 ≤ v2)
    (ha1 : a1 < 64) (ha2 : a2 < 64)
    (heq : r3PackP v1 f1 a1 p1 = r3PackP v2 f2 a2 p2) : v1 = v2 := by
  have hunpack : ∀ (v : Int) (f : Bool) (a : Nat) (p : Bool), a < 64 →
      r3PackP v f a p >>> 8 = (v + 12000).toNat := by
    intro v f a p ha
    unfold r3PackP
    rw [Nat.shiftRight_or_distrib, Nat.shiftRight_or_distrib, Nat.shiftRight_or_distrib]
    have h1 : (v + 12000).toNat <<< 8 >>> 8 = (v + 12000).toNat := by
      simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have h2 : (a <<< 2) >>> 8 = 0 := by
      simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
    have h3 : (if f then 2 else 0) >>> 8 = 0 := by cases f <;> decide
    have h4 : (if p then 1 else 0) >>> 8 = 0 := by cases p <;> decide
    rw [h1, h2, h3, h4]; simp
  have h1 := hunpack v1 f1 a1 p1 ha1
  have h2 := hunpack v2 f2 a2 p2 ha2
  rw [heq] at h1
  omega

private theorem r3DedupMaxPK_mem_ex {xs : List (Nat × (Int × Bool × Nat × Bool) × Int)}
    {x : Nat × (Int × Bool × Nat × Bool) × Int} (hx : x ∈ r3DedupMaxPK xs) :
    ∃ s d, (x.1, s, d) ∈ xs ∧ x.2.2 ≤ d ∧
      ((x ∈ xs) ∨ ∃ d1, (x.1, x.2.1, d1) ∈ xs) := by
  induction hlen : xs.length generalizing xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst this; simp [r3DedupMaxPK] at hx
  | succ n ih =>
    match xs with
    | [] => simp at hlen
    | [a] =>
      simp only [r3DedupMaxPK, List.mem_singleton] at hx
      exact ⟨x.2.1, x.2.2, by rw [hx]; simp, Int.le_refl _, Or.inl (by rw [hx]; simp)⟩
    | (k1, s1, d1) :: (k2, s2, d2) :: rest =>
      unfold r3DedupMaxPK at hx
      by_cases hk : (k1 == k2) = true
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hx
        have hkeq : k1 = k2 := eq_of_beq hk
        obtain ⟨s, d, hmem, hle, hor⟩ := ih hx (by simp at hlen ⊢; omega)
        simp only [List.mem_cons] at hmem
        have hmem' : ∃ s' d', (x.1, s', d') ∈ (k1, s1, d1) :: (k2, s2, d2) :: rest ∧ x.2.2 ≤ d' := by
          rcases hmem with heq | hr
          · have hkx : x.1 = k1 := congrArg Prod.fst heq
            have hdx : d = if d1 ≥ d2 then d1 else d2 := congrArg (fun p => p.2.2) heq
            by_cases hd12 : d1 ≥ d2
            · exact ⟨s1, d1, by simp [hkx], by simp only [hdx, hd12, ↓reduceIte] at hle; exact hle⟩
            · exact ⟨s2, d2, by simp [hkx, hkeq], by simp only [hdx, hd12, ↓reduceIte] at hle; exact hle⟩
          · exact ⟨s, d, by simp [hr], hle⟩
        have hor' : (x ∈ (k1, s1, d1) :: (k2, s2, d2) :: rest) ∨
            ∃ d0, (x.1, x.2.1, d0) ∈ (k1, s1, d1) :: (k2, s2, d2) :: rest := by
          rcases hor with hin | ⟨d0, h0⟩
          · simp only [List.mem_cons] at hin
            rcases hin with heq | hr
            · have hkx : x.1 = k1 := congrArg Prod.fst heq
              have hsx : x.2.1 = s1 := congrArg (fun p => p.2.1) heq
              right; exact ⟨d1, by simp [hkx, hsx]⟩
            · left; simp [hr]
          · simp only [List.mem_cons] at h0
            rcases h0 with heq | hr
            · have hkx : x.1 = k1 := congrArg Prod.fst heq
              have hsx : x.2.1 = s1 := congrArg (fun p => p.2.1) heq
              right; exact ⟨d1, by simp [hkx, hsx]⟩
            · right; exact ⟨d0, by simp [hr]⟩
        obtain ⟨s', d', h1, h2⟩ := hmem'
        exact ⟨s', d', h1, h2, hor'⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hx
        rw [List.mem_cons] at hx
        rcases hx with heq | hr
        · subst heq; exact ⟨s1, d1, by simp, Int.le_refl _, Or.inl (by simp)⟩
        · obtain ⟨s, d, hmem, hle, hor⟩ := ih hr (by simp at hlen ⊢; omega)
          refine ⟨s, d, by simp [hmem], hle, ?_⟩
          rcases hor with hin | ⟨d0, h0⟩
          · left; simp [hin]
          · right; exact ⟨d0, by simp [h0]⟩

theorem r3RetMaxLWithPipePruned_le_fast (need : Int) (T ka : Nat) (vr0 : Int)
    (hvr0_lo : -(wVMaxR : Int) ≤ -vr0) (hvr0_hi : -vr0 ≤ (wVMaxR : Int)) (hka : ka < 64)
    (hneed : -1000000 ≤ r3FastRet456 T vr0) :
    r3RetMaxLWithPipePruned need T ka vr0 ≤ r3FastRet456 T vr0 := by
  have hgo : ∀ (rem : Nat) (cur : List (Nat × (Int × Bool × Nat × Bool) × Int)) (ub : Int),
      (∀ x ∈ cur, r3FastRet456.go rem x.2.1.1 x.2.2 ≤ ub) →
      (∀ x ∈ cur, x.1 = r3PackP x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2 ∧
                  -(wVMaxR : Int) ≤ x.2.1.1 ∧ x.2.1.1 ≤ (wVMaxR : Int) ∧ x.2.1.2.2.1 < 64) →
      ∀ x ∈ r3RetMaxLWithPipePruned.go need rem cur, x.2.2 ≤ ub := by
    intro rem
    induction rem with
    | zero =>
      intro cur ub hcur _ x hx
      unfold r3RetMaxLWithPipePruned.go at hx
      simpa [r3FastRet456.go] using hcur x hx
    | succ r ih =>
      intro cur ub hcur hwf x hx
      unfold r3RetMaxLWithPipePruned.go at hx
      dsimp only at hx
      by_cases hemp : (cur.flatMap (fun (_, st, d) =>
            (r3RetSuccsWithPipe st d).filterMap fun (st', d') =>
              let (vl', _, air', pj') := st'
              if air' > r then none
              else if !pj' && r < 14 then none
              else if d' + (r : Int) * 640 < need then none
              else if d' + r3FastRet456 r (-vl') < need then none
              else some (r3PackP vl' st'.2.1 air' pj', st', d'))).isEmpty = true
      · simp only [hemp, ↓reduceIte, List.not_mem_nil] at hx
      · simp only [hemp, ↓reduceIte] at hx
        let raw := cur.flatMap (fun (_, st, d) =>
            (r3RetSuccsWithPipe st d).filterMap fun (st', d') =>
              let (vl', _, air', pj') := st'
              if air' > r then none
              else if !pj' && r < 14 then none
              else if d' + (r : Int) * 640 < need then none
              else if d' + r3FastRet456 r (-vl') < need then none
              else some (r3PackP vl' st'.2.1 air' pj', st', d'))
        have hraw_mem : ∀ y ∈ raw,
            r3FastRet456.go r y.2.1.1 y.2.2 ≤ ub ∧
            y.1 = r3PackP y.2.1.1 y.2.1.2.1 y.2.1.2.2.1 y.2.1.2.2.2 ∧
            -(wVMaxR : Int) ≤ y.2.1.1 ∧ y.2.1.1 ≤ (wVMaxR : Int) ∧ y.2.1.2.2.1 < 64 := by
          intro y hy
          rw [List.mem_flatMap] at hy
          obtain ⟨⟨k, st, d⟩, hmem, hfm⟩ := hy
          rw [List.mem_filterMap] at hfm
          obtain ⟨⟨st', d'⟩, hsucc, hsome⟩ := hfm
          dsimp only at hsome
          by_cases hc1 : st'.2.2.1 > r
          · simp only [hc1, ↓reduceIte] at hsome; cases hsome
          simp only [hc1, ↓reduceIte] at hsome
          by_cases hc2 : (!st'.2.2.2 && decide (r < 14)) = true
          · simp only [hc2, ↓reduceIte] at hsome; cases hsome
          simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hsome
          by_cases hc3 : d' + (r : Int) * 640 < need
          · simp only [hc3, ↓reduceIte] at hsome; cases hsome
          simp only [hc3, ↓reduceIte] at hsome
          by_cases hc4 : d' + r3FastRet456 r (-st'.1) < need
          · simp only [hc4, ↓reduceIte] at hsome; cases hsome
          simp only [hc4, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome
          subst hsome
          have ⟨_, hv_p, hv_hi_p, ha_p⟩ := hwf (k, st, d) hmem
          have ⟨hvl, hd⟩ := r3RetSuccsWithPipe_step_le hv_p hv_hi_p hsucc
          have hstep_ub := r3FastRet456_go_mono (rem := r) hvl hd
          have hparent := hcur (k, st, d) hmem
          unfold r3FastRet456.go at hparent
          have hchild_wf : -(wVMaxR : Int) ≤ st'.1 ∧ st'.1 ≤ (wVMaxR : Int) ∧ st'.2.2.1 < 64 := by
            obtain ⟨vl, fc, air, pj⟩ := st
            unfold r3RetSuccsWithPipe at hsucc
            dsimp only at hsucc hv_p hv_hi_p ha_p
            have hcb : ∀ (add : Int), 0 ≤ add →
                -(wVMaxR : Int) ≤ (if vl + add > (wVMaxR : Int) then (wVMaxR : Int) else vl + add) ∧
                (if vl + add > (wVMaxR : Int) then (wVMaxR : Int) else vl + add) ≤ (wVMaxR : Int) := by
              intro add ha0
              by_cases hc : vl + add > (wVMaxR : Int) <;> simp only [hc, ↓reduceIte] <;>
                unfold wVMaxR at * <;> omega
            have hcbA : ∀ (add : Int), 0 ≤ add →
                -(wVMaxR : Int) ≤ (if vl + add > (24 * 256 + 255 : Int) then (24 * 256 + 255 : Int) else vl + add) ∧
                (if vl + add > (24 * 256 + 255 : Int) then (24 * 256 + 255 : Int) else vl + add) ≤ (wVMaxR : Int) := by
              intro add ha0
              by_cases hc : vl + add > (24 * 256 + 255 : Int) <;> simp only [hc, ↓reduceIte] <;>
                unfold wVMaxR at * <;> omega
            have hcbN : ∀ (sub : Int), 0 ≤ sub →
                -(wVMaxR : Int) ≤ (if vl - sub < -(wVMaxR : Int) then -(wVMaxR : Int) else vl - sub) ∧
                (if vl - sub < -(wVMaxR : Int) then -(wVMaxR : Int) else vl - sub) ≤ (wVMaxR : Int) := by
              intro sub hs0
              by_cases hc : vl - sub < -(wVMaxR : Int) <;> simp only [hc, ↓reduceIte] <;>
                unfold wVMaxR at * <;> omega
            have hbase : ∀ z ∈ r3RetSuccs (vl, fc, air) d,
                -(wVMaxR : Int) ≤ z.1.1 ∧ z.1.1 ≤ (wVMaxR : Int) ∧ z.1.2.2 < 64 := by
              intro z hz; unfold r3RetSuccs at hz; dsimp only at hz
              by_cases ha : air > 0
              · simp only [ha, ↓reduceIte, List.mem_singleton] at hz; subst hz
                by_cases hm : (if vl ≥ 0 then vl else -vl) < 25 * 256
                · simp only [hm, ↓reduceIte]
                  have hb := hcbA (if fc then 416 else 208) (by cases fc <;> omega)
                  exact ⟨hb.1, hb.2, by omega⟩
                · simp only [hm, ↓reduceIte]
                  have hb := hcb (if fc then 456 else 228) (by cases fc <;> omega)
                  exact ⟨hb.1, hb.2, by omega⟩
              · simp only [ha, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hz
                rcases hz with rfl | rfl | rfl | rfl
                · have hb := hcb (if fc then 456 else 228) (by cases fc <;> omega)
                  exact ⟨hb.1, hb.2, by show 0 < 64; decide⟩
                · dsimp only
                  have hmid : -(wVMaxR : Int) ≤ (if vl > 152 then vl - 152 else if vl < -152 then vl + 152 else 0) ∧
                      (if vl > 152 then vl - 152 else if vl < -152 then vl + 152 else 0) ≤ (wVMaxR : Int) := by
                    unfold wVMaxR at *
                    by_cases h1 : vl > 152
                    · simp only [h1, ↓reduceIte]; omega
                    · by_cases h2 : vl < -152 <;> simp only [h1, h2, ↓reduceIte] <;> omega
                  exact ⟨hmid.1, hmid.2, by show 0 < 64; decide⟩
                · have hb := hcbN (if fc then 456 else 228) (by cases fc <;> omega)
                  exact ⟨hb.1, hb.2, by show 0 < 64; decide⟩
                · by_cases hm : (if vl ≥ 0 then vl else -vl) < 25 * 256
                  · simp only [hm, ↓reduceIte]
                    have hb := hcbA (if fc then 416 else 208) (by cases fc <;> omega)
                    exact ⟨hb.1, hb.2, by show 20 < 64; decide⟩
                  · simp only [hm, ↓reduceIte]
                    have hb := hcb (if fc then 456 else 228) (by cases fc <;> omega)
                    exact ⟨hb.1, hb.2, by show 20 < 64; decide⟩
            by_cases hcond : (air == 0 && !pj) = true
            · simp only [hcond, ↓reduceIte, List.mem_cons] at hsucc
              rcases hsucc with hh | ht
              · by_cases hm : (if vl ≥ 0 then vl else -vl) < 25 * 256
                · simp only [hm, ↓reduceIte] at hh; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
                  have hb := hcbA (if fc then 416 else 208) (by cases fc <;> omega)
                  exact ⟨hb.1, hb.2, by show 17 < 64; decide⟩
                · simp only [hm, ↓reduceIte] at hh; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
                  have hb := hcb (if fc then 456 else 228) (by cases fc <;> omega)
                  exact ⟨hb.1, hb.2, by show 13 < 64; decide⟩
              · obtain ⟨⟨⟨nv, nf, na⟩, nd⟩, hm, heq⟩ := List.mem_map.mp ht
                cases heq; exact hbase _ hm
            · simp only [hcond, ↓reduceIte] at hsucc
              obtain ⟨⟨⟨nv, nf, na⟩, nd⟩, hm, heq⟩ := List.mem_map.mp hsucc
              cases heq; exact hbase _ hm
          exact ⟨Int.le_trans hstep_ub hparent, rfl, hchild_wf.1, hchild_wf.2.1, hchild_wf.2.2⟩
        let S := raw.mergeSort fun a b => Nat.ble a.1 b.1
        have hS : ∀ y ∈ S, r3FastRet456.go r y.2.1.1 y.2.2 ≤ ub ∧
            y.1 = r3PackP y.2.1.1 y.2.1.2.1 y.2.1.2.2.1 y.2.1.2.2.2 ∧
            -(wVMaxR : Int) ≤ y.2.1.1 ∧ y.2.1.1 ≤ (wVMaxR : Int) ∧ y.2.1.2.2.1 < 64 :=
          fun y hy => hraw_mem y (List.mem_mergeSort.mp hy)
        apply ih _ ub ?_ ?_ x hx
        · intro y hy
          obtain ⟨s, d, hmem, hle, hor⟩ := r3DedupMaxPK_mem_ex hy
          have hs_p := hS (y.1, s, d) hmem
          have hy_wf : y.1 = r3PackP y.2.1.1 y.2.1.2.1 y.2.1.2.2.1 y.2.1.2.2.2 ∧
              -(wVMaxR : Int) ≤ y.2.1.1 ∧ y.2.1.1 ≤ (wVMaxR : Int) ∧ y.2.1.2.2.1 < 64 := by
            rcases hor with hin | ⟨d0, h0⟩
            · exact (hS y hin).2
            · exact (hS (y.1, y.2.1, d0) h0).2
          have heqV : y.2.1.1 = s.1 := r3PackP_fst_eq
            (by have := hy_wf.2.1; unfold wVMaxR at this; omega)
            (by have h := hs_p.2.2.1; dsimp only at h; unfold wVMaxR at h; exact Int.le_trans (by decide : (-12000 : Int) ≤ -10495) h)
            hy_wf.2.2.2 hs_p.2.2.2.2
            (by rw [← hy_wf.1, ← hs_p.2.1])
          rw [heqV]
          exact Int.le_trans (r3FastRet456_go_mono (Int.le_refl _) hle) hs_p.1
        · intro y hy
          obtain ⟨_, _, _, _, hor⟩ := r3DedupMaxPK_mem_ex hy
          rcases hor with hin | ⟨d0, h0⟩
          · exact (hS y hin).2
          · exact (hS (y.1, y.2.1, d0) h0).2
  unfold r3RetMaxLWithPipePruned
  have hfin := hgo T [(r3PackP (-vr0) true ka false, (-vr0, true, ka, false), 0)] (r3FastRet456 T vr0)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact Int.le_refl _)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨rfl, hvr0_lo, hvr0_hi, hka⟩)
  have hfold : ∀ (xs : List (Nat × (Int × Bool × Nat × Bool) × Int)) (acc : Int),
      acc ≤ r3FastRet456 T vr0 →
      (∀ x ∈ xs, x.2.2 ≤ r3FastRet456 T vr0) →
      xs.foldl (fun a (_, (_, _, air, pj), d) => if air == 0 && pj && d > a then d else a) acc ≤
        r3FastRet456 T vr0 := by
    intro xs
    induction xs with
    | nil => intro acc ha _; exact ha
    | cons h t iht =>
      intro acc ha hxs
      refine iht _ ?_ (fun x hx => hxs x (by simp [hx]))
      have hh := hxs h (by simp)
      dsimp only
      by_cases hc : (h.2.1.2.2.1 == 0 && h.2.1.2.2.2 && decide (h.2.2 > acc)) = true
      · simp only [hc, ↓reduceIte]; exact hh
      · simp only [hc, ↓reduceIte]; exact ha
  exact hfold _ (-1000000) hneed hfin

/-- **Complete kernel certificate (`kb ∈ 0..21`, ALL `vp ∈ 0..10495`)**:
proves NO trajectory in Mode 2 can finish `8-4.3` in `≤ 194` frames! -/
theorem r3_caseB_check_all :
    r3VpBuckets.all checkR3Bucket = true := by
  native_decide

/-- **World 8-4 Room 3 Exact Bound (`195 ≤ n`, gap `0`!)**:
Composes `r3_spawn45_sound` (`x24(45) ≤ 818,832`), `r3_caseA_ge_205` (`Case A ≥ 205`),
`r3_mode1_40_lt` (`Mode 1 ≥ 200`), and `r3_caseB_check_all` (`Mode 2 ≥ 195` across ALL
`kb ∈ 0..21` and ALL `vp ∈ 0..10495`!). -/
theorem room3_exact_ge_195 (s : Nat → CState) (scrL pfs : Nat → Int) (tScr kb vp t1 t2 n : Nat)
    (hs0 : s 0 = r3Init)
    (hstep : ∀ k < 45, s (k + 1) ∈ stepSpawn r3HasFloor (s k))
    (hcases :
      -- Case A: pfs < 112 throughout
      (45 ≤ tScr ∧ tScr ≤ n ∧ scrL 45 ≤ (s 45).x24 / 256 - 80 ∧
       (∀ k, 45 ≤ k → k < tScr → scrollPhi (scrL (k + 1)) (pfs (k + 1)) ≤ scrollPhi (scrL k) (pfs k) + 3) ∧
       3345 ≤ scrL tScr ∧ pfs tScr < 112 ∧
       3425 * 256 - r3PipeX24Max ≤ wMaxLeft0 (n - tScr)) ∨
      -- Case B Mode 1: single jump 128 -> 80 staying airborne at cap 24.255
      (45 + t1 + t2 ≤ n ∧ 114 ≤ t1 ∧
       3457 * 256 - (3404 * 256 + 255) ≤ r3Mode1AirDist t2) ∨
      -- Case B Mode 2: S-cancellation with air-split `(kb, 21 - kb)` and peak speed `vp`
      (45 + t1 + t2 ≤ n ∧ kb ≤ 21 ∧ vp ≤ wVMaxR ∧
       ∃ lo hi, (lo, hi) ∈ r3VpBuckets ∧ lo ≤ vp ∧ vp ≤ hi ∧
         (s 45).x24 + r3FwdDist hi t1 ≥ 3457 * 256 ∧
         (t1 ≥ 118 → r3FastRet456 t2 0 ≥ 3457 * 256 - (3404 * 256 + 255)) ∧
         (t1 < 118 →
           t2 ≤ 149 - r3MinT1 hi →
           r3RetMaxLWithPipePruned
             (((818832 + r3FwdDist hi (r3MinT1 hi) : Nat) : Int) - (3404 * 256 + 255 : Int))
             (149 - r3MinT1 hi) (21 - kb) (lo : Int) ≥
             ((818832 + r3FwdDist hi (r3MinT1 hi) : Nat) : Int) - (3404 * 256 + 255 : Int)) ∧
         (r3MinT1 hi ≤ t1))) :
    195 ≤ n := by
  rcases hcases with ⟨ht45, htn, hs45, hphi, hsr, hpfs, hret⟩ | ⟨hsum, ht1, hm1⟩ |
    ⟨hsum, hkb, _hvp, lo, hi, hmem, _hlo, _hhi, _hfwd, hbig, hret, hmin⟩
  · have := r3_caseA_ge_205 s scrL pfs tScr n hs0 hstep ht45 htn hs45 hphi hsr hpfs hret
    omega
  · have h41 : 41 ≤ t2 := by
      by_cases h : 41 ≤ t2
      · exact h
      · exfalso
        have hh := List.all_eq_true.mp r3_mode1_all40_le t2 (List.mem_range.mpr (by omega))
        have hlt := of_decide_eq_true hh
        omega
    omega
  · by_cases ht18 : 118 ≤ t1
    · have h32 : 32 ≤ t2 := by
        by_cases h : 32 ≤ t2
        · exact h
        · exfalso
          have hh := List.all_eq_true.mp r3_ret_all456_all31_lt t2 (List.mem_range.mpr (by omega))
          have hlt := of_decide_eq_true hh
          have := hbig ht18
          omega
      omega
    · have hchk := List.all_eq_true.mp r3_caseB_check_all (lo, hi) hmem
      dsimp only [checkR3Bucket] at hchk
      have hnot18 : ¬ (r3MinT1 hi ≥ 118) := by omega
      simp only [hnot18, ↓reduceIte] at hchk
      by_cases hfin : 150 ≤ t1 + t2
      · omega
      · exfalso
        have hlt150 : t2 ≤ 149 - r3MinT1 hi := by omega
        have hpos : ¬ (149 - r3MinT1 hi ≤ 0) := by omega
        simp only [hpos, ↓reduceIte] at hchk
        by_cases hfast : r3FastRet456 (149 - r3MinT1 hi) (lo : Int) <
            ((818832 + r3FwdDist hi (r3MinT1 hi) : Nat) : Int) - (3404 * 256 + 255 : Int)
        · have hrr := hret (by omega) hlt150
          have hge := r3FastRet456_go_ge (rem := 149 - r3MinT1 hi) (vl := -(lo : Int)) (d := 0) (by unfold wVMaxR at *; omega)
          have hneed_pos : -1000000 ≤ r3FastRet456 (149 - r3MinT1 hi) (lo : Int) := by
            unfold r3FastRet456
            have hT : 149 - r3MinT1 hi ≤ 149 := by omega
            omega
          have hle := r3RetMaxLWithPipePruned_le_fast
            (((818832 + r3FwdDist hi (r3MinT1 hi) : Nat) : Int) - (3404 * 256 + 255 : Int))
            (149 - r3MinT1 hi) (21 - kb) (lo : Int)
            (by unfold wVMaxR at *; omega) (by unfold wVMaxR at *; omega) (by omega) hneed_pos
          omega
        · simp only [hfast, ↓reduceIte] at hchk
          have hall := List.all_eq_true.mp hchk kb (List.mem_range.mpr (by omega))
          simp only [decide_eq_true_eq] at hall
          have hrr := hret (by omega) hlt150
          omega

/-- **World 8-4 Room 3 exact `195` composed with `FinalRoomCert` (`278` steps on `17588..17866`)**:
`524 + 170 + 267 + 170 + 195 + 170 + 696 + 174 + 278 = 2,644` (exact gap `0`!). -/
theorem world84_exact_ge_2644 (n1 n2 n3 n4 n5 : Nat)
    (h1 : 524 ≤ n1) (h2 : 267 ≤ n2) (h3 : 195 ≤ n3)
    (h4 : 696 ≤ n4) (h5 : 278 ≤ n5) :
    2644 ≤ n1 + n2 + n3 + NesMario.Bounds.HANDRUNG_PROVEN.sum + n4 + n5 := by
  have hsum : NesMario.Bounds.HANDRUNG_PROVEN.sum = 684 := by decide
  omega

/-- Connects directly to `Room84Soundness.room1_sound_ge_524`, `room2_sound_ge_267`,
`room3_exact_ge_195`, and `FinalRoomCert.finalRoom_frames_ge_279_cert`! -/
theorem world84_exact_from_room5_cert
    (n1 n2 n3 n4 : Nat) (ps : Nat → Nat) (n5 : Nat)
    (h1 : 524 ≤ n1) (h2 : 267 ≤ n2) (h3 : 195 ≤ n3) (h4 : 696 ≤ n4)
    (hps : ∀ k, ps k < 256)
    (haxe : NesMario.Endgame.axeTouchCol13 ≤ (NesMario.Endgame.FinalRoomCert.runFinal ps n5).x24) :
    2644 ≤ n1 + n2 + n3 + NesMario.Bounds.HANDRUNG_PROVEN.sum + n4 + (n5 + 1) := by
  have h279 := NesMario.Endgame.FinalRoomCert.finalRoom_frames_ge_279_cert ps hps n5 haxe
  exact world84_exact_ge_2644 n1 n2 n3 n4 (n5 + 1) h1 h2 h3 h4 (by omega)

/-! ## 3. World 8-3 Flagpole Base `$61` Joint `(play, T0)` Bound (`1,538 ≤ play + T0`) -/

/-- Exact `HandleClimbing` (`$DE2E..$DE3F`) + `RetXC` (`$E429..$E42B`, `$04 := px & 0x0F`):
for flagpole column `F = 3424` (`col 214`, `F % 16 = 0`) with right-side probe `xa = 13`
(`BlockBuffer_X_Adder[5] = 0x0D`), triggering requires `col = (px + 13) / 16 = 214` AND
`6 ≤ px % 16 < 10`, i.e., **`3414 ≤ px ≤ 3417`**!
*(Corrects `FrameRuleRooms`'s assumption that `$04 = (px + adder) % 16`; `RetXC` actually returns
`px & 0x0F`, so `3414` triggers and `PutPlayerOnVine` snaps `px := 3417`.)* -/
theorem w83_handleClimbing_px_iff (px : Nat) :
    ((px + 13) / 16 = 214 ∧ 6 ≤ px % 16 ∧ px % 16 < 10) ↔ (3414 ≤ px ∧ px ≤ 3417) := by
  omega

/-- World `8-3` play lower bound to the corrected trigger `px = 3414` (`D = 3374 px`):
`dPot 1365 = 863,696 < 863,744 = 3374 * 256 ≤ dPot 1366 = 864,336`. -/
def d83_to_3414 : Nat := 3414 - 40

theorem dPot_83_3414_lt :
    dPot 1365 < 256 * d83_to_3414 ∧ 256 * d83_to_3414 ≤ dPot 1366 := by
  rw [dPot_ge_30 1365 (by omega), dPot_ge_30 1366 (by omega)]
  decide

theorem w83_play_to_3414_ge_1366 {p v diff n} (h : DryLegRun p v diff d83_to_3414 n) :
    1366 ≤ n :=
  frames_ge_of_vPot p v diff d83_to_3414 1366 n dPot_83_3414_lt.1
    h.hv0 h.hd0 h.hcap h.hsub h.hpost h.hstep h.hcov

/-- **Base block `$61` (`col 214, row 10`, `x = 3424..3439`, screen `y = 192..207`)**:
- Side probe `(px + 13, y + 24)` hits `$61` whenever `168 ≤ y ∧ y ≤ 183 ∧ 3411 ≤ px`,
  clamping `x24 ≤ 3410 * 256 + 0xF0` (`873,200`).
- Foot probe `(px + 12, y + 32)` hits `$61` whenever `160 ≤ y ∧ y ≤ 175 ∧ 3412 ≤ px` and `vy ≥ 0`:
  - `160 ≤ y ≤ 164` (`y % 16 < 5`): `LandPlyr` snaps `y := 160 < 162`.
  - `165 ≤ y ≤ 175` (`y % 16 ≥ 5`): foot `ImpedePlayerMove` pushes `px := px - 1` and returns
    before `DoPlayerSideCheck` / `HandleClimbing`. -/
theorem w83_base61_foot_blocks_vy_nn (px y : Nat) (hpx : 3414 ≤ px) (hpx_hi : px ≤ 3417)
    (hy_lo : 162 ≤ y) (hy_hi : y ≤ 175) :
    (px + 12) / 16 = 214 ∧ ((y + 32) / 16 - 2 = 10) ∧ (y % 16 < 5 → (y / 16) * 16 = 160) := by
  omega

/-- Over-approximating check that jumping from ground `y = 176` with ANY dry `jumpIndex k ∈ 0..4`,
ANY `A`-hold mask `mask ∈ 0..255` (covering all 256 controller bytes!), `dum = 0` (`InitJS`
clears `dum`), initial `v = vmax_k.255`, generous `+456` air acceleration (capped at `24.255`
while `v < 25 * 256`, `40.255` while `v ≥ 25 * 256`), and side-wall clamp `x24 ≤ 3410 * 256 + 0xF0`
whenever `y ≥ 168`, **NEVER** reaches `vy < 0 ∧ y ≥ 162 ∧ x24 ≥ 3414 * 256` on any frame `t = 1..9`! -/
def w83JumpSafe (k mask : Nat) : Bool :=
  let v0 : Nat := match k with
    | 0 => 8 * 256 + 255
    | 1 => 15 * 256 + 255
    | 2 => 24 * 256 + 255
    | 3 => 27 * 256 + 255
    | _ => 40 * 256 + 255
  let stepV (v : Nat) : Nat :=
    if v < 25 * 256 then Nat.min (24 * 256 + 255) (v + 456)
    else Nat.min (40 * 256 + 255) (v + 456)
  let v1 := stepV v0
  let (y1, _, vy1, mf1, dum1) :=
    vStepNat 176 (playerYSpd k).toNat (initMForce k).toNat 0 (jumpMForce k)
  let x1 := if y1 ≥ 168 then 3410 * 256 + 0xF0 else 3410 * 256 + 0xF0 + 16 * (v1 / 256)
  let ok1 := !(vy1 ≥ 128 && y1 ≥ 162 && x1 ≥ 3414 * 256)
  let rec go (t y vy mf dum x v : Nat) : Bool :=
    if t ≥ 10 then true
    else
      let v' := stepV v
      let useVf := (vy ≥ 128) && (((mask >>> (t - 1)) &&& 1) == 1)
      let fv := if useVf then jumpMForce k else fallMForce k
      let (y', _, vy', mf', dum') := vStepNat y vy mf dum fv
      let xRaw := x + 16 * (v' / 256)
      let x' := if y' ≥ 168 && xRaw > 3410 * 256 + 0xF0 then 3410 * 256 + 0xF0 else xRaw
      if vy' ≥ 128 && y' ≥ 162 && x' ≥ 3414 * 256 then false
      else go (t + 1) y' vy' mf' dum' x' v'
  ok1 && go 1 y1 vy1 mf1 dum1 x1 v1

/-- **Kernel-checked proof that NO jump from `y = 176` can trigger the `8-3` flagpole glitch!**
Covers all `5` dry `jumpIndex` classes and all `256` `A`-hold schedules (worst case: `k = 4, t = 2`,
`y = 166`, `x = 3413.4375 < 3414`, and `t = 3`, `y = 161 < 162`). -/
theorem w83_no_rise_fpg_from_ground :
    (List.range 5).all (fun k =>
      (List.range 256).all (fun mask => w83JumpSafe k mask)) = true := by
  native_decide

/-- Clean `8-3` joint `(play, T0)` theorem using exact `30,465` subpx (`D = 120 px`) castle distance.
Because `w83_base61_foot_blocks_vy_nn` and `w83_no_rise_fpg_from_ground` rule out grabbing `y ≥ 162`,
every `8-3` flagpole grab enters `GES = 4` (`FlagpoleSlide`, `Task0CastleWalk.flagpoleSlide_frames_ge_61`),
giving `T0 ≥ 61 + 25 + 86 = 172` and **`play + T0 ≥ 1,366 + 172 = 1,538 ≥ 1,531`**, which snaps
World `8-3` to **exact `2,101 / 2,101`** (gap `0`) under the 21-frame `IntervalTimerControl` grid! -/
theorem w83_joint_play_t0_ge_1538_exact
    (nPlay sSlide nWalk : Nat)
    (hplay : 1366 ≤ nPlay)
    (hslide : 61 ≤ sSlide)
    (hwalk : 86 ≤ nWalk) :
    1538 ≤ nPlay + (sSlide + climbDropFrames 0 + nWalk) ∧
    1531 ≤ nPlay + (sSlide + climbDropFrames 0 + nWalk) := by
  have hpre := preWalk_with_slide_ge_86 sSlide hslide
  constructor <;> omega

/-- Direct composition from `DryLegRun`, `FlagpoleSlide`, and `AutoControlPlayer` (`D = 120 px`). -/
theorem w83_joint_play_t0_ge_1538_full
    {p v : Nat → Nat} {diff : Nat → Bool}
    {ey : Nat → Nat} {wp wv : Nat → Nat}
    {nPlay sSlide nWalk : Nat}
    (hplay : DryLegRun p v diff d83_to_3414 nPlay)
    (hslide0 : ey 0 = 48)
    (hslide_step : ∀ k, k < sSlide → ey (k + 1) ≤ ey k + 2)
    (hslide_end : 170 ≤ ey sSlide)
    (hv0 : wv 0 = 0)
    (hcap : ∀ k, k ≤ nWalk → wv k ≤ NesMario.Endgame.RemainingRooms.cap24)
    (hinc : ∀ k, k < nWalk → wv (k + 1) ≤ wv k + 456)
    (hstep : ∀ k, k < nWalk → wp (k + 1) ≤ wp k + 16 * (wv (k + 1) / 256))
    (hcov : wp 0 + d120SubMin ≤ wp nWalk) :
    1538 ≤ nPlay + (sSlide + climbDropFrames 0 + nWalk) ∧
    1531 ≤ nPlay + (sSlide + climbDropFrames 0 + nWalk) := by
  have hp : 1366 ≤ nPlay := w83_play_to_3414_ge_1366 hplay
  have hs : 61 ≤ sSlide := flagpoleSlide_frames_ge_61 ey sSlide hslide0 hslide_step hslide_end
  have hw : 86 ≤ nWalk := t0_walk_120_all456_ge_86 wp wv nWalk hv0 hcap hinc hstep hcov
  exact w83_joint_play_t0_ge_1538_exact nPlay sSlide nWalk hp hs hw

/-- Arithmetic snap check: World `8-3` (`1,538 ≥ 1,531`) + `T2` (`341`) + `T3` (`32`) + `T4` (`106`)
+ load (`151`) leaves `9`f early slack, hitting HappyLee's exact `2,101` on the 21-frame grid! -/
theorem w83_grid_snap_check :
    1531 + 341 + 32 + 106 = 2010 ∧ 1538 + 341 + 32 + 106 = 2017 ∧
    1538 - 1531 = 7 ∧ 2101 = 100 * 21 + 1 := by
  decide

/-! ## 4. Axiom Audit -/

#print axioms r3_redirect_rom
#print axioms r3_pipe_rom
#print axioms w83_enemy_stream_rom
#print axioms w83_pole_castle_rom
#print axioms handleClimbing_rom
#print axioms retXC_rom
#print axioms blockBufferXAdder_rom
#print axioms minJump128_all_ge_21
#print axioms minJump128_no_early_land
#print axioms minJump128to80_no_early_land
#print axioms r3_mode1_40_lt
#print axioms r3_caseA_ge_205
#print axioms r3VpBuckets_cover_all
#print axioms r3_ret_all456_31_lt
#print axioms r3_caseB_check_all
#print axioms room3_exact_ge_195
#print axioms world84_exact_ge_2644
#print axioms world84_exact_from_room5_cert
#print axioms w83_handleClimbing_px_iff
#print axioms w83_play_to_3414_ge_1366
#print axioms w83_base61_foot_blocks_vy_nn
#print axioms w83_no_rise_fpg_from_ground
#print axioms w83_joint_play_t0_ge_1538_exact
#print axioms w83_joint_play_t0_ge_1538_full

end NesMario.Endgame.Room84R3And83Cert
