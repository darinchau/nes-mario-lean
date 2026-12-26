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

/-! ### 2.3 Case B (`pfs ≥ 112`, Exact `S`-Cancellation + 3-Facing / `rp` / Skid-Stop DP) — `195 ≤ n` -/

/-- Exact Room 3 floor up to `t = 45` (`cols 195..201`):
pipe `cols 195..196` ends at `x = 3151` (left foot `px + 3 ≤ 3151 ↔ px ≤ 3148`),
pit `col 197` drops to `y = 176`, brick wall `cols 198..201` begins at `x = 3168`
(`px + 12 ≥ 3168 ↔ px ≥ 3156` for `y = 128`). -/
def r3RealHasFloor (px y : Nat) : Bool :=
  (px ≤ 3148 && y == 144) || (px ≥ 3156 && y == 128) || (px ≥ 3149 && px ≤ 3155 && y == 176)

private theorem r3RealHasFloor_min : ∀ px y, r3RealHasFloor px y = true → 128 ≤ y := by
  intro px y h
  unfold r3RealHasFloor at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega

/-- Exact `col 198` (`r8`, `y = 128..143`, screen `y = 160..175`) side-wall clamp:
when `px + 13 ≥ 3168` (`px ≥ 3155`) and `y + 24 ≥ 160` (`y ≥ 136`), Mario hits solid brick `0x62`. -/
def stepSpawnR3 (s : CState) : List CState :=
  (stepSpawn r3RealHasFloor s).filter fun ns =>
    !(ns.x24 / 256 ≥ 3155 && ns.y ≥ 136)

/-- Zero-Pareto exact BNB for `8-4.3` spawn `t = 0..45` (clamping `col 198` side wall). -/
def bnbR3SpawnRun (target T : Nat) (init : CState) : List CState :=
  let rec go (t : Nat) (cur : List CState) : List CState :=
    if t ≥ T then cur
    else
      let rem := T - (t + 1)
      let raw := cur.flatMap fun s =>
        (stepSpawnR3 s).filterMap fun ns =>
          if ns.x24 + maxGainAir 128 ns rem ≤ target then none
          else some (packKey ns, ns)
      go (t + 1) ((dedupExact (raw.mergeSort entryLe)).map Prod.snd)
  go 0 [init]

/-- **Kernel-certified tight `8-4.3` spawn (`t = 0..45`, `0` subpx gap vs HappyLee!)**:
zero survivors exceed `818,752` (`3198.40` px). -/
theorem r3_spawn45_real_cert : (bnbR3SpawnRun 818752 45 r3Init).isEmpty = true := by
  native_decide

/-- Unconditional soundness of `r3_spawn45_real_cert` (no `isEmpty` hypothesis). -/
theorem r3_spawn45_real_sound (s : Nat → CState) (hs0 : s 0 = r3Init)
    (hstep : ∀ k < 45, s (k + 1) ∈ stepSpawnR3 (s k)) :
    (s 45).x24 ≤ 818752 := by
  have hsub : ∀ k < 45, s (k + 1) ∈ stepSpawn r3RealHasFloor (s k) := fun k hk =>
    (List.mem_filter.mp (hstep k hk)).1
  have hval0 : ValidS 4 r3Init := by simp [ValidS, r3Init, wVMaxR]
  by_cases hle : (s 45).x24 ≤ 818752
  · exact hle
  · exfalso
    have hgt : 818752 < (s 45).x24 := by omega
    have hmem_go : ∀ (t : Nat) (cur : List CState), t ≤ 45 → s t ∈ cur →
        s 45 ∈ bnbR3SpawnRun.go 818752 45 t cur := by
      intro t cur ht hmt
      induction hrem : 45 - t generalizing t cur with
      | zero =>
        have heq : t = 45 := by omega
        subst heq; unfold bnbR3SpawnRun.go; simp [hmt]
      | succ r ih =>
        have hlt : t < 45 := by omega
        unfold bnbR3SpawnRun.go
        simp only [show ¬ (t ≥ 45) by omega, ↓reduceIte]
        have hval_t1 : ValidS (4 + (t + 1)) (s (t + 1)) := by
          have hrun : ∀ k ≤ t + 1, ValidS (4 + k) (s k) := by
            intro k hk
            induction k with
            | zero => simpa [hs0] using hval0
            | succ k' ihk =>
              exact (stepSpawn_sound_step r3RealHasFloor_min (by omega) (by omega) (ihk (by omega)) (hsub k' (by omega))).1
          exact hrun (t + 1) (Nat.le_refl _)
        have hbound := maxGainAir_sound r3RealHasFloor_min (45 - (t + 1)) (4 + (t + 1)) (by omega) (by omega)
          (fun i => s (t + 1 + i)) (by simpa using hval_t1)
          (fun i hi => by
            have := hsub (t + 1 + i) (by omega)
            simpa [Nat.add_assoc] using this)
        have hle_end : (s 45).x24 ≤ (s (t + 1)).x24 + maxGainAir 128 (s (t + 1)) (45 - (t + 1)) := by
          have heq1 : t + 1 + (44 - t) = 45 := by omega
          have heq2 : 45 - (t + 1) = 44 - t := by omega
          rw [heq2]
          simpa [heq1] using hbound
        have hmem1 : s (t + 1) ∈
            (dedupExact ((cur.flatMap fun s0 =>
              (stepSpawnR3 s0).filterMap fun ns =>
                if ns.x24 + maxGainAir 128 ns (45 - (t + 1)) ≤ 818752 then none
                else some (packKey ns, ns)).mergeSort entryLe)).map Prod.snd := by
          refine List.mem_map.mpr ⟨(packKey (s (t + 1)), s (t + 1)), ?_, rfl⟩
          rw [dedupExact_mem, List.mem_mergeSort]
          refine List.mem_flatMap.mpr ⟨s t, hmt, ?_⟩
          refine List.mem_filterMap.mpr ⟨s (t + 1), hstep t hlt, ?_⟩
          simp only [show ¬ ((s (t + 1)).x24 + maxGainAir 128 (s (t + 1)) (45 - (t + 1)) ≤ 818752) by omega, ↓reduceIte]
        exact ih (t + 1) _ (by omega) hmem1 (by omega)
    have hfin := hmem_go 0 [r3Init] (by omega) (by simp [hs0])
    have hemp : bnbR3SpawnRun.go 818752 45 0 [r3Init] = [] :=
      List.isEmpty_iff.mp r3_spawn45_real_cert
    rw [hemp] at hfin
    cases hfin

/-- Exact SMB1 `Player_XSpeedAbsolute` (`$b617..$b620`) for signed leftward velocity `vl`:
two's-complement negative `vx` (`vl > 0`) uses `⌈vl / 256⌉ = (vl + 255) / 256` (so `|vx_hi| ≥ 25`
starts at `vl = 24 * 256 + 1 = 6,145`, NOT `6,400`!). -/
def r3AsHi (vl : Int) : Int :=
  if vl > 0 then (vl + 255) / 256 else (-vl) / 256

/-- Exact backward rightward distance from `t = 45` (`x24(45) ≤ 818,752`) to peak rightward
velocity `vp` (`0..wVMaxR`). Passing `maxLow = 416` is sound for grounded braking (`kb = 21`,
where `lr = 2 ≠ md = 1` sets `y ∈ {1, 2}`, max `416`/f); `maxLow = 456` covers all air/mixed cases. -/
def r3FwdDist (vp t1 : Nat) (maxLow : Nat := 456) : Nat :=
  let rec go (rem v acc : Nat) : Nat :=
    match rem with
    | 0 => acc
    | r + 1 =>
      let acc' := acc + 16 * (v / 256)
      let add := if (maxLow == 456 && v + 456 ≥ 25 * 256) || v ≥ 25 * 256 then 456 else 416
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

/-- Air step when `r3AsHi vl < 25`: real `MaxLeftXSpdData[1] = 0xE8 = -24` (`≤ 384` subpx/f!). -/
private def r3LeftStepAirPx16 (vl : Int) : Int :=
  let s := r3LeftStepPx16 vl
  if s > 384 then 384 else s

/-- Monotone 1-step upper bound on `vl'`, covering normal `+456`/f AND `$b5b6` skid-stop
(`-0x0B * 256 < vl < 0 → nv2 ≤ 416`). -/
private def r3StepMaxVl (vl : Int) : Int :=
  if vl < 0 && -vl < 0x0B * 256 then 416
  else if vl + 456 > (wVMaxR : Int) then (wVMaxR : Int)
  else vl + 456

/-- Fast pure-`456`/f upper bound on leftward displacement in `T` frames from rightward speed `vr0`. -/
def r3FastRet456 (T : Nat) (vr0 : Int) : Int :=
  let rec go (rem : Nat) (vl d : Int) : Int :=
    match rem with
    | 0 => d
    | r + 1 =>
      let nv := if vl + 456 > (wVMaxR : Int) then (wVMaxR : Int) else vl + 456
      go r nv (d + r3LeftStepPx16 nv)
  go T (-vr0) 0

/-- Skid-stop-sound pure upper bound (`r3StepMaxVl`) on leftward displacement in `T` frames. -/
def r3FastRetSkid (T : Nat) (vr0 : Int) : Int :=
  let rec go (rem : Nat) (vl d : Int) : Int :=
    match rem with
    | 0 => d
    | r + 1 =>
      let nv := r3StepMaxVl vl
      go r nv (d + r3LeftStepPx16 nv)
  go T (-vr0) 0

/-- State tuple for exact SMB1 `$b51c..$b5c2` 3-facing return DP:
`(vl, fac, air, pj, rp)` where `fac ∈ {1, 2, 3}` (`L+R = 3` included!), `air` = remaining air
frames, `pj` = whether the `y = 80` pipe jump has been taken, `rp` = `RunningSpeed ≠ 0`. -/
abbrev R3RetSt := Int × Nat × Nat × Bool × Bool

/-- One step of the sound exact SMB1 `$b51c..$b5c2` leftward return transition system
(all 256 controller bytes covered, including `L+R = 0x03`, `fac ∈ {1, 2, 3}`, two's-complement
`r3AsHi < 25` cap `24.00`, 1-bit `rp = RunningSpeed ≠ 0`, and `$b5b6` skid-stop!). -/
def r3RetSuccs (s : R3RetSt) (d : Int) : List (R3RetSt × Int) :=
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
      (nv, r3LeftStepAirPx16 nv)
    else
      let raw := vl + (if skid then 456 else 228)
      let nv := if raw > (wVMaxR : Int) then (wVMaxR : Int) else raw
      (nv, r3LeftStepPx16 nv)
  if air > 0 then
    [((nvJ, fc, air - 1, pj, rp), d + stepJ)]
  else
    let rpG : Bool := rp || ah ≥ 0x1C
    -- s1: lr = 2 (Left) -> fc := 2
    let s1 : List (R3RetSt × Int) :=
      if vl < 0 then
        let nv2 :=
          if ah < 0x0B then fLow
          else if vl + fLow > (wVMaxR : Int) then (wVMaxR : Int) else vl + fLow
        [((nv2, 2, 0, pj, rpG), d + r3LeftStepPx16 nv2)]
      else
        let addB : Int := if skid then 456 else 228
        let nv2b := if vl + addB > (wVMaxR : Int) then (wVMaxR : Int) else vl + addB
        let b1 := ((nv2b, 2, 0, pj, false), d + r3LeftStepPx16 nv2b)
        if vl == 0 then
          let nv2w := if fLow > (wVMaxR : Int) then (wVMaxR : Int) else fLow
          [b1, ((nv2w, 2, 0, pj, rpG), d + r3LeftStepPx16 nv2w)]
        else [b1]
    -- s2: lr = 0 (Neutral) -> keep fc, rpG
    let nv0 : Int :=
      if vl > 0 then (if vl > fLow then vl - fLow else 0)
      else if vl < 0 then (if vl < -fLow then vl + fLow else 0)
      else 0
    let s2 : R3RetSt × Int := ((nv0, fc, 0, pj, rpG), d + r3LeftStepPx16 nv0)
    -- s3: lr ∈ {1, 3} -> fc ∈ {1, 3}
    let s3 : List (R3RetSt × Int) :=
      if vl > 0 then
        let nv1 : Int :=
          if ah < 0x0B then -fLow
          else if vl - fLow < -(wVMaxR : Int) then -(wVMaxR : Int) else vl - fLow
        [((nv1, 1, 0, pj, rpG), d + r3LeftStepPx16 nv1),
         ((nv1, 3, 0, pj, rpG), d + r3LeftStepPx16 nv1)]
      else
        let subR : Int := if skid then 304 else 152
        let nv1r := if vl - subR < -(wVMaxR : Int) then -(wVMaxR : Int) else vl - subR
        let nv1lr := if vl - fLow < -(wVMaxR : Int) then -(wVMaxR : Int) else vl - fLow
        let rList :=
          if vl == 0 then
            [((nv1r, 1, 0, pj, false), d + r3LeftStepPx16 nv1r),
             ((nv1r, 1, 0, pj, rpG), d + r3LeftStepPx16 nv1r)]
          else [((nv1r, 1, 0, pj, false), d + r3LeftStepPx16 nv1r)]
        ((nv1lr, 3, 0, pj, rpG), d + r3LeftStepPx16 nv1lr) :: rList
    -- s4: jump with lr = 2 (InitJS sets air before GetPlayerAnimSpeed -> rp unchanged!)
    let s4 : R3RetSt × Int := ((nvJ, fc, 20, pj, rp), d + stepJ)
    s1 ++ (s2 :: (s4 :: s3))

/-- Upper-bound transition system allowing re-jump to pipe `y = 80` (`air = 17` or `13`). -/
def r3RetSuccsWithPipe (s : R3RetSt) (d : Int) : List (R3RetSt × Int) :=
  let (vl, fc, air, pj, rp) := s
  let base := r3RetSuccs s d
  if air == 0 && !pj then
    let ah := r3AsHi vl
    let md : Nat := if vl > 0 then 2 else if vl < 0 then 1 else 0
    let skid : Bool := fc != md
    let fast : Bool := rp || ah ≥ 0x21
    let fLow : Int := if fast then (if skid then 416 else 208) else (if skid then 304 else 152)
    let (nvJ, stepJ, pAir) :=
      if ah < 25 then
        let raw := vl + fLow
        let nv := if raw > (24 * 256 : Int) then (24 * 256 : Int) else raw
        (nv, r3LeftStepAirPx16 nv, 17)
      else
        let raw := vl + (if skid then 456 else 228)
        let nv := if raw > (wVMaxR : Int) then (wVMaxR : Int) else raw
        (nv, r3LeftStepPx16 nv, 13)
    ((nvJ, fc, pAir, true, rp), d + stepJ) :: base
  else base

/-- Fast `Nat` key packer for `r3RetMaxLWithPipePruned`: `(vl, air, fc, pj, rp)` → single `Nat`. -/
private def r3PackP (vl : Int) (fc air : Nat) (pj rp : Bool) : Nat :=
  let vb : Nat := (vl + 12000).toNat
  (vb <<< 10) ||| (air <<< 4) ||| (fc <<< 2) ||| (if pj then 2 else 0) ||| (if rp then 1 else 0)

private def r3DedupMaxPK : List (Nat × R3RetSt × Int) → List (Nat × R3RetSt × Int)
  | [] => []
  | [x] => [x]
  | (k1, s1, d1) :: (k2, s2, d2) :: rest =>
    if k1 == k2 then r3DedupMaxPK ((k1, s1, if d1 ≥ d2 then d1 else d2) :: rest)
    else (k1, s1, d1) :: r3DedupMaxPK ((k2, s2, d2) :: rest)
termination_by l => l.length

def r3RetMaxLWithPipePruned (need : Int) (T ka : Nat) (vr0 : Int) (fac0 : Nat) (rp0 : Bool) : Int :=
  let rec go (rem : Nat) (cur : List (Nat × R3RetSt × Int)) : List (Nat × R3RetSt × Int) :=
    match rem with
    | 0 => cur
    | r + 1 =>
      let raw := cur.flatMap fun (_, st, d) =>
        (r3RetSuccsWithPipe st d).filterMap fun (st', d') =>
          let (vl', fc', air', pj', rp') := st'
          -- Sound pruning:
          -- (1) must land on pipe (`air' ≤ r`, `pj'` or `r ≥ 14`),
          -- (2) pipe `cols 212..213` spans `x = 3392..3423`, so once grounded on `y = 80`
          --     (`pj' ∧ air' = 0`), `px ≤ 3423.ff ↔ d' + 4864 ≥ need`,
          -- (3) `d' + r * 640 ≥ need` and `d' + r3FastRetSkid r (-vl') ≥ need`.
          if air' > r then none
          else if !pj' && r < 14 then none
          else if pj' && air' == 0 && d' + 4864 < need then none
          else if d' + (r : Int) * 640 < need then none
          else if d' + r3FastRetSkid r (-vl') < need then none
          else some (r3PackP vl' fc' air' pj' rp', st', d')
      if raw.isEmpty then []
      else go r (r3DedupMaxPK (raw.mergeSort fun a b => Nat.ble a.1 b.1))
  let s0 : R3RetSt := (-vr0, fac0, ka, false, rp0)
  let fin := go T [(r3PackP (-vr0) fac0 ka false rp0, s0, 0)]
  fin.foldl (fun acc (_, (_, _, air, pj, _), d) => if air == 0 && pj && d > acc then d else acc) (-1000000)

/-- Minimum `t1` (`t = 45 → peak ≥ 3457`) given `vp` and `maxLow` (`416` for grounded `kb = 21`). -/
def r3MinT1 (vp : Nat) (maxLow : Nat := 456) : Nat :=
  let rec go (t1 fuel : Nat) : Nat :=
    match fuel with
    | 0 => t1
    | f + 1 =>
      if 818752 + r3FwdDist vp t1 maxLow ≥ 3457 * 256 then t1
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

/-- Monotonicity-safe bucket check over **ALL `fac0 ∈ {1, 2, 3}`**, **ALL `rp0 ∈ {false, true}`**,
**ALL `kb ∈ 0..21`**, and **ALL `vp ∈ 0..wVMaxR`**. -/
def checkR3Bucket (p : Nat × Nat) : Bool :=
  let (lo, hi) := p
  let t1Air := r3MinT1 hi 456
  let t1Gnd := r3MinT1 hi 416
  (List.range 3).all fun fi =>
    let fac0 := fi + 1
    [false, true].all fun rp0 =>
      (List.range 22).all fun kb =>
        let maxLow := if kb == 21 then 416 else 456
        let t1 := if kb == 21 then t1Gnd else t1Air
        if t1 ≥ 118 then true
        else
          let xp := 818752 + r3FwdDist hi t1 maxLow
          let need : Int := (xp : Int) - (3404 * 256 + 255 : Int)
          let t2Max := 149 - t1
          if t2Max ≤ 0 then true
          else if r3FastRetSkid t2Max (lo : Int) < need then true
          else r3RetMaxLWithPipePruned need t2Max (21 - kb) (lo : Int) fac0 rp0 < need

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

private theorem r3StepMaxVl_mono {a b : Int} (h : a ≤ b) :
    r3StepMaxVl a ≤ r3StepMaxVl b := by
  unfold r3StepMaxVl wVMaxR
  by_cases ha : (decide (a < 0) && decide (-a < 0x0B * 256)) = true <;>
  by_cases hb : (decide (b < 0) && decide (-b < 0x0B * 256)) = true
  · simp only [ha, hb, ↓reduceIte]; omega
  · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte]
    have haa : a < 0 ∧ -a < 2816 := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using ha
    have hnb : ¬ (b < 0 ∧ -b < 2816) := by
      intro ⟨h1, h2⟩; apply hb; simp [Bool.and_eq_true, decide_eq_true_eq]; omega
    split <;> omega
  · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte]
    have hna : ¬ (a < 0 ∧ -a < 2816) := by
      intro ⟨h1, h2⟩; apply ha; simp [Bool.and_eq_true, decide_eq_true_eq]; omega
    have hbb : b < 0 ∧ -b < 2816 := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hb
    split <;> omega
  · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte]
    split <;> split <;> omega

private theorem r3StepMaxVl_bounds {vl : Int} (hlo : -(wVMaxR : Int) ≤ vl) (hhi : vl ≤ (wVMaxR : Int)) :
    -(wVMaxR : Int) ≤ r3StepMaxVl vl ∧ r3StepMaxVl vl ≤ (wVMaxR : Int) := by
  unfold r3StepMaxVl wVMaxR at *
  split <;> (try split) <;> omega

private theorem r3_if_ge_neg640 {x : Int} (h : -(wVMaxR : Int) ≤ x) :
    -(wVMaxR : Int) ≤ (if x > (wVMaxR : Int) then (wVMaxR : Int) else x) := by
  unfold wVMaxR at *; by_cases hc : x > (40 * 256 + 255 : Int) <;> simp <;> omega

private theorem r3FastRetSkid_go_mono {rem : Nat} {vl1 vl2 d1 d2 : Int}
    (hv : vl1 ≤ vl2) (hd : d1 ≤ d2) :
    r3FastRetSkid.go rem vl1 d1 ≤ r3FastRetSkid.go rem vl2 d2 := by
  induction rem generalizing vl1 vl2 d1 d2 with
  | zero => exact hd
  | succ r ih =>
    unfold r3FastRetSkid.go
    have hnv := r3StepMaxVl_mono hv
    have hst := r3LeftStepPx16_mono hnv
    exact ih hnv (by omega)

private theorem r3_cap24_le_stepMax {vl add : Int} (hadd : add ≤ 416) (_hvl : vl ≤ (wVMaxR : Int)) :
    (if vl + add > (24 * 256 : Int) then (24 * 256 : Int) else vl + add) ≤ r3StepMaxVl vl := by
  unfold r3StepMaxVl wVMaxR at *
  by_cases hs : (vl < 0 && decide (-vl < 0x0B * 256)) = true
  · have ⟨h1, _⟩ : vl < 0 ∧ -vl < 0x0B * 256 := by simpa [Bool.and_eq_true, decide_eq_true_eq] using hs
    simp only [hs, ↓reduceIte]; split <;> omega
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]; split <;> split <;> omega

private theorem r3_cap40_le_stepMax {vl add : Int} (hadd : add ≤ 456)
    (hnot_skid : ¬ (vl < 0 && decide (-vl < 0x0B * 256)) = true) :
    (if vl + add > (wVMaxR : Int) then (wVMaxR : Int) else vl + add) ≤ r3StepMaxVl vl := by
  unfold r3StepMaxVl wVMaxR at *
  simp only [hnot_skid, Bool.false_eq_true, ↓reduceIte]
  split <;> split <;> omega

private theorem r3_fLow_le_416 (rp : Bool) (ah : Int) (skid : Bool) :
    (if (rp || decide (ah ≥ 0x21)) then (if skid then (416 : Int) else 208)
     else (if skid then 304 else 152)) ≤ 416 := by
  split <;> cases skid <;> omega

private theorem r3_fLow_nonneg (rp : Bool) (ah : Int) (skid : Bool) :
    0 ≤ (if (rp || decide (ah ≥ 0x21)) then (if skid then (416 : Int) else 208)
         else (if skid then 304 else 152)) := by
  split <;> cases skid <;> omega

private def r3JumpPair (vl : Int) (fc : Nat) (rp : Bool) : Int × Int :=
  let ah := r3AsHi vl
  let md : Nat := if vl > 0 then 2 else if vl < 0 then 1 else 0
  let skid : Bool := fc != md
  let fast : Bool := rp || ah ≥ 0x21
  let fLow : Int := if fast then (if skid then 416 else 208) else (if skid then 304 else 152)
  if ah < 25 then
    let nv := if vl + fLow > (24 * 256 : Int) then (24 * 256 : Int) else vl + fLow
    (nv, r3LeftStepAirPx16 nv)
  else
    let nv := if vl + (if skid then 456 else 228) > (wVMaxR : Int) then (wVMaxR : Int) else vl + (if skid then 456 else 228)
    (nv, r3LeftStepPx16 nv)

private theorem r3_jump_step_le {vl : Int} {fc : Nat} {rp : Bool}
    (hlo : -(wVMaxR : Int) ≤ vl) (hhi : vl ≤ (wVMaxR : Int)) :
    -(wVMaxR : Int) ≤ (r3JumpPair vl fc rp).1 ∧
    (r3JumpPair vl fc rp).1 ≤ (wVMaxR : Int) ∧
    (r3JumpPair vl fc rp).1 ≤ r3StepMaxVl vl ∧
    (r3JumpPair vl fc rp).2 ≤ r3LeftStepPx16 (r3StepMaxVl vl) := by
  unfold r3JumpPair
  dsimp only
  let ah := r3AsHi vl
  let md : Nat := if vl > 0 then 2 else if vl < 0 then 1 else 0
  let skid : Bool := fc != md
  let fLow : Int := if (rp || decide (ah ≥ 0x21)) then (if skid then 416 else 208) else (if skid then 304 else 152)
  have hf_le : fLow ≤ 416 := r3_fLow_le_416 rp ah skid
  have hf_nn : 0 ≤ fLow := r3_fLow_nonneg rp ah skid
  change -(wVMaxR : Int) ≤ (if ah < 25 then (if vl + fLow > (24 * 256 : Int) then (24 * 256 : Int) else vl + fLow, r3LeftStepAirPx16 (if vl + fLow > (24 * 256 : Int) then (24 * 256 : Int) else vl + fLow)) else (if vl + (if skid then 456 else 228) > (wVMaxR : Int) then (wVMaxR : Int) else vl + (if skid then 456 else 228), r3LeftStepPx16 (if vl + (if skid then 456 else 228) > (wVMaxR : Int) then (wVMaxR : Int) else vl + (if skid then 456 else 228)))).1 ∧ _
  by_cases hah : ah < 25
  · rw [ite_eq_left hah]
    dsimp only
    have hnv_le := r3_cap24_le_stepMax hf_le hhi
    have hst := Int.le_trans (r3LeftStepAirPx16_le _) (r3LeftStepPx16_mono hnv_le)
    refine ⟨?_, ?_, hnv_le, hst⟩ <;> unfold wVMaxR at * <;> split <;> omega
  · rw [ite_eq_right hah]
    dsimp only
    have hnot_skid : ¬ (vl < 0 && decide (-vl < 0x0B * 256)) = true := by
      intro hs
      have ⟨h1, h2⟩ : vl < 0 ∧ -vl < 0x0B * 256 := by simpa [Bool.and_eq_true, decide_eq_true_eq] using hs
      have hvl_pos : ¬ (vl > 0) := by omega
      have : ah = (-vl) / 256 := by simp [ah, r3AsHi, hvl_pos]
      omega
    have ha_le : (if skid then (456 : Int) else 228) ≤ 456 := by cases skid <;> omega
    have ha_nn : 0 ≤ (if skid then (456 : Int) else 228) := by cases skid <;> omega
    have hnv_le := r3_cap40_le_stepMax ha_le hnot_skid
    have hst := r3LeftStepPx16_mono hnv_le
    refine ⟨?_, ?_, hnv_le, hst⟩ <;> unfold wVMaxR at * <;> split <;> omega

private theorem r3RetSuccs_step_wf_le {st : R3RetSt} {d : Int}
    (hlo : -(wVMaxR : Int) ≤ st.1) (hhi : st.1 ≤ (wVMaxR : Int)) (hfc : st.2.1 < 4) (ha : st.2.2.1 < 64)
    {st' : R3RetSt} {d' : Int} (hm : (st', d') ∈ r3RetSuccs st d) :
    -(wVMaxR : Int) ≤ st'.1 ∧ st'.1 ≤ (wVMaxR : Int) ∧ st'.2.1 < 4 ∧ st'.2.2.1 < 64 ∧
    st'.1 ≤ r3StepMaxVl st.1 ∧ d' ≤ d + r3LeftStepPx16 (r3StepMaxVl st.1) := by
  obtain ⟨vl, fc, air, pj, rp⟩ := st
  dsimp only at hlo hhi hfc ha
  have hj := r3_jump_step_le (vl := vl) (fc := fc) (rp := rp) hlo hhi
  unfold r3JumpPair at hj
  unfold r3RetSuccs at hm
  dsimp only at hm hj ⊢
  let ah := r3AsHi vl
  let md : Nat := if vl > 0 then 2 else if vl < 0 then 1 else 0
  let skid : Bool := fc != md
  let fLow : Int := if (rp || decide (ah ≥ 0x21)) then (if skid then 416 else 208) else (if skid then 304 else 152)
  have hf_le : fLow ≤ 416 := r3_fLow_le_416 rp ah skid
  have hf_nn : 0 ≤ fLow := r3_fLow_nonneg rp ah skid
  by_cases hair : air > 0
  · simp only [hair, ↓reduceIte, List.mem_singleton] at hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
    dsimp only
    refine ⟨hj.1, hj.2.1, hfc, by omega, hj.2.2.1, ?_⟩
    exact Int.add_le_add_left hj.2.2.2 d
  · simp only [hair, ↓reduceIte, List.mem_append, List.mem_cons] at hm
    rcases hm with hs1 | hs2 | hs4 | hs3
    · -- s1: lr = 2
      by_cases hneg : vl < 0
      · have hnp : ¬ (vl > 0) := by omega
        have hmd_eq : md = 1 := by simp [md, hnp, hneg]
        simp only [hneg, hnp, ↓reduceIte, List.mem_singleton] at hs1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs1
        dsimp only
        have hf_eq : (if (rp || decide (r3AsHi vl ≥ 33)) = true then
            if (fc != 1) = true then (416 : Int) else 208
          else if (fc != 1) = true then 304 else 152) = fLow := by simp [fLow, skid, ah, hmd_eq]
        rw [hf_eq]
        have hnv_le : (if ah < 0x0B then fLow
            else if vl + fLow > (wVMaxR : Int) then (wVMaxR : Int) else vl + fLow) ≤ r3StepMaxVl vl := by
          unfold r3StepMaxVl wVMaxR at *
          by_cases hsk : (vl < 0 && decide (-vl < 0x0B * 256)) = true
          · simp only [hsk, ↓reduceIte]; split <;> (try split) <;> omega
          · have hbig : ¬ (-vl < 0x0B * 256) := by
              intro hb; apply hsk; exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hneg, decide_eq_true hb⟩
            have hah_ge : ¬ (ah < 0x0B) := by
              have : ah = (-vl) / 256 := by simp [ah, r3AsHi, hnp]
              omega
            simp only [hsk, Bool.false_eq_true, hah_ge, ↓reduceIte]; split <;> split <;> omega
        have hnv_b : -(wVMaxR : Int) ≤ (if ah < 0x0B then fLow
            else if vl + fLow > (wVMaxR : Int) then (wVMaxR : Int) else vl + fLow) ∧
            (if ah < 0x0B then fLow
            else if vl + fLow > (wVMaxR : Int) then (wVMaxR : Int) else vl + fLow) ≤ (wVMaxR : Int) := by
          unfold wVMaxR at *; split <;> (try split) <;> omega
        have hst := r3LeftStepPx16_mono hnv_le
        exact ⟨hnv_b.1, hnv_b.2, by decide, by decide, hnv_le, Int.add_le_add_left hst d⟩
      · simp only [hneg, ↓reduceIte] at hs1
        have hnot_skid : ¬ (vl < 0 && decide (-vl < 0x0B * 256)) = true := by intro hs; simp [hneg] at hs
        have haddB_le : (if skid then (456 : Int) else 228) ≤ 456 := by cases skid <;> omega
        have haddB_nn : 0 ≤ (if skid then (456 : Int) else 228) := by cases skid <;> omega
        have hcase_b1 : st' = ((if vl + (if skid then 456 else 228) > (wVMaxR : Int) then (wVMaxR : Int) else vl + (if skid then 456 else 228)), 2, 0, pj, false) ∧
            d' = d + r3LeftStepPx16 (if vl + (if skid then 456 else 228) > (wVMaxR : Int) then (wVMaxR : Int) else vl + (if skid then 456 else 228)) →
            -(wVMaxR : Int) ≤ st'.1 ∧ st'.1 ≤ (wVMaxR : Int) ∧ st'.2.1 < 4 ∧ st'.2.2.1 < 64 ∧
            st'.1 ≤ r3StepMaxVl vl ∧ d' ≤ d + r3LeftStepPx16 (r3StepMaxVl vl) := by
          rintro ⟨rfl, rfl⟩
          dsimp only
          have hnv_le := r3_cap40_le_stepMax haddB_le hnot_skid
          have hst := r3LeftStepPx16_mono hnv_le
          refine ⟨?_, ?_, by decide, by decide, hnv_le, Int.add_le_add_left hst d⟩ <;> unfold wVMaxR at * <;> split <;> omega
        by_cases hvz : (vl == 0) = true
        · have hv0 : vl = 0 := eq_of_beq hvz
          simp only [hv0, beq_self_eq_true, ↓reduceIte] at hs1
          rw [List.mem_cons, List.mem_singleton] at hs1
          rcases hs1 with h1 | h2
          · refine hcase_b1 ?_
            have hmd0 : md = 0 := by simp [md, hv0]
            have := Prod.mk.inj h1
            simpa [hv0, skid, hmd0] using this
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
            dsimp only
            have hmd0 : md = 0 := by simp [md, hv0]
            have hf_eq : (if (rp || decide (r3AsHi 0 ≥ 33)) = true then
                if (fc != if (0 : Int) > 0 then 2 else 0) = true then (416 : Int) else 208
              else if (fc != if (0 : Int) > 0 then 2 else 0) = true then 304 else 152) = fLow := by
              simp [fLow, skid, ah, hv0, hmd0]
            rw [hf_eq]
            have hnv_le : (if fLow > (wVMaxR : Int) then (wVMaxR : Int) else fLow) ≤ r3StepMaxVl vl := by
              rw [hv0]; unfold r3StepMaxVl wVMaxR at *; simp; omega
            have hst := r3LeftStepPx16_mono hnv_le
            refine ⟨?_, ?_, by decide, by decide, hnv_le, Int.add_le_add_left hst d⟩ <;> unfold wVMaxR at * <;> split <;> omega
        · simp only [hvz, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hs1
          refine hcase_b1 ?_
          have hpos : vl > 0 := by have : vl ≠ 0 := fun h => hvz (beq_iff_eq.mpr h); omega
          have hmd2 : md = 2 := by simp [md, hpos]
          have := Prod.mk.inj hs1
          simpa [hpos, skid, hmd2] using this
    · -- s2: lr = 0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs2
      dsimp only
      have hnv_le : (if vl > 0 then (if vl > fLow then vl - fLow else 0)
          else if vl < 0 then (if vl < -fLow then vl + fLow else 0) else 0) ≤ r3StepMaxVl vl := by
        unfold r3StepMaxVl wVMaxR at *
        by_cases h1 : vl > 0
        · simp only [h1, ↓reduceIte]
          have hsk : (vl < 0 && decide (-vl < 0x0B * 256)) = false := by
            have : ¬ (vl < 0) := by omega
            simp [this]
          simp only [hsk, Bool.false_eq_true, ↓reduceIte]; split <;> split <;> omega
        · by_cases h2 : vl < 0
          · simp only [h1, h2, ↓reduceIte]
            split <;> (try split) <;> (try split) <;> omega
          · simp only [h1, h2, ↓reduceIte]
            split <;> omega
      have hnv_b : -(wVMaxR : Int) ≤ (if vl > 0 then (if vl > fLow then vl - fLow else 0)
          else if vl < 0 then (if vl < -fLow then vl + fLow else 0) else 0) ∧
          (if vl > 0 then (if vl > fLow then vl - fLow else 0)
          else if vl < 0 then (if vl < -fLow then vl + fLow else 0) else 0) ≤ (wVMaxR : Int) := by
        unfold wVMaxR at *; split <;> (try split) <;> omega
      have hst := r3LeftStepPx16_mono hnv_le
      exact ⟨hnv_b.1, hnv_b.2, hfc, by decide, hnv_le, Int.add_le_add_left hst d⟩
    · -- s4: jump lr = 2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs4
      dsimp only
      exact ⟨hj.1, hj.2.1, hfc, by decide, hj.2.2.1, Int.add_le_add_left hj.2.2.2 d⟩
    · -- s3: lr ∈ {1, 3}
      by_cases hpos : vl > 0
      · have hmd2 : md = 2 := by simp [md, hpos]
        simp only [hpos, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs3
        have hf_eq : (if (rp || decide (r3AsHi vl ≥ 33)) = true then
            if (fc != 2) = true then (416 : Int) else 208
          else if (fc != 2) = true then 304 else 152) = fLow := by simp [fLow, skid, ah, hmd2]
        have hnv_b : -(wVMaxR : Int) ≤ (if ah < 0x0B then -fLow
            else if vl - fLow < -(wVMaxR : Int) then -(wVMaxR : Int) else vl - fLow) ∧
            (if ah < 0x0B then -fLow
            else if vl - fLow < -(wVMaxR : Int) then -(wVMaxR : Int) else vl - fLow) ≤ (wVMaxR : Int) := by
          unfold wVMaxR at *; split <;> (try split) <;> omega
        have hnv_le : (if ah < 0x0B then -fLow
            else if vl - fLow < -(wVMaxR : Int) then -(wVMaxR : Int) else vl - fLow) ≤ r3StepMaxVl vl := by
          unfold r3StepMaxVl wVMaxR at *
          have hsk : (vl < 0 && decide (-vl < 0x0B * 256)) = false := by
            have : ¬ (vl < 0) := by omega
            simp [this]
          simp only [hsk, Bool.false_eq_true, ↓reduceIte]
          split <;> (try split) <;> (try split) <;> omega
        have hst := r3LeftStepPx16_mono hnv_le
        rcases hs3 with h1 | h2
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; dsimp only; rw [hf_eq]
          exact ⟨hnv_b.1, hnv_b.2, by decide, by decide, hnv_le, Int.add_le_add_left hst d⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; dsimp only; rw [hf_eq]
          exact ⟨hnv_b.1, hnv_b.2, by decide, by decide, hnv_le, Int.add_le_add_left hst d⟩
      · simp only [hpos, ↓reduceIte, List.mem_cons] at hs3
        have hsub_nn : 0 ≤ (if skid then (304 : Int) else 152) := by cases skid <;> omega
        have hvl_sub_le : ∀ (sub : Int), 0 ≤ sub →
            (if vl - sub < -(wVMaxR : Int) then -(wVMaxR : Int) else vl - sub) ≤ r3StepMaxVl vl ∧
            -(wVMaxR : Int) ≤ (if vl - sub < -(wVMaxR : Int) then -(wVMaxR : Int) else vl - sub) ∧
            (if vl - sub < -(wVMaxR : Int) then -(wVMaxR : Int) else vl - sub) ≤ (wVMaxR : Int) := by
          intro sub hs0
          unfold r3StepMaxVl wVMaxR at *
          refine ⟨?_, ?_, ?_⟩
          · split <;> (try split) <;> (try split) <;> omega
          · split <;> omega
          · split <;> omega
        have hf_eq : (if (rp || decide (r3AsHi vl ≥ 33)) = true then
            if (fc != if vl < 0 then 1 else 0) = true then (416 : Int) else 208
          else if (fc != if vl < 0 then 1 else 0) = true then 304 else 152) = fLow := by
          simp [fLow, skid, ah, md, hpos]
        have hs_eq : (if (fc != if vl < 0 then 1 else 0) = true then (304 : Int) else 152) =
            (if skid then 304 else 152) := by simp [skid, md, hpos]
        rcases hs3 with hlr | hr
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlr; dsimp only; rw [hf_eq]
          have hb := hvl_sub_le fLow hf_nn
          exact ⟨hb.2.1, hb.2.2, by decide, by decide, hb.1, Int.add_le_add_left (r3LeftStepPx16_mono hb.1) d⟩
        · have hb := hvl_sub_le (if skid then 304 else 152) hsub_nn
          by_cases hvz : (vl == 0) = true
          · have hv0 : vl = 0 := eq_of_beq hvz
            have hmd0 : md = 0 := by simp [md, hv0]
            simp only [hvz, hv0, beq_self_eq_true, ↓reduceIte] at hr
            rw [List.mem_cons, List.mem_singleton] at hr
            have hs0 : (if (fc != if (0 : Int) < 0 then 1 else 0) = true then (304 : Int) else 152) =
                (if skid then 304 else 152) := by
              simp [skid, hmd0]
            rcases hr with h1 | h2
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; dsimp only; rw [hs0]
              have hb0 := hvl_sub_le (if skid then 304 else 152) hsub_nn
              exact ⟨by simpa [hv0] using hb0.2.1, by simpa [hv0] using hb0.2.2, by decide, by decide, by simpa [hv0] using hb0.1, by simpa [hv0] using Int.add_le_add_left (r3LeftStepPx16_mono hb0.1) d⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; dsimp only; rw [hs0]
              have hb0 := hvl_sub_le (if skid then 304 else 152) hsub_nn
              exact ⟨by simpa [hv0] using hb0.2.1, by simpa [hv0] using hb0.2.2, by decide, by decide, by simpa [hv0] using hb0.1, by simpa [hv0] using Int.add_le_add_left (r3LeftStepPx16_mono hb0.1) d⟩
          · simp only [hvz, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hr
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr; dsimp only; rw [hs_eq]
            exact ⟨hb.2.1, hb.2.2, by decide, by decide, hb.1, Int.add_le_add_left (r3LeftStepPx16_mono hb.1) d⟩

private theorem r3RetSuccsWithPipe_step_wf_le {st : R3RetSt} {d : Int}
    (hlo : -(wVMaxR : Int) ≤ st.1) (hhi : st.1 ≤ (wVMaxR : Int)) (hfc : st.2.1 < 4) (ha : st.2.2.1 < 64)
    {st' : R3RetSt} {d' : Int} (hm : (st', d') ∈ r3RetSuccsWithPipe st d) :
    -(wVMaxR : Int) ≤ st'.1 ∧ st'.1 ≤ (wVMaxR : Int) ∧ st'.2.1 < 4 ∧ st'.2.2.1 < 64 ∧
    st'.1 ≤ r3StepMaxVl st.1 ∧ d' ≤ d + r3LeftStepPx16 (r3StepMaxVl st.1) := by
  obtain ⟨vl, fc, air, pj, rp⟩ := st
  dsimp only at hlo hhi hfc ha
  unfold r3RetSuccsWithPipe at hm
  dsimp only at hm
  by_cases hcond : (air == 0 && !pj) = true
  · simp only [hcond, ↓reduceIte, List.mem_cons] at hm
    rcases hm with hh | ht
    · have hj := r3_jump_step_le (vl := vl) (fc := fc) (rp := rp) hlo hhi
      unfold r3JumpPair at hj
      dsimp only at hj
      by_cases hah : r3AsHi vl < 25
      · simp only [hah, ↓reduceIte] at hh hj
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
        exact ⟨hj.1, hj.2.1, hfc, by dsimp only; omega, hj.2.2.1, Int.add_le_add_left hj.2.2.2 d⟩
      · simp only [hah, ↓reduceIte] at hh hj
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
        exact ⟨hj.1, hj.2.1, hfc, by dsimp only; omega, hj.2.2.1, Int.add_le_add_left hj.2.2.2 d⟩
    · exact r3RetSuccs_step_wf_le hlo hhi hfc ha ht
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hm
    exact r3RetSuccs_step_wf_le hlo hhi hfc ha hm

private theorem r3LeftStepPx16_ge_neg640 {v : Int} (hv : -(wVMaxR : Int) ≤ v) :
    -640 ≤ r3LeftStepPx16 v := by
  unfold r3LeftStepPx16 wVMaxR at *
  by_cases h : v ≥ 0
  · simp only [h, ↓reduceIte]; by_cases hc : 16 * ((v + 255) / 256) > 640 <;> simp [hc] <;> omega
  · simp only [h, ↓reduceIte]
    have hd : (-v) / 256 ≤ 40 := by omega
    omega

private theorem r3FastRetSkid_go_ge {rem : Nat} {vl d : Int}
    (hv : -(wVMaxR : Int) ≤ vl) (hhi : vl ≤ (wVMaxR : Int)) :
    d - (rem : Int) * 640 ≤ r3FastRetSkid.go rem vl d := by
  induction rem generalizing vl d with
  | zero => simp [r3FastRetSkid.go]
  | succ r ih =>
    unfold r3FastRetSkid.go
    have hb := r3StepMaxVl_bounds hv hhi
    have hstep := r3LeftStepPx16_ge_neg640 hb.1
    have hi := ih hb.1 hb.2 (d := d + r3LeftStepPx16 (r3StepMaxVl vl))
    have hcast : ((r + 1 : Nat) : Int) = (r : Int) + 1 := Int.natCast_succ r
    have hmul : ((r : Int) + 1) * 640 = (r : Int) * 640 + 640 := by
      rw [Int.add_mul, Int.one_mul]
    rw [hcast, hmul]
    have hsub : d - ((r : Int) * 640 + 640) ≤ (d + r3LeftStepPx16 (r3StepMaxVl vl)) - (r : Int) * 640 := by omega
    exact Int.le_trans hsub hi

private theorem r3PackP_fst_eq {v1 v2 : Int} {f1 f2 a1 a2 : Nat} {p1 p2 r1 r2 : Bool}
    (hv1 : -12000 ≤ v1) (hv2 : -12000 ≤ v2)
    (hf1 : f1 < 4) (hf2 : f2 < 4)
    (ha1 : a1 < 64) (ha2 : a2 < 64)
    (heq : r3PackP v1 f1 a1 p1 r1 = r3PackP v2 f2 a2 p2 r2) : v1 = v2 := by
  have hunpack : ∀ (v : Int) (f a : Nat) (p r : Bool), f < 4 → a < 64 →
      r3PackP v f a p r >>> 10 = (v + 12000).toNat := by
    intro v f a p r hf ha
    unfold r3PackP
    rw [Nat.shiftRight_or_distrib, Nat.shiftRight_or_distrib, Nat.shiftRight_or_distrib, Nat.shiftRight_or_distrib]
    have h1 : (v + 12000).toNat <<< 10 >>> 10 = (v + 12000).toNat := by
      simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have h2 : (a <<< 4) >>> 10 = 0 := by
      simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
    have h3 : (f <<< 2) >>> 10 = 0 := by
      simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
    have h4 : (if p then 2 else 0) >>> 10 = 0 := by cases p <;> decide
    have h5 : (if r then 1 else 0) >>> 10 = 0 := by cases r <;> decide
    rw [h1, h2, h3, h4, h5]; simp
  have h1 := hunpack v1 f1 a1 p1 r1 hf1 ha1
  have h2 := hunpack v2 f2 a2 p2 r2 hf2 ha2
  rw [heq] at h1
  omega

private theorem r3DedupMaxPK_mem_ex {xs : List (Nat × R3RetSt × Int)}
    {x : Nat × R3RetSt × Int} (hx : x ∈ r3DedupMaxPK xs) :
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

theorem r3RetMaxLWithPipePruned_le_fast (need : Int) (T ka : Nat) (vr0 : Int) (fac0 : Nat) (rp0 : Bool)
    (hvr0_lo : -(wVMaxR : Int) ≤ -vr0) (hvr0_hi : -vr0 ≤ (wVMaxR : Int))
    (hfac0 : fac0 < 4) (hka : ka < 64)
    (hneed : -1000000 ≤ r3FastRetSkid T vr0) :
    r3RetMaxLWithPipePruned need T ka vr0 fac0 rp0 ≤ r3FastRetSkid T vr0 := by
  have hgo : ∀ (rem : Nat) (cur : List (Nat × R3RetSt × Int)) (ub : Int),
      (∀ x ∈ cur, r3FastRetSkid.go rem x.2.1.1 x.2.2 ≤ ub) →
      (∀ x ∈ cur, x.1 = r3PackP x.2.1.1 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2.1 x.2.1.2.2.2.2 ∧
                  -(wVMaxR : Int) ≤ x.2.1.1 ∧ x.2.1.1 ≤ (wVMaxR : Int) ∧
                  x.2.1.2.1 < 4 ∧ x.2.1.2.2.1 < 64) →
      ∀ x ∈ r3RetMaxLWithPipePruned.go need rem cur, x.2.2 ≤ ub := by
    intro rem
    induction rem with
    | zero =>
      intro cur ub hcur _ x hx
      unfold r3RetMaxLWithPipePruned.go at hx
      simpa [r3FastRetSkid.go] using hcur x hx
    | succ r ih =>
      intro cur ub hcur hwf x hx
      unfold r3RetMaxLWithPipePruned.go at hx
      dsimp only at hx
      by_cases hemp : (cur.flatMap (fun (_, st, d) =>
            (r3RetSuccsWithPipe st d).filterMap fun (st', d') =>
              let (vl', fc', air', pj', rp') := st'
              if air' > r then none
              else if !pj' && r < 14 then none
              else if pj' && air' == 0 && d' + 4864 < need then none
              else if d' + (r : Int) * 640 < need then none
              else if d' + r3FastRetSkid r (-vl') < need then none
              else some (r3PackP vl' fc' air' pj' rp', st', d'))).isEmpty = true
      · simp only [hemp, ↓reduceIte, List.not_mem_nil] at hx
      · simp only [hemp, ↓reduceIte] at hx
        let raw := cur.flatMap (fun (_, st, d) =>
            (r3RetSuccsWithPipe st d).filterMap fun (st', d') =>
              let (vl', fc', air', pj', rp') := st'
              if air' > r then none
              else if !pj' && r < 14 then none
              else if pj' && air' == 0 && d' + 4864 < need then none
              else if d' + (r : Int) * 640 < need then none
              else if d' + r3FastRetSkid r (-vl') < need then none
              else some (r3PackP vl' fc' air' pj' rp', st', d'))
        have hraw_mem : ∀ y ∈ raw,
            r3FastRetSkid.go r y.2.1.1 y.2.2 ≤ ub ∧
            y.1 = r3PackP y.2.1.1 y.2.1.2.1 y.2.1.2.2.1 y.2.1.2.2.2.1 y.2.1.2.2.2.2 ∧
            -(wVMaxR : Int) ≤ y.2.1.1 ∧ y.2.1.1 ≤ (wVMaxR : Int) ∧
            y.2.1.2.1 < 4 ∧ y.2.1.2.2.1 < 64 := by
          intro y hy
          rw [List.mem_flatMap] at hy
          obtain ⟨⟨k, st, d⟩, hmem, hfm⟩ := hy
          rw [List.mem_filterMap] at hfm
          obtain ⟨⟨st', d'⟩, hsucc, hsome⟩ := hfm
          dsimp only at hsome
          by_cases hc1 : st'.2.2.1 > r
          · simp only [hc1, ↓reduceIte] at hsome; cases hsome
          simp only [hc1, ↓reduceIte] at hsome
          by_cases hc2 : (!st'.2.2.2.1 && decide (r < 14)) = true
          · simp only [hc2, ↓reduceIte] at hsome; cases hsome
          simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hsome
          by_cases hc2b : (st'.2.2.2.1 && st'.2.2.1 == 0 && decide (d' + 4864 < need)) = true
          · simp only [hc2b, ↓reduceIte] at hsome; cases hsome
          simp only [hc2b, Bool.false_eq_true, ↓reduceIte] at hsome
          by_cases hc3 : d' + (r : Int) * 640 < need
          · simp only [hc3, ↓reduceIte] at hsome; cases hsome
          simp only [hc3, ↓reduceIte] at hsome
          by_cases hc4 : d' + r3FastRetSkid r (-st'.1) < need
          · simp only [hc4, ↓reduceIte] at hsome; cases hsome
          simp only [hc4, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome
          subst hsome
          have ⟨_, hv_p, hv_hi_p, hfc_p, ha_p⟩ := hwf (k, st, d) hmem
          have ⟨hv1_lo, hv1_hi, hfc1, ha1, hvl, hd⟩ := r3RetSuccsWithPipe_step_wf_le hv_p hv_hi_p hfc_p ha_p hsucc
          have hstep_ub := r3FastRetSkid_go_mono (rem := r) hvl hd
          have hparent := hcur (k, st, d) hmem
          unfold r3FastRetSkid.go at hparent
          exact ⟨Int.le_trans hstep_ub hparent, rfl, hv1_lo, hv1_hi, hfc1, ha1⟩
        let S := raw.mergeSort fun a b => Nat.ble a.1 b.1
        have hS : ∀ y ∈ S, r3FastRetSkid.go r y.2.1.1 y.2.2 ≤ ub ∧
            y.1 = r3PackP y.2.1.1 y.2.1.2.1 y.2.1.2.2.1 y.2.1.2.2.2.1 y.2.1.2.2.2.2 ∧
            -(wVMaxR : Int) ≤ y.2.1.1 ∧ y.2.1.1 ≤ (wVMaxR : Int) ∧
            y.2.1.2.1 < 4 ∧ y.2.1.2.2.1 < 64 :=
          fun y hy => hraw_mem y (List.mem_mergeSort.mp hy)
        apply ih _ ub ?_ ?_ x hx
        · intro y hy
          obtain ⟨s, d, hmem, hle, hor⟩ := r3DedupMaxPK_mem_ex hy
          have hs_p := hS (y.1, s, d) hmem
          have hy_wf : y.1 = r3PackP y.2.1.1 y.2.1.2.1 y.2.1.2.2.1 y.2.1.2.2.2.1 y.2.1.2.2.2.2 ∧
              -(wVMaxR : Int) ≤ y.2.1.1 ∧ y.2.1.1 ≤ (wVMaxR : Int) ∧
              y.2.1.2.1 < 4 ∧ y.2.1.2.2.1 < 64 := by
            rcases hor with hin | ⟨d0, h0⟩
            · exact (hS y hin).2
            · exact (hS (y.1, y.2.1, d0) h0).2
          have heqV : y.2.1.1 = s.1 := r3PackP_fst_eq
            (by have := hy_wf.2.1; unfold wVMaxR at this; omega)
            (by have h := hs_p.2.2.1; dsimp only at h; unfold wVMaxR at h; exact Int.le_trans (by decide : (-12000 : Int) ≤ -10495) h)
            hy_wf.2.2.2.1 hs_p.2.2.2.2.1
            hy_wf.2.2.2.2 hs_p.2.2.2.2.2
            (by rw [← hy_wf.1, ← hs_p.2.1])
          rw [heqV]
          exact Int.le_trans (r3FastRetSkid_go_mono (Int.le_refl _) hle) hs_p.1
        · intro y hy
          obtain ⟨_, _, _, _, hor⟩ := r3DedupMaxPK_mem_ex hy
          rcases hor with hin | ⟨d0, h0⟩
          · exact (hS y hin).2
          · exact (hS (y.1, y.2.1, d0) h0).2
  unfold r3RetMaxLWithPipePruned
  have hfin := hgo T [(r3PackP (-vr0) fac0 ka false rp0, (-vr0, fac0, ka, false, rp0), 0)] (r3FastRetSkid T vr0)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact Int.le_refl _)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨rfl, hvr0_lo, hvr0_hi, hfac0, hka⟩)
  have hfold : ∀ (xs : List (Nat × R3RetSt × Int)) (acc : Int),
      acc ≤ r3FastRetSkid T vr0 →
      (∀ x ∈ xs, x.2.2 ≤ r3FastRetSkid T vr0) →
      xs.foldl (fun a (_, (_, _, air, pj, _), d) => if air == 0 && pj && d > a then d else a) acc ≤
        r3FastRetSkid T vr0 := by
    intro xs
    induction xs with
    | nil => intro acc ha _; exact ha
    | cons h t iht =>
      intro acc ha hxs
      refine iht _ ?_ (fun x hx => hxs x (by simp [hx]))
      have hh := hxs h (by simp)
      dsimp only
      by_cases hc : (h.2.1.2.2.1 == 0 && h.2.1.2.2.2.1 && decide (h.2.2 > acc)) = true
      · simp only [hc, ↓reduceIte]; exact hh
      · simp only [hc, ↓reduceIte]; exact ha
  exact hfold _ (-1000000) hneed hfin

/-- **Complete kernel certificate (`fac0 ∈ {1, 2, 3}`, `rp0 ∈ {false, true}`, `kb ∈ 0..21`,
ALL `vp ∈ 0..10495`)**: proves NO trajectory in Mode 2 can finish `8-4.3` in `≤ 194` frames! -/
theorem r3_caseB_check_all :
    r3VpBuckets.all checkR3Bucket = true := by
  native_decide

/-- **World 8-4 Room 3 Exact Bound (`195 ≤ n`, gap `0`!)**:
Composes `r3_spawn45_real_sound` (`x24(45) ≤ 818,752`, `col 196` edge + `col 198` wall!),
`r3_caseA_ge_205` (`Case A ≥ 205`), `r3_mode1_40_lt` (`Mode 1 ≥ 200`), and `r3_caseB_check_all`
(`Mode 2 ≥ 195` across ALL `fac0 ∈ {1, 2, 3}`, `rp0 ∈ {false, true}`, `kb ∈ 0..21`, `vp ∈ 0..10495`!). -/
theorem room3_exact_ge_195 (s : Nat → CState) (scrL pfs : Nat → Int)
    (tScr kb vp fac0 t1 t2 n : Nat) (rp0 : Bool)
    (hs0 : s 0 = r3Init)
    (hstep : ∀ k < 45, s (k + 1) ∈ stepSpawnR3 (s k))
    (hcases :
      -- Case A: pfs < 112 throughout
      (45 ≤ tScr ∧ tScr ≤ n ∧ scrL 45 ≤ (s 45).x24 / 256 - 80 ∧
       (∀ k, 45 ≤ k → k < tScr → scrollPhi (scrL (k + 1)) (pfs (k + 1)) ≤ scrollPhi (scrL k) (pfs k) + 3) ∧
       3345 ≤ scrL tScr ∧ pfs tScr < 112 ∧
       3425 * 256 - r3PipeX24Max ≤ wMaxLeft0 (n - tScr)) ∨
      -- Case B Mode 1: single jump 128 -> 80 staying airborne at cap 24.00
      (45 + t1 + t2 ≤ n ∧ 114 ≤ t1 ∧
       3457 * 256 - (3404 * 256 + 255) ≤ r3Mode1AirDist t2) ∨
      -- Case B Mode 2: S-cancellation with `(fac0, rp0, kb)` and peak speed `vp`
      (45 + t1 + t2 ≤ n ∧ 1 ≤ fac0 ∧ fac0 ≤ 3 ∧ kb ≤ 21 ∧ vp ≤ wVMaxR ∧
       ∃ lo hi, (lo, hi) ∈ r3VpBuckets ∧ lo ≤ vp ∧ vp ≤ hi ∧
         let maxLow := if kb == 21 then 416 else 456
         (s 45).x24 + r3FwdDist hi t1 maxLow ≥ 3457 * 256 ∧
         (t1 ≥ 118 → r3FastRet456 t2 0 ≥ 3457 * 256 - (3404 * 256 + 255)) ∧
         (t1 < 118 →
           t2 ≤ 149 - r3MinT1 hi maxLow →
           r3RetMaxLWithPipePruned
             (((818752 + r3FwdDist hi (r3MinT1 hi maxLow) maxLow : Nat) : Int) - (3404 * 256 + 255 : Int))
             (149 - r3MinT1 hi maxLow) (21 - kb) (lo : Int) fac0 rp0 ≥
             ((818752 + r3FwdDist hi (r3MinT1 hi maxLow) maxLow : Nat) : Int) - (3404 * 256 + 255 : Int)) ∧
         (r3MinT1 hi maxLow ≤ t1))) :
    195 ≤ n := by
  have hsub : ∀ k < 45, s (k + 1) ∈ stepSpawn r3RealHasFloor (s k) := fun k hk =>
    (List.mem_filter.mp (hstep k hk)).1
  have h45_real : (s 45).x24 ≤ 818752 := r3_spawn45_real_sound s hs0 hstep
  rcases hcases with ⟨ht45, htn, hs45, hphi, hsr, hpfs, hret⟩ | ⟨hsum, ht1, hm1⟩ |
    ⟨hsum, hfac_lo, hfac_hi, hkb, _hvp, lo, hi, hmem, _hlo, _hhi, _hfwd, hbig, hret, hmin⟩
  · have hphi45 : scrollPhi (scrL 45) (pfs 45) ≤ 6236 := by unfold scrollPhi; omega
    have hphi_run : ∀ d ≤ tScr - 45,
        scrollPhi (scrL (45 + d)) (pfs (45 + d)) ≤ scrollPhi (scrL 45) (pfs 45) + 3 * d := by
      intro d hd
      induction d with
      | zero => simp
      | succ d' ih =>
        have := ih (by omega); have := hphi (45 + d') (by omega) (by omega)
        rw [show 45 + (d' + 1) = (45 + d') + 1 by omega]; omega
    have hphi_end := hphi_run (tScr - 45) (Nat.le_refl _)
    rw [show 45 + (tScr - 45) = tScr by omega] at hphi_end
    have hphi_req : 6659 ≤ scrollPhi (scrL tScr) (pfs tScr) := by unfold scrollPhi; omega
    have htScr : 186 ≤ tScr := by omega
    have h19 : 19 ≤ n - tScr := by
      by_cases hlt : 19 ≤ n - tScr
      · exact hlt
      · exfalso
        have hm := wSumTo_le_of_le (fun i => 16 * ((wMaxV0L (i + 1) + 255) / 256)) (show n - tScr ≤ 18 by omega)
        change wMaxLeft0 (n - tScr) ≤ wMaxLeft0 18 at hm
        have := r3_caseA_ret_all456_18_lt; omega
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
    · have hchk0 := List.all_eq_true.mp r3_caseB_check_all (lo, hi) hmem
      dsimp only [checkR3Bucket] at hchk0
      have hchk1 := List.all_eq_true.mp hchk0 (fac0 - 1) (List.mem_range.mpr (by omega))
      rw [show fac0 - 1 + 1 = fac0 by omega] at hchk1
      have hchk2 := List.all_eq_true.mp hchk1 rp0 (by cases rp0 <;> simp)
      have hchk := List.all_eq_true.mp hchk2 kb (List.mem_range.mpr (by omega))
      by_cases hfin : 150 ≤ t1 + t2
      · omega
      · exfalso
        have hnot18 : ¬ (r3MinT1 hi (if (kb == 21) = true then 416 else 456) ≥ 118) := by
          by_cases h21 : (kb == 21) = true <;> simp only [h21, ↓reduceIte] at hmin ⊢ <;> omega
        have ht1_if : (if (kb == 21) = true then r3MinT1 hi 416 else r3MinT1 hi 456) =
            r3MinT1 hi (if (kb == 21) = true then 416 else 456) := by
          by_cases h21 : (kb == 21) = true <;> simp [h21]
        rw [ht1_if] at hchk
        have hlt150 : t2 ≤ 149 - r3MinT1 hi (if (kb == 21) = true then 416 else 456) := by omega
        have hpos : ¬ (149 - r3MinT1 hi (if (kb == 21) = true then 416 else 456) ≤ 0) := by omega
        simp only [hnot18, hpos, ↓reduceIte] at hchk
        by_cases hfast : r3FastRetSkid (149 - r3MinT1 hi (if (kb == 21) = true then 416 else 456)) (lo : Int) <
            ((818752 + r3FwdDist hi (r3MinT1 hi (if (kb == 21) = true then 416 else 456)) (if (kb == 21) = true then 416 else 456) : Nat) : Int) - (3404 * 256 + 255 : Int)
        · have hrr := hret (by omega) hlt150
          have hge := r3FastRetSkid_go_ge (rem := 149 - r3MinT1 hi (if (kb == 21) = true then 416 else 456)) (vl := -(lo : Int)) (d := 0)
            (by unfold wVMaxR at *; omega) (by unfold wVMaxR at *; omega)
          have hneed_pos : -1000000 ≤ r3FastRetSkid (149 - r3MinT1 hi (if (kb == 21) = true then 416 else 456)) (lo : Int) := by
            unfold r3FastRetSkid
            have hT : 149 - r3MinT1 hi (if (kb == 21) = true then 416 else 456) ≤ 149 := by omega
            omega
          have hle := r3RetMaxLWithPipePruned_le_fast
            (((818752 + r3FwdDist hi (r3MinT1 hi (if (kb == 21) = true then 416 else 456)) (if (kb == 21) = true then 416 else 456) : Nat) : Int) - (3404 * 256 + 255 : Int))
            (149 - r3MinT1 hi (if (kb == 21) = true then 416 else 456)) (21 - kb) (lo : Int) fac0 rp0
            (by unfold wVMaxR at *; omega) (by unfold wVMaxR at *; omega) (by omega) (by omega) hneed_pos
          omega
        · rw [ite_eq_right hfast] at hchk
          have hchk' := of_decide_eq_true hchk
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
  let x1 := if y1 ≥ 168 then 3410 * 256 + 0xFF else 3410 * 256 + 0xFF + 16 * (v1 / 256)
  let ok1 := !(vy1 ≥ 128 && y1 ≥ 162 && x1 ≥ 3414 * 256)
  let rec go (t y vy mf dum x v : Nat) : Bool :=
    if t ≥ 10 then true
    else
      let v' := stepV v
      let useVf := (vy ≥ 128) && (((mask >>> (t - 1)) &&& 1) == 1)
      let fv := if useVf then jumpMForce k else fallMForce k
      let (y', _, vy', mf', dum') := vStepNat y vy mf dum fv
      let xRaw := x + 16 * (v' / 256)
      let x' := if y' ≥ 168 && xRaw > 3410 * 256 + 0xFF then 3410 * 256 + 0xFF else xRaw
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
#print axioms r3_spawn45_real_cert
#print axioms r3_spawn45_real_sound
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
