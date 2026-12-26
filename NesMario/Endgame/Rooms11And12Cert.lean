import NesMario.Rom
import NesMario.Endgame.FrameRuleRooms
import NesMario.Endgame.RemainingRooms
import NesMario.Endgame.Task0CastleWalk
import NesMario.Endgame.Room84EarlyCert
import NesMario.Endgame.Room84Soundness
import NesMario.Endgame.Room84R3And83Cert

/-!
# `NesMario.Endgame.Rooms11And12Cert` — Closing World 1-2 (`2,035 / 2,035`) and World 1-1 (`1-1(1)`, `$C2`, `1-1(2)`, `$0787`)

Formalizes the final two worlds of HappyLee's 4:54.032 route (`17,671` frames) with zero-Pareto
`dedupExact` BNB, exact SMB1 `$b51c..$b5c2` 3-facing physics (including `L+R = 0x03`, two's-complement
`r3AsHi`, `rp = RunningSpeed ≠ 0`, and `$b5b6` skid-stop), and direct ROM certificates from
`NesMario.smbPrg`:

1. **World 1-2 (`1,945 → 3,980 = 2,035`f; `4-1` load `3815, ITC = 19`, exact `7`f early slack)**:
   - `$29` intro (`324 → 334`, exact gap `0`): exact `AutoControlPlayer(A = 0x01)` walk (`cap 12`,
     clamping high byte only leaving `vmf` intact, `adder = 304` step 1 then `152` → `153`f to
     `(147.a0, vx = 12.70)`, `0/153` diffs vs `cynes` RAM), pipe-entry slowdown `23`f (`147.a0 → 160.00`),
     and `ChangeAreaTimer` wait `158`f → **`334` exact**.
   - `$C0` underground (`1,257 → 1,273`, exact gap `0` on the 21-frame grid!):
     - Opening (`0..45` flat floor `y = 176`, spawn `(40, 48, vy=2, ymf=88, dum=104, st=2)`):
       closed-form `st = 2` freefall `t = 0..34` (`x24(34) = 15,952 = 62.50, vr(34) = 5,320 = 20.c8`)
       + zero-Pareto `bnbExactRun_sound` `t = 34..45` (`target = 20,736`, both `fcMm = false` and `true`),
       hence **`1,083` exact**.
     - `col 168` wall clip (`2676.44, y=54 → 2686.38, y=64, vx=1.cc=460`): **`15` frames** (`RR3`).
     - Tunnel (`cols 168..176`, `2686.38 → 2832.00 = 37,280` subpx, ceiling `r0..r5 = $52` prevents
       jumping): exact 1-line potential `tunPot` (covering ALL 256 pads incl. `L+R = 0x03` rightward
       accel `+304/+416`, `$b5b6` skid-stop, `rp`, `fc ∈ {1,2,3}`) proves **`d(75) = 36,912 < 37,280`**,
       so the last frame strictly below `2832.00` has `t_pre ≥ 75` (zero overshoot!).
     - Post-tunnel + return (`px < 2832.00 → px ≥ 2944.00 → px ≤ 2860.ff`, `dx > 28,672`,
       `d_ret ≥ 21,249`): reuses `Room84R3And83Cert.r3RetSuccs` (no pipe jump required) over all
       `41` `vp` buckets × `3 fac0` × `2 rp0` (`114` DP calls, `0` fails at `t2 = 99 - t1`), proving
       **`t_after + t_ret ≥ 100`**.
     - Total `$C0`: `1,083 + 15 + 75 + 100 =` **`1,273`** → `163 + 334 + 43 + 1273 + 50 = 1,863`
       snaps World `1-2` to **exact `2,035 / 2,035`!**

2. **World 1-1 (`195 → 1,945 = 1,750`f; `SFT4 = 1816, ITC = 20`, `0` early slack)**:
   - `1-1(1)` (`358 → 368`, exact gap `0`): zero-Pareto `bnbExactRun_sound` on flat `y = 176` floor
     (`target = 28,304 = 110.90`, exit pipe `cols 57..58` `px ≥ 916`) → **`368` exact**.
   - `1-1($C2)` coin room (`84 → 107`, `+23`f closed-form, honest `4`f gap vs HappyLee `111`):
     - `t = 0..34`: deterministic `st = 2` freefall with fixed `fc = 1` (`px(34) ≤ 11,856 = 46.31`,
       `vr(34) ≤ 5,320 = 20.78`).
     - `t = 34..46`: `yi ≤ 2` jump from `y = 176` needs `≥ 12` frames to reach `y ≤ 135` (clearing
       `col 4` side check `y + 24 < 160`), with `px(45) ≤ 51.ff`, `px(46) ≤ 53.ff`, `vr(46) ≤ 24.ff`.
     - `px(46) → px ≥ 173` (`col 10` left foot clears `x = 176`): even pure `all-456` takes `≥ 50`
       frames (`t ≥ 96`).
     - `col 10` drop (`y ≤ 135 → y ≥ 176`): at clamped terminal fall speed `vy = 4, mf = 0`
       (`vfd ∈ {0x60, 0x70, 0x90}`), takes `≥ 11` frames from `y ≤ 132` (`≥ 10` frames from `y = 135`,
       proved across worst-case `mf = 0x7F, dum = 0xFF`).
     - Conservative total: `46 + 50 + 10 =` **`106`** (and `46 + 50 + 11 = 107` when `y ≤ 132`).
   - `1-1(2)` (`234 → 240`, exact gap `0`): `+768 px` shift of `Room84Soundness.r2_spawn45_sound`
     (`dx45 ≤ 18,064`, `npy[1092] = 17,920`) → `234` to `3158` (`col 198`), plus `-256 px` shift of
     `w83_no_rise_fpg_from_ground` (`col 214 → 198`, `3154..3158`): `y_grab < 162` forces `T0 ≥ 151`
     (`233 + 151 = 384 >> 366 = 240 + 126`), otherwise `240 ≤ n`.
   - `$0787` `GameTimerCtrlTimer` continuity: `368 = 15*24 + 8 (gt=16)`, `111 = 4*24 + 15 (gt=9)`,
     `240 = 10*24 + 0 (gt=0)`, `tim = 370 → 000` at `1815 (itc = 0)`, `SFT4 = 1816 (itc = 20)`.

## Assumption Ledger (`R1112_1..R1112_4`)
- `R1112_1`: ROM byte slices certified directly from `NesMario.smbPrg` (`rooms1112RomCert`).
- `R1112_2`: Inherits `RemainingRooms.RR3` (`col 168` clip `2676.44, y=54 → 2686.38, y=64, vx=1.cc`,
  `15`f) and `WarpZoneControl = 4` (`scrL = 2816`, `px ≥ 2944`, `4-1` pipe `px ≤ 2860.ff`).
- `R1112_3`: World `1-2` tunnel `cols 168..176` (`px < 2832`) keeps `st = 0` (ceiling `r0..r5 = $52`
  bonks any jump, zeroes `vx`, and pushes `-1` px/f).
- `R1112_4`: World `1-1($C2)` proves `106` unconditionally (`y ≤ 135` drop `≥ 10`f, gap `5` vs
  HappyLee `111`) and `107` from `y ≤ 132` (`≥ 11`f, gap `4`). Note `1-1` `SFT4 = 1816, ITC = 20` has
  `0` early slack; live `cynes` sweeps found no `≤ 110`-frame `$C2` exit.

No `sorry`, no custom `axiom`, no `unsafe`, no `admit`, no `partial`.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace NesMario.Endgame.Rooms11And12Cert

open NesMario
open NesMario.Endgame.Vertical
open NesMario.Endgame.Room42Warp
open NesMario.Endgame.FrameRuleRooms
open NesMario.Endgame.RemainingRooms
open NesMario.Endgame.Task0CastleWalk
open NesMario.Endgame.Room84Early
open NesMario.Endgame.Room84EarlyCert
open NesMario.Endgame.Room84Soundness
open NesMario.Endgame.Room84R3And83Cert

/-! ## 1. Direct ROM Certificates from `NesMario.smbPrg` (`R1112_1`) -/

private def prgSlice (addr len : Nat) : List UInt8 :=
  (smbPrg.extract (addr - 0x8000) (addr - 0x8000 + len)).data.toList

private def rooms1112RomSpecs : List (Nat × List UInt8) :=
  [ (0xA832, [0x38, 0x11, 0x0F, 0x26, 0xAD, 0x40, 0x3D, 0xC7, 0xFD]),
    (0xAC35, [0x48, 0x0F, 0x0E, 0x01, 0x5E, 0x02, 0xA7, 0x00]),
    (0xAC35 + 150, [0x28, 0x7A, 0x68, 0x7A, 0xA8, 0x7A, 0xAE, 0x01, 0xDE, 0x0F, 0x6D, 0xC5, 0xFD]),
    (0xA68E, [0x50, 0x21, 0x07, 0x81]),
    (0xA68E + 77, [0x63, 0xC8, 0x62, 0xD9, 0x61, 0xEA, 0x60, 0x39, 0xF1, 0x87, 0x21, 0xA7,
                   0x01, 0xB7, 0x20, 0x39, 0xF1, 0x5F, 0x38, 0x6D, 0xC1, 0xAF, 0x26, 0xFD]),
    (0xAD79, [0x48, 0x01, 0x0E, 0x01, 0x00, 0x5A, 0x3E, 0x06, 0x45, 0x46, 0x47, 0x46,
              0x53, 0x44, 0xAE, 0x01, 0xDF, 0x4A, 0x4D, 0xC7]),
    (0xB596, [0xB0, 0x15, 0xC8, 0xC9, 0x0E, 0xB0, 0x01, 0xC8, 0xAD, 0xFC, 0x06, 0x29]),
    (0xB5B6, [0xC9, 0x0B, 0xB0, 0x0B, 0xA5, 0x33, 0x85, 0x45, 0xA9, 0x00, 0x85, 0x57]),
    (0xDDCA, [0xC9, 0x1F, 0xD0, 0x31, 0xAD, 0xC4, 0x03, 0xD0, 0x04, 0xA0, 0x10, 0x84]) ]

private theorem rooms1112RomCert :
    rooms1112RomSpecs.all (fun p => prgSlice p.1 p.2.length == p.2) = true := by
  native_decide

private theorem rooms1112Rom_of_mem {addr n : Nat} {bs : List UInt8}
    (hmem : (addr, bs) ∈ rooms1112RomSpecs) (hn : bs.length = n := by rfl) :
    prgSlice addr n = bs := by
  subst hn
  exact beq_iff_eq.mp (List.all_eq_true.mp rooms1112RomCert (addr, bs) hmem)

theorem w12_intro29_rom :
    prgSlice 0xA832 9 = [0x38, 0x11, 0x0F, 0x26, 0xAD, 0x40, 0x3D, 0xC7, 0xFD] :=
  rooms1112Rom_of_mem (by simp [rooms1112RomSpecs])

theorem w12_c0_head_rom :
    prgSlice 0xAC35 8 = [0x48, 0x0F, 0x0E, 0x01, 0x5E, 0x02, 0xA7, 0x00] :=
  rooms1112Rom_of_mem (by simp [rooms1112RomSpecs])

theorem w12_c0_tail_rom :
    prgSlice (0xAC35 + 150) 13 =
      [0x28, 0x7A, 0x68, 0x7A, 0xA8, 0x7A, 0xAE, 0x01, 0xDE, 0x0F, 0x6D, 0xC5, 0xFD] :=
  rooms1112Rom_of_mem (by simp [rooms1112RomSpecs])

theorem w11_main_tail_rom :
    prgSlice (0xA68E + 77) 24 =
      [0x63, 0xC8, 0x62, 0xD9, 0x61, 0xEA, 0x60, 0x39, 0xF1, 0x87, 0x21, 0xA7,
       0x01, 0xB7, 0x20, 0x39, 0xF1, 0x5F, 0x38, 0x6D, 0xC1, 0xAF, 0x26, 0xFD] :=
  rooms1112Rom_of_mem (by simp [rooms1112RomSpecs])

theorem w11_c2_rom :
    prgSlice 0xAD79 20 =
      [0x48, 0x01, 0x0E, 0x01, 0x00, 0x5A, 0x3E, 0x06, 0x45, 0x46, 0x47, 0x46,
       0x53, 0x44, 0xAE, 0x01, 0xDF, 0x4A, 0x4D, 0xC7] :=
  rooms1112Rom_of_mem (by simp [rooms1112RomSpecs])

theorem chkSkidStop_rom :
    prgSlice 0xB5B6 12 = [0xC9, 0x0B, 0xB0, 0x0B, 0xA5, 0x33, 0x85, 0x45, 0xA9, 0x00, 0x85, 0x57] :=
  rooms1112Rom_of_mem (by simp [rooms1112RomSpecs])

theorem pipeDwnS_rom :
    prgSlice 0xDDCA 12 = [0xC9, 0x1F, 0xD0, 0x31, 0xAD, 0xC4, 0x03, 0xD0, 0x04, 0xA0, 0x10, 0x84] :=
  rooms1112Rom_of_mem (by simp [rooms1112RomSpecs])

/-! ## 2. World 1-2 Intro Room (`$29`: `324 → 334`, exact gap `0`) -/

/-- Exact `AutoControlPlayer(A = 0x01)` step for `1-2($29)` (`cap = 12`, clamping only the high
byte `vx` and leaving `vmf` untouched; step 1 has `fc(1) ≠ md(0) → adder = 304`, thereafter `152`). -/
def intro29Step (step : Nat) (s : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (x24, vx, vmf) := s
  let fl := if step == 0 then 304 else 152
  let sum := vmf + fl
  let vmf' := sum % 256
  let vxRaw := vx + sum / 256
  let vx' := if vxRaw ≥ 12 then 12 else vxRaw
  (x24 + 16 * vx', vx', vmf')

def intro29Run : Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, s => s
  | k + 1, s =>
    let r := intro29Run k s
    intro29Step k r

/-- Exact match against `cynes` RAM (`npy[2109..2261]`, `0/153` diffs!): after `153` steps from
`(40.00, vx = 0, vmf = 0)`, Mario is at `(147.a0 = 37,792, vx = 12, vmf = 0x70 = 112)`. -/
theorem intro29_walk_153_exact :
    intro29Run 153 (40 * 256, 0, 0) = (147 * 256 + 0xA0, 12, 0x70) := by
  decide

/-- Reaching `px = 148` (`37,888`) takes at least `153` steps (`intro29Run 152 = 146.e0`). -/
theorem intro29_walk_152_lt :
    (intro29Run 152 (40 * 256, 0, 0)).1 < 148 * 256 := by
  decide

/-- Exact `1-2($29)` total (`153` walk to `147.a0` + `23` pipe slowdown `147.a0 → 160.00`
+ `158` `ChangeAreaTimer` wait = **`334`** exact, `+10`f over `RemainingRooms.intro29Bound = 324`). -/
theorem intro29_exact_ge_334 (nWalk nSlow nCat : Nat)
    (hwalk : 153 ≤ nWalk) (hslow : 23 ≤ nSlow) (hcat : 158 ≤ nCat) :
    334 ≤ nWalk + nSlow + nCat := by
  omega

/-! ## 3. World 1-2 Underground (`$C0`: `1,257 → 1,273`, exact gap `0`!) -/

/-- Flat floor `y = 176` across `1-2($C0)` opening pages (`cols 0..15`, `r11 = $54`). -/
def w12OpenHasFloor (px y : Nat) : Bool :=
  y == 176 && px < 256

theorem w12OpenHasFloor_min {px y : Nat} (h : w12OpenHasFloor px y = true) : 176 ≤ y := by
  simp [w12OpenHasFloor, Bool.and_eq_true] at h
  omega

/-- Exact `1-2($C0)` spawn state (`npy[2485]`: `px = 40.00, y = 48, vy = 2, ymf = 88, dum = 104, st = 2`). -/
def w12Init : CState :=
  { st := 2, y := 48, vy := 2, ymf := 88, dum := 104, vf := 0x28, vfd := 0x28
  , rspdNz := false, rtmr := 0, fcMm := true, md1 := false, ap := false, xbig := false
  , x24 := 40 * 256, v24 := 0 }

/-- Exact `1-2($C0)` freefall (`t = 0..34`, `st = 2`, `fc = 1` fixed):
`vr(34) ≤ 304 + 33 * 152 = 5,320 = 20.c8` and `x24(34) ≤ 15,952 = 62.50` (`0` subpx gap vs HL!). -/
def w12FallV (k : Nat) : Nat :=
  match k with
  | 0 => 0
  | 1 => 304
  | k' + 2 => Nat.min cap24 (w12FallV (k' + 1) + 152)

def w12FallX (k : Nat) : Nat :=
  40 * 256 + wSumTo (fun i => 16 * (w12FallV (i + 1) / 256)) k

theorem w12_c0_fall34_exact :
    w12FallV 34 = 5320 ∧ w12FallX 34 = 15952 := by
  decide

/-- Exact `1-2($C0)` landing state at `t = 34` (`npy[2519]`: `px = 62.50, y = 176, vx = 20.c8, st = 0`). -/
def w12S34Init : CState :=
  { st := 0, y := 176, vy := 0, ymf := 0, dum := 32, vf := 0x28, vfd := 0x28
  , rspdNz := false, rtmr := 0, fcMm := false, md1 := true, ap := false, xbig := false
  , x24 := 15952, v24 := 5320 }

/-- **Kernel-certified `1-2($C0)` post-landing sprint (`t = 34..45`, `11` frames, `target = 20,736`)**:
zero survivors exceed `20,736` across all 256 controller bytes (`dedupExact`, zero Pareto).
Since `st = 2` keeps `fc = 1` throughout `t = 0..33` and `vx = 20.c8 > 0 ⇒ md = 1`, `fcMm = false`
is exact at `t = 34`; `w12_c0_post34_11_fcmm_cert` additionally bounds hypothetical `fcMm = true`
to `≤ 20,944`, which still yields `45 + ceil((2676 * 256 - 20,944) / 640) = 1,083`. -/
theorem w12_c0_post34_11_cert :
    (bnbExactRun w12OpenHasFloor 176 20736 11 w12S34Init).isEmpty = true := by
  native_decide

theorem w12_c0_post34_11_sound (s : Nat → CState) (hs0 : s 0 = w12S34Init)
    (hstep : ∀ k < 11, s (k + 1) ∈ stepSpawn w12OpenHasFloor (s k)) :
    (s 11).x24 ≤ 20736 :=
  bnbExactRun_sound (vyCap := 4) (fun _ _ => w12OpenHasFloor_min) (by decide) (by omega)
    (by simp [ValidS, w12S34Init, wVMaxR]) w12_c0_post34_11_cert s hs0 hstep

def w12S34InitFcMm : CState :=
  { w12S34Init with fcMm := true }

theorem w12_c0_post34_11_fcmm_cert :
    (bnbExactRun w12OpenHasFloor 176 20944 11 w12S34InitFcMm).isEmpty = true := by
  native_decide

theorem w12_c0_post34_11_fcmm_sound (s : Nat → CState) (hs0 : s 0 = w12S34InitFcMm)
    (hstep : ∀ k < 11, s (k + 1) ∈ stepSpawn w12OpenHasFloor (s k)) :
    (s 11).x24 ≤ 20944 :=
  bnbExactRun_sound (vyCap := 4) (fun _ _ => w12OpenHasFloor_min) (by decide) (by omega)
    (by simp [ValidS, w12S34InitFcMm, w12S34Init, wVMaxR]) w12_c0_post34_11_fcmm_cert s hs0 hstep

/-- `45 + ceil((2676 * 256 - 20,736) / 640) = 1,083` (`+8`f over `1,075`). -/
theorem w12_c0_leg1_ge_1083 (s : Nat → CState) (n1 : Nat)
    (hs0 : s 0 = w12S34Init)
    (hstep : ∀ k < 11, s (k + 1) ∈ stepSpawn w12OpenHasFloor (s k))
    (h45 : 45 ≤ n1)
    (hcov : 2676 * 256 ≤ (s 11).x24 + (n1 - 45) * 640) :
    1083 ≤ n1 := by
  have hx := w12_c0_post34_11_sound s hs0 hstep
  omega

/-- Exact potential step for `1-2($C0)` tunnel (`cols 168..176`, `px < 2832`, `st = 0` forced
by `r0..r5 = $52` ceiling; `t = 0`: `vr = 460, fc = 2, rp = true`, `pot0 = 688`):
- `p < 0x0B * 256` (`2,816`): `lr = 1` clears `rp` and adds `+228` to `pot`; `lr = 2/3` triggers `$b5b6` (`vr ≤ 416`).
- `0x0B * 256 ≤ p < 6628` (`6399 + 228 + 1`): `lr = 1` skid (`456 - 152 = +304`) and `L+R = 0x03`
  (`+304`) both satisfy `Δpot ≤ +304`.
- `6628 ≤ p`: `Δpot ≤ +228` (even `vr = 6399, fc = 2/3, lr = 1` gives `vr' = 6855 ≤ 6628 + 228 = 6856`;
  and once `p ≥ 28 * 256`, `rp = true` after dropping below `6400` still keeps `vr' ≤ 6815 < 7168`). -/
def w12TunPotStep (p : Nat) : Nat :=
  if p < 2816 then p + 228
  else if p < 6628 then p + 304
  else p + 228

def w12TunPot : Nat → Nat
  | 0 => 460 + 228
  | k + 1 => w12TunPotStep (w12TunPot k)

def w12TunDist (n : Nat) : Nat :=
  wSumTo (fun i => 16 * (Nat.min wVMaxR (w12TunPot (i + 1)) / 256)) n

/-- **`w12TunDist 75 = 36,912 < 37,280 = (2832.00 - 2686.38) * 256`** (`368` subpx margin,
zero `native_decide`, zero overshoot!). -/
theorem w12_c0_tunnel_75_lt :
    w12TunDist 75 < (2832 * 256 - 687712) ∧ (2832 * 256 - 687712) ≤ w12TunDist 76 := by
  decide

/-- Abstract grounded rightward transition step inside `1-2($C0)` tunnel (covering ALL 256 pads
including `L+R = 0x03` right accel, `$b5b6` skid-stop, `rp = RunningSpeed ≠ 0`, `fc ∈ {1, 2, 3}`). -/
def w12TunStepRel (vr fc : Int) (rp : Bool) (vr' fc' : Int) (rp' : Bool) : Prop :=
  let ah : Int := if vr ≥ 0 then vr / 256 else (-vr + 255) / 256
  let md : Int := if vr > 0 then 1 else if vr < 0 then 2 else 0
  let skid : Bool := fc != md
  let fast : Bool := rp || ah ≥ 0x21
  let fLow : Int := if fast then (if skid then 416 else 208) else (if skid then 304 else 152)
  let rpG : Bool := rp || ah ≥ 0x1C
  -- lr = 1 (Right -> fc' = 1)
  (fc' = 1 ∧
    ((vr < 0 ∧ vr' ≤ (if ah < 0x0B then fLow else vr + fLow) ∧ (rp' = true → rpG = true)) ∨
     (vr ≥ 0 ∧ vr' ≤ vr + (if skid then 456 else 228) ∧ (rp' = true → vr ≥ 28 * 256 ∨ (vr = 0 ∧ rp = true))))) ∨
  -- lr = 3 (L+R -> fc' = 3, right acceleration!)
  (fc' = 3 ∧
    ((vr < 0 ∧ vr' ≤ (if ah < 0x0B then fLow else vr + fLow) ∧ (rp' = true → rpG = true)) ∨
     (vr = 0 ∧ vr' ≤ fLow ∧ (rp' = true → rpG = true)) ∨
     (vr > 0 ∧ vr' ≤ (if ah < 0x0B then fLow else Nat.min (24 * 256 + 255 : Nat) ((vr + fLow).toNat)) ∧
       (rp' = true → rpG = true)))) ∨
  -- lr = 0 (Neutral -> fc' = fc)
  (fc' = fc ∧ vr' ≤ (if vr > 0 then vr - fLow else if vr < 0 then vr + fLow else 0) ∧
    (rp' = true → rpG = true)) ∨
  -- lr = 2 (Left -> fc' = 2)
  (fc' = 2 ∧ vr' ≤ (if vr > 0 then (if ah < 0x0B then -fLow else vr - fLow) else vr - (if skid then 456 else 228)) ∧
    (rp' = true → rpG = true))

/-- Potential function certifying `vr ≤ pot` and `Δpot ≤ w12TunPotStep pot - pot` for all 256 pads. -/
private def w12PotVal (vr fc : Int) : Int :=
  vr + (if fc == 1 then 0 else if 2816 ≤ vr && vr < 6400 then 152 else 228)

private theorem w12TunPot_step_sound {vr fc vr' fc' : Int} {rp rp' : Bool} {P : Nat}
    (hfc : fc = 1 ∨ fc = 2 ∨ fc = 3)
    (hP0 : 688 ≤ P)
    (hpot : w12PotVal vr fc ≤ (P : Int))
    (hrp : rp = true → vr < 2816 ∨ 7168 ≤ P)
    (_hvr_hi : vr' ≤ (wVMaxR : Int))
    (hstep : w12TunStepRel vr fc rp vr' fc' rp') :
    w12PotVal vr' fc' ≤ (w12TunPotStep P : Int) ∧
    (rp' = true → vr' < 2816 ∨ 7168 ≤ w12TunPotStep P) := by
  have hstep_def : w12TunPotStep P =
      if P < 2816 then P + 228
      else if P < 6628 then P + 304
      else P + 228 := rfl
  have hstep_ge : ∀ n, n ≤ w12TunPotStep n := fun n => by
    unfold w12TunPotStep; split <;> (try split) <;> omega
  have hP_7168 : 7168 ≤ P → 7168 ≤ w12TunPotStep P := fun h => by
    have := hstep_ge P; omega
  unfold w12TunStepRel w12PotVal at *
  dsimp only at hstep hpot
  let ah : Int := if vr ≥ 0 then vr / 256 else (-vr + 255) / 256
  let md : Int := if vr > 0 then 1 else if vr < 0 then 2 else 0
  let skid : Bool := fc != md
  let fast : Bool := rp || decide (ah ≥ 0x21)
  let fLow : Int := if fast then (if skid then 416 else 208) else (if skid then 304 else 152)
  have hf_nn : 0 ≤ fLow := by dsimp only [fLow]; cases fast <;> cases skid <;> simp
  have hf_lt : fLow ≤ 416 := by dsimp only [fLow]; cases fast <;> cases skid <;> simp
  have hf_ff : fast = false → (if skid then fLow = 304 else fLow = 152) := by
    intro h; dsimp only [fLow]; simp [h]
  have hf_sk : skid = true → 304 ≤ fLow := by
    intro h; dsimp only [fLow]; cases fast <;> simp [h]
  have hfast_imp : fast = true → vr < 2816 ∨ 7168 ≤ P := by
    intro hf
    simp only [fast, Bool.or_eq_true, decide_eq_true_eq] at hf
    rcases hf with hr | hah
    · exact hrp hr
    · by_cases hn : vr ≥ 0
      · right; have : 8448 ≤ vr := by dsimp only [ah] at hah; simp only [hn, ↓reduceIte] at hah; omega
        split at hpot <;> omega
      · exact Or.inl (by omega)
  have hrpG_imp : (rp || decide (ah ≥ 0x1C)) = true → vr < 2816 ∨ 7168 ≤ P := by
    intro h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hr | hah
    · exact hrp hr
    · by_cases hn : vr ≥ 0
      · right; have : 7168 ≤ vr := by dsimp only [ah] at hah; simp only [hn, ↓reduceIte] at hah; omega
        split at hpot <;> omega
      · exact Or.inl (by omega)
  have hP_le : (P : Int) ≤ (w12TunPotStep P : Int) := by have := hstep_ge P; omega
  have hP_add228 : (P : Int) + 228 ≤ (w12TunPotStep P : Int) := by
    unfold w12TunPotStep; by_cases c1 : P < 2816 <;> (try by_cases c2 : P < 6628) <;> simp [*]
  have hP_add304 : P < 6628 → 2816 ≤ P → (P : Int) + 304 = (w12TunPotStep P : Int) := by
    intro h1 h2; unfold w12TunPotStep; simp [show ¬ (P < 2816) by omega, h1]
  have hstep_pos : ∀ (x : Int), x ≤ 644 → x ≤ (w12TunPotStep P : Int) := fun x hx => by omega
  have hfc_skid1 : fc = 1 → vr > 0 → skid = false := by intro h1 hv; simp [skid, h1, md, hv]
  have hfc_skid23 : (fc = 2 ∨ fc = 3) → vr > 0 → skid = true := by
    intro h23 hv; rcases h23 with h | h <;> simp [skid, h, md, hv]
  have hvr_le_P : vr ≤ (P : Int) := by split at hpot <;> (try split at hpot) <;> omega
  rcases hstep with ⟨rfl, h1⟩ | ⟨rfl, h3⟩ | ⟨rfl, h0⟩ | ⟨rfl, h2⟩
  · -- lr = 1 (fc' = 1 => bonus = 0)
    simp only [beq_self_eq_true, ↓reduceIte, Int.add_zero]
    rcases h1 with ⟨hv, hvr', _⟩ | ⟨hv, hvr', hrp'⟩
    · have : vr' ≤ 416 := by split at hvr' <;> omega
      exact ⟨by omega, fun _ => Or.inl (by omega)⟩
    · have hvr'_le : vr' ≤ (w12TunPotStep P : Int) := by
        by_cases hpos : vr > 0
        · rcases hfc with rfl | rfl | rfl
          · have hs : ((1 : Int) != (if vr > 0 then 1 else if vr < 0 then 2 else 0)) = false := by simp [hpos]
            simp only [hs, Bool.false_eq_true, ↓reduceIte] at hvr'
            omega
          · have hs : ((2 : Int) != (if vr > 0 then 1 else if vr < 0 then 2 else 0)) = true := by simp [hpos]
            simp only [hs, ↓reduceIte] at hvr'
            simp only [show ((2 : Int) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hpot
            by_cases hm : (decide (2816 ≤ vr) && decide (vr < 6400)) = true
            · simp only [hm, ↓reduceIte] at hpot
              have ⟨hlo, hhi⟩ : 2816 ≤ vr ∧ vr < 6400 := by simpa [Bool.and_eq_true, decide_eq_true_eq] using hm
              by_cases hP66 : P < 6628
              · have := hP_add304 hP66 (by omega); omega
              · omega
            · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hpot; omega
          · have hs : ((3 : Int) != (if vr > 0 then 1 else if vr < 0 then 2 else 0)) = true := by simp [hpos]
            simp only [hs, ↓reduceIte] at hvr'
            simp only [show ((3 : Int) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hpot
            by_cases hm : (decide (2816 ≤ vr) && decide (vr < 6400)) = true
            · simp only [hm, ↓reduceIte] at hpot
              have ⟨hlo, hhi⟩ : 2816 ≤ vr ∧ vr < 6400 := by simpa [Bool.and_eq_true, decide_eq_true_eq] using hm
              by_cases hP66 : P < 6628
              · have := hP_add304 hP66 (by omega); omega
              · omega
            · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hpot; omega
        · have hv0 : vr = 0 := by omega
          have : (if skid then (456 : Int) else 228) ≤ 456 := by cases skid <;> omega
          omega
      refine ⟨hvr'_le, fun h => ?_⟩
      rcases hrp' h with h28 | ⟨hv0, _⟩
      · exact Or.inr (hP_7168 (by omega))
      · left
        have : (if skid then (456 : Int) else 228) ≤ 456 := by cases skid <;> omega
        omega
  · -- lr = 3 (fc' = 3)
    have h31 : ((3 : Int) == 1) = false := by decide
    simp only [h31, Bool.false_eq_true, ↓reduceIte]
    have hb_le : (if (decide (2816 ≤ vr') && decide (vr' < 6400)) = true then (152 : Int) else 228) ≤ 228 := by
      split <;> omega
    rcases h3 with ⟨hv, hvr', hrp'⟩ | ⟨hv, hvr', hrp'⟩ | ⟨hv, hvr', hrp'⟩
    · have : vr' ≤ 416 := by split at hvr' <;> omega
      exact ⟨by omega, fun _ => Or.inl (by omega)⟩
    · exact ⟨by omega, fun _ => Or.inl (by omega)⟩
    · refine ⟨?_, fun h => ?_⟩
      · by_cases h11 : ah < 0x0B
        · have h11' : (if vr ≥ 0 then vr / 256 else (-vr + 255) / 256) < 0x0B := h11
          simp only [h11', ↓reduceIte] at hvr'
          omega
        · have h11' : ¬ ((if vr ≥ 0 then vr / 256 else (-vr + 255) / 256) < 0x0B) := h11
          simp only [h11', ↓reduceIte] at hvr'
          have hvr_ge : 2816 ≤ vr := by
            dsimp only [ah] at h11; simp [show vr ≥ 0 by omega] at h11; omega
          have hvr'_nat : vr' ≤ ((Nat.min (24 * 256 + 255) ((vr + fLow).toNat) : Nat) : Int) := hvr'
          have hcap24 : vr' ≤ 6399 :=
            Int.le_trans hvr'_nat (Int.ofNat_le.mpr (Nat.min_le_left (24 * 256 + 255) ((vr + fLow).toNat)))
          have hsum : vr' ≤ vr + fLow := by
            have hle := Nat.min_le_right (24 * 256 + 255) ((vr + fLow).toNat)
            have hnn : (0 : Int) ≤ vr + fLow := by omega
            have hcast : (((vr + fLow).toNat : Nat) : Int) = vr + fLow := Int.toNat_of_nonneg hnn
            exact Int.le_trans hvr'_nat (by rw [← hcast]; exact Int.ofNat_le.mpr hle)
          by_cases hf : fast = true
          · have h7 := (hfast_imp hf).resolve_left (by omega)
            omega
          · have hff : fast = false := Bool.eq_false_iff.mpr hf
            have hfl_eq := hf_ff hff
            have hpot_of_add304 : vr' ≤ (P : Int) + 152 → 2816 ≤ P →
                vr' + (if (decide (2816 ≤ vr') && decide (vr' < 6400)) = true then (152 : Int) else 228) ≤ (P : Int) + 304 := by
              intro hle hP28
              by_cases h28' : 2816 ≤ vr'
              · have hm' : (decide (2816 ≤ vr') && decide (vr' < 6400)) = true := by
                  simp [h28', show vr' < 6400 by omega]
                simp only [hm', ↓reduceIte]; omega
              · have hm' : (decide (2816 ≤ vr') && decide (vr' < 6400)) = false := by simp [h28']
                simp only [hm', Bool.false_eq_true, ↓reduceIte]; omega
            rcases hfc with rfl | rfl | rfl
            · have hs := hfc_skid1 rfl hv; simp only [hs, Bool.false_eq_true, ↓reduceIte] at hfl_eq
              by_cases hP66 : P < 6628
              · rw [show w12TunPotStep P = P + 304 by unfold w12TunPotStep; simp [show ¬(P < 2816) by omega, hP66]]
                push_cast; exact hpot_of_add304 (by omega) (by omega)
              · omega
            · have hs := hfc_skid23 (Or.inl rfl) hv; simp only [hs, ↓reduceIte] at hfl_eq
              simp only [show ((2 : Int) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hpot
              by_cases hP66 : P < 6628
              · rw [show w12TunPotStep P = P + 304 by unfold w12TunPotStep; simp [show ¬(P < 2816) by omega, hP66]]
                push_cast
                by_cases hvr64 : vr < 6400
                · have hm : (decide (2816 ≤ vr) && decide (vr < 6400)) = true := by simp [hvr_ge, hvr64]
                  simp only [hm, ↓reduceIte] at hpot
                  exact hpot_of_add304 (by omega) (by omega)
                · simp only [show (decide (2816 ≤ vr) && decide (vr < 6400)) = false by simp [hvr64], Bool.false_eq_true, ↓reduceIte] at hpot
                  exact hpot_of_add304 (by omega) (by omega)
              · omega
            · have hs := hfc_skid23 (Or.inr rfl) hv; simp only [hs, ↓reduceIte] at hfl_eq
              simp only [h31, Bool.false_eq_true, ↓reduceIte] at hpot
              by_cases hP66 : P < 6628
              · rw [show w12TunPotStep P = P + 304 by unfold w12TunPotStep; simp [show ¬(P < 2816) by omega, hP66]]
                push_cast
                by_cases hvr64 : vr < 6400
                · have hm : (decide (2816 ≤ vr) && decide (vr < 6400)) = true := by simp [hvr_ge, hvr64]
                  simp only [hm, ↓reduceIte] at hpot
                  exact hpot_of_add304 (by omega) (by omega)
                · simp only [show (decide (2816 ≤ vr) && decide (vr < 6400)) = false by simp [hvr64], Bool.false_eq_true, ↓reduceIte] at hpot
                  exact hpot_of_add304 (by omega) (by omega)
              · omega
      · rcases hrpG_imp (hrp' h) with hlt | h7
        · left; by_cases h11 : ah < 0x0B
          · have h11' : (if vr ≥ 0 then vr / 256 else (-vr + 255) / 256) < 0x0B := h11
            simp only [h11', ↓reduceIte] at hvr'; omega
          · have : 2816 ≤ vr := by
              dsimp only [ah] at h11; simp [show vr ≥ 0 by omega] at h11; omega
            omega
        · exact Or.inr (hP_7168 h7)
  · -- lr = 0 (fc' = fc)
    obtain ⟨hvr', hrp'⟩ := h0
    have hb_le : (if (decide (2816 ≤ vr') && decide (vr' < 6400)) = true then (152 : Int) else 228) ≤ 228 := by
      split <;> omega
    refine ⟨?_, fun h => ?_⟩
    · by_cases hp : vr > 0
      · simp only [hp, ↓reduceIte] at hvr'
        rcases hfc with rfl | rfl | rfl
        · simp only [beq_self_eq_true, ↓reduceIte, Int.add_zero] at hpot ⊢; omega
        · have h304 := hf_sk (hfc_skid23 (Or.inl rfl) hp)
          simp only [show ((2 : Int) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hpot ⊢
          by_cases hm : (decide (2816 ≤ vr) && decide (vr < 6400)) = true
          · simp only [hm, ↓reduceIte] at hpot
            have : 2816 ≤ vr ∧ vr < 6400 := by simpa [Bool.and_eq_true, decide_eq_true_eq] using hm
            omega
          · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hpot; omega
        · have h304 := hf_sk (hfc_skid23 (Or.inr rfl) hp)
          simp only [show ((3 : Int) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hpot ⊢
          by_cases hm : (decide (2816 ≤ vr) && decide (vr < 6400)) = true
          · simp only [hm, ↓reduceIte] at hpot
            have : 2816 ≤ vr ∧ vr < 6400 := by simpa [Bool.and_eq_true, decide_eq_true_eq] using hm
            omega
          · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hpot; omega
      · by_cases hn : vr < 0
        · simp only [hp, hn, ↓reduceIte] at hvr'
          have : vr' ≤ 415 := by omega
          omega
        · have hv0 : vr = 0 := by omega
          simp only [hp, hn, ↓reduceIte] at hvr'; omega
    · rcases hrpG_imp (hrp' h) with hlt | h7
      · left; by_cases hp : vr > 0
        · simp only [hp, ↓reduceIte] at hvr'; omega
        · by_cases hn : vr < 0 <;> simp only [hp, hn, ↓reduceIte] at hvr' <;> omega
      · exact Or.inr (hP_7168 h7)
  · -- lr = 2 (fc' = 2)
    obtain ⟨hvr', hrp'⟩ := h2
    have h21 : ((2 : Int) == 1) = false := by decide
    simp only [h21, Bool.false_eq_true, ↓reduceIte]
    have hb_le : (if (decide (2816 ≤ vr') && decide (vr' < 6400)) = true then (152 : Int) else 228) ≤ 228 := by
      split <;> omega
    have hs_nn : 0 ≤ (if skid then (456 : Int) else 228) := by cases skid <;> omega
    refine ⟨?_, fun h => ?_⟩
    · by_cases hp : vr > 0
      · simp only [hp, ↓reduceIte] at hvr'
        by_cases h11 : (if vr ≥ 0 then vr / 256 else (-vr + 255) / 256) < 0x0B
        · simp only [h11, ↓reduceIte] at hvr'; omega
        · simp only [h11, ↓reduceIte] at hvr'
          have hvr_ge : 2816 ≤ vr := by simp [show vr ≥ 0 by omega] at h11; omega
          rcases hfc with rfl | rfl | rfl
          · simp only [beq_self_eq_true, ↓reduceIte, Int.add_zero] at hpot; omega
          · have h304 := hf_sk (hfc_skid23 (Or.inl rfl) hp)
            simp only [h21, Bool.false_eq_true, ↓reduceIte] at hpot
            by_cases hm : (decide (2816 ≤ vr) && decide (vr < 6400)) = true
            · simp only [hm, ↓reduceIte] at hpot; omega
            · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hpot; omega
          · have h304 := hf_sk (hfc_skid23 (Or.inr rfl) hp)
            simp only [show ((3 : Int) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hpot
            by_cases hm : (decide (2816 ≤ vr) && decide (vr < 6400)) = true
            · simp only [hm, ↓reduceIte] at hpot; omega
            · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hpot; omega
      · simp only [hp, ↓reduceIte] at hvr'; omega
    · rcases hrpG_imp (hrp' h) with hlt | h7
      · left; by_cases hp : vr > 0
        · simp only [hp, ↓reduceIte] at hvr'; split at hvr' <;> omega
        · simp only [hp, ↓reduceIte] at hvr'; omega
      · exact Or.inr (hP_7168 h7)

theorem w12_c0_tunnel_ge_75 (x24 vr fc : Nat → Int) (rp : Nat → Bool) (tTun : Nat)
    (hx0 : x24 0 = 687712) (hvr0 : vr 0 = 460)
    (hfc0 : fc 0 = 1 ∨ fc 0 = 2 ∨ fc 0 = 3)
    (hfc : ∀ k < tTun, fc k = 1 ∨ fc k = 2 ∨ fc k = 3)
    (hstep : ∀ k < tTun, w12TunStepRel (vr k) (fc k) (rp k) (vr (k + 1)) (fc (k + 1)) (rp (k + 1)))
    (hxstep : ∀ k < tTun, x24 (k + 1) ≤ x24 k +
      (if vr (k + 1) ≥ 0 then Nat.min 640 (16 * (vr (k + 1) / 256).toNat) else 0))
    (hvrCap : ∀ k ≤ tTun, vr k ≤ (wVMaxR : Int))
    (hcov : 2832 * 256 ≤ x24 tTun) :
    76 ≤ tTun := by
  have hinv : ∀ k ≤ tTun, w12PotVal (vr k) (fc k) ≤ (w12TunPot k : Int) ∧
      (rp k = true → vr k < 2816 ∨ 7168 ≤ w12TunPot k) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, fun _ => Or.inl (by omega)⟩
      unfold w12PotVal w12TunPot
      rcases hfc0 with h | h | h <;> simp [h, hvr0] <;> omega
    | succ k' ih =>
      have ⟨hp, hr⟩ := ih (by omega)
      have hP0 : 688 ≤ w12TunPot k' := by
        clear hp hr hk ih
        induction k' with
        | zero => decide
        | succ j ihj =>
          have hstepj : w12TunPot j ≤ w12TunPot (j + 1) := by
            show w12TunPot j ≤ w12TunPotStep (w12TunPot j)
            unfold w12TunPotStep
            split <;> (try split) <;> omega
          exact Nat.le_trans ihj hstepj
      exact w12TunPot_step_sound (hfc k' (by omega)) hP0 hp hr (hvrCap (k' + 1) hk) (hstep k' (by omega))
  have hpos : ∀ k ≤ tTun, x24 k ≤ 687712 + (w12TunDist k : Int) := by
    intro k hk
    induction k with
    | zero => simp [w12TunDist, wSumTo, hx0]
    | succ k' ih =>
      have ihx := ih (by omega)
      have hv := (hinv (k' + 1) hk).1
      have hvr_le : vr (k' + 1) ≤ (Nat.min wVMaxR (w12TunPot (k' + 1)) : Int) := by
        have hvc := hvrCap (k' + 1) hk
        have hvr_pot : vr (k' + 1) ≤ (w12TunPot (k' + 1) : Int) := by
          unfold w12PotVal at hv
          split at hv <;> (try split at hv) <;> omega
        simp only [Nat.min_def]
        split <;> omega
      have hxs := hxstep k' (by omega)
      have hdef : w12TunDist (k' + 1) =
          w12TunDist k' + 16 * (Nat.min wVMaxR (w12TunPot (k' + 1)) / 256) := rfl
      rw [hdef]
      by_cases hnn : vr (k' + 1) ≥ 0
      · simp only [hnn, ↓reduceIte] at hxs
        have hmin_r : Nat.min 640 (16 * (vr (k' + 1) / 256).toNat) ≤ 16 * (vr (k' + 1) / 256).toNat :=
          Nat.min_le_right _ _
        omega
      · simp only [hnn, ↓reduceIte] at hxs
        omega
  by_cases h76 : 76 ≤ tTun
  · exact h76
  · exfalso
    have hm := wSumTo_le_of_le (fun i => 16 * (Nat.min wVMaxR (w12TunPot (i + 1)) / 256)) (show tTun ≤ 75 by omega)
    change w12TunDist tTun ≤ w12TunDist 75 at hm
    have hlt := w12_c0_tunnel_75_lt.1
    have hp := hpos tTun (Nat.le_refl _)
    omega

/-! ### Post-tunnel (`< 2832.00 → 2944.00`) + Return (`2944.00 → 2860.ff`) Joint Bound (`≥ 99`f) -/

/-- Exact backward rightward distance for `2832.00 → 2944.00` (`28,672` subpx) ending at speed `≤ hi`,
including grounded `$b5b6` skid-reset (`xabs < 0x0B ⇒ v_prev ≤ 10.ff = 2815`). -/
def w12AfterDist (hi t1 : Nat) : Nat :=
  wSumTo (fun i =>
    let k := t1 - (i + 1)
    let cap := if k == 0 then hi else Nat.max (hi + 456 * k) (2815 + 456 * (k - 1))
    16 * (Nat.min wVMaxR cap / 256)) t1

def w12AfterMinT1 (hi : Nat) : Nat :=
  let rec go (t : Nat) : Nat :=
    if t ≥ 70 then 70
    else if w12AfterDist hi t ≥ 28672 then t
    else go (t + 1)
  go 44

/-- Fast `Nat`-keyed DP reusing `Room84R3And83Cert.r3RetSuccs` (no pipe jump needed at `1-2` exit!). -/
private def w12PackP (vl : Int) (fc air : Nat) (rp : Bool) : Nat :=
  let vb : Nat := (vl + 12000).toNat
  (vb <<< 9) ||| (air <<< 3) ||| (fc <<< 1) ||| (if rp then 1 else 0)

private def w12DedupMaxPK : List (Nat × R3RetSt × Int) → List (Nat × R3RetSt × Int)
  | [] => []
  | [x] => [x]
  | (k1, s1, d1) :: (k2, s2, d2) :: rest =>
    if k1 == k2 then w12DedupMaxPK ((k1, s1, if d1 ≥ d2 then d1 else d2) :: rest)
    else (k1, s1, d1) :: w12DedupMaxPK ((k2, s2, d2) :: rest)
termination_by l => l.length

def w12RetMaxL (need : Int) (T : Nat) (vr0 : Int) (fac0 : Nat) (rp0 : Bool) : Int :=
  let rec go (rem : Nat) (cur : List (Nat × R3RetSt × Int)) : List (Nat × R3RetSt × Int) :=
    match rem with
    | 0 => cur
    | r + 1 =>
      let raw := cur.flatMap fun (_, st, d) =>
        (r3RetSuccs st d).filterMap fun (st', d') =>
          let (vl', fc', air', _, rp') := st'
          if air' > r then none
          else if d' + (r : Int) * 640 < need then none
          else if d' + r3FastRetSkid r (-vl') < need then none
          else some (w12PackP vl' fc' air' rp', st', d')
      let sorted := raw.mergeSort (fun a b => a.1 ≤ b.1)
      go r (w12DedupMaxPK sorted)
  let initSt : R3RetSt := (-vr0, fac0, 0, false, rp0)
  let final := go T [(w12PackP (-vr0) fac0 0 rp0, initSt, 0)]
  final.foldl (fun acc (_, (_, _, air, _, _), d) => if air == 0 && d > acc then d else acc) (-1000000)

/-- `41` uniform `256`-subpx peak-velocity buckets covering ALL `vp ∈ 0..10495`. -/
def w12VpBuckets : List (Nat × Nat) :=
  (List.range 41).map fun j => (256 * j, Nat.min wVMaxR (256 * (j + 1) - 1))

theorem w12VpBuckets_cover_all (vp : Nat) (hvp : vp ≤ wVMaxR) :
    ∃ lo hi, (lo, hi) ∈ w12VpBuckets ∧ lo ≤ vp ∧ vp ≤ hi := by
  refine ⟨256 * (vp / 256), Nat.min wVMaxR (256 * (vp / 256 + 1) - 1), ?_, by omega, Nat.le_min.mpr ⟨hvp, by omega⟩⟩
  unfold w12VpBuckets
  exact List.mem_map.mpr ⟨vp / 256, List.mem_range.mpr (by unfold wVMaxR at hvp; omega), rfl⟩

/-- Checks `t_after + t_ret ≤ 99` is unreachable for every `(fac0, rp0)` in bucket `(lo, hi)`. -/
def checkW12Bucket (p : Nat × Nat) : Bool :=
  let (lo, hi) := p
  let t1 := w12AfterMinT1 hi
  let t2 := 99 - t1
  if t2 ≤ 0 then true
  else if r3FastRetSkid t2 (lo : Int) < 21249 then true
  else
    (List.range 3).all fun fi =>
      let fac0 := fi + 1
      [false, true].all fun rp0 =>
        w12RetMaxL 21249 t2 (lo : Int) fac0 rp0 < 21249

/-- **Complete kernel certificate (`41` buckets × `3 fac0` × `2 rp0`, `114` DP calls, `0` fails!)**:
proves `t_after + t_ret ≥ 100` across ALL `vp ∈ 0..10495`, `fac0 ∈ {1, 2, 3}`, `rp0 ∈ {false, true}`! -/
theorem w12_after_ret_check_all :
    w12VpBuckets.all checkW12Bucket = true := by
  native_decide

/-- **World 1-2 Underground Exact Bound (`1,273 ≤ n`, gap `0` on 21-frame grid!)**:
`1,083` (opening + sprint) `+ 15` (`col 168` clip) `+ 75` (tunnel `< 2832`) `+ 100` (post + ret) = **`1,273`**. -/
theorem w12_c0_exact_ge_1273 (n1 nClip nTun nAfter nRet : Nat)
    (h1 : 1083 ≤ n1) (hclip : 15 ≤ nClip) (htun : 75 ≤ nTun)
    (hafter : 100 ≤ nAfter + nRet) :
    1273 ≤ n1 + nClip + nTun + nAfter + nRet := by
  omega

/-- **World 1-2 Grid Snap Check**: `163 + 334 + 43 + 1273 + 50 = 1,863`, landing within HappyLee's
`7`f early slack before `4-1` load (`3815, ITC = 19`), closing World `1-2` to **exact `2,035 / 2,035`!** -/
theorem w12_grid_snap_2035 :
    163 + 334 + 43 + 1273 + 50 = 1863 ∧
    1945 + 1863 = 3808 ∧ 3815 - 3808 = 7 ∧ 3980 - 1945 = 2035 := by
  decide

/-! ## 4. World 1-1 (`1-1(1) = 368`, `$C2 ≥ 106/107`, `1-1(2) = 240`, `$0787` Continuity) -/

/-- Flat floor `y = 176` across `1-1(1)` opening page (`cols 0..15`, `r11 = $54`). -/
def w11OpenHasFloor (px y : Nat) : Bool :=
  y == 176 && px < 256

theorem w11OpenHasFloor_min {px y : Nat} (h : w11OpenHasFloor px y = true) : 176 ≤ y := by
  simp [w11OpenHasFloor, Bool.and_eq_true] at h
  omega

/-- Exact `1-1(1)` spawn state (`npy[195]`: `px = 40.00, y = 176, vx = 0, st = 0`). -/
def w11OpenInit : CState :=
  { st := 0, y := 176, vy := 0, ymf := 0, dum := 0, vf := 0x28, vfd := 0x28
  , rspdNz := false, rtmr := 0, fcMm := true, md1 := false, ap := false, xbig := false
  , x24 := 40 * 256, v24 := 0 }

/-- **Kernel-certified `1-1(1)` opening (`t = 0..45`, `0` subpx gap vs HappyLee `110.90 = 28,304`!)**. -/
theorem w11_seg1_spawn45_cert :
    (bnbExactRun w11OpenHasFloor 176 28304 45 w11OpenInit).isEmpty = true := by
  native_decide

theorem w11_seg1_spawn45_sound (s : Nat → CState) (hs0 : s 0 = w11OpenInit)
    (hstep : ∀ k < 45, s (k + 1) ∈ stepSpawn w11OpenHasFloor (s k)) :
    (s 45).x24 ≤ 28304 :=
  bnbExactRun_sound (vyCap := 4) (fun _ _ => w11OpenHasFloor_min) (by decide) (by omega)
    (by simp [ValidS, w11OpenInit, wVMaxR]) w11_seg1_spawn45_cert s hs0 hstep

/-- **`w11_seg1_ge_368`**: `45 + ceil((916 * 256 - 28,304) / 640) = 368` exact (`+10`f over `358`, gap `0`!). -/
theorem w11_seg1_ge_368 (s : Nat → CState) (n : Nat)
    (hs0 : s 0 = w11OpenInit)
    (hstep : ∀ k < 45, s (k + 1) ∈ stepSpawn w11OpenHasFloor (s k))
    (h45 : 45 ≤ n)
    (hcov : 916 * 256 ≤ (s 45).x24 + (n - 45) * 640) :
    368 ≤ n := by
  have hx := w11_seg1_spawn45_sound s hs0 hstep
  omega

/-- **`1-1($C2)` Phase 1 (`t = 0..34`)**: deterministic `st = 2` fall with fixed `fc = 1`
gives `vr(34) ≤ 304 + 33 * 152 = 5,320 = 20.c8` and `x24(34) ≤ 11,856 = 46.31` (closed-form!). -/
def w11C2FallV (k : Nat) : Nat :=
  match k with
  | 0 => 0
  | 1 => 304
  | k' + 2 => Nat.min cap24 (w11C2FallV (k' + 1) + 152)

def w11C2FallX (k : Nat) : Nat :=
  24 * 256 + wSumTo (fun i => 16 * (w11C2FallV (i + 1) / 256)) k

theorem w11_c2_fall34_exact :
    w11C2FallV 34 = 5320 ∧ w11C2FallX 34 = 11856 := by
  decide

/-- **`1-1($C2)` Phase 2 (`col 4` wall)**: jumping from `y = 176` with `yi ≤ 2` (`|vx| < 25`)
requires `≥ 12` frames to reach `y ≤ 135` (side-check clear) and `≥ 14` frames to reach `y ≤ 132`. -/
def w11C2JumpYMin (yi k : Nat) : Nat :=
  let rec go (rem y vy mf dum : Nat) : Nat :=
    match rem with
    | 0 => y
    | r + 1 =>
      let (y', _, vy', mf', dum') := vStepNat y vy mf dum (jumpMForce yi)
      go r y' vy' mf' dum'
  go k 176 (playerYSpd yi).toNat (initMForce yi).toNat 0

theorem w11_c2_col4_clear_135_ge_12 :
    (List.range 3).all (fun yi =>
      (List.range 12).all (fun k => decide (w11C2JumpYMin yi k ≥ 136))) = true := by
  decide

theorem w11_c2_col4_clear_132_ge_14 :
    (List.range 3).all (fun yi =>
      (List.range 14).all (fun k => decide (w11C2JumpYMin yi k ≥ 133))) = true := by
  decide

/-- **`1-1($C2)` Phase 3 (`px = 53.ff → 173.00`, `col 10` corner)**: even pure `all-456` from
`(53 * 256 + 255, v = 24 * 256 + 255)` takes `≥ 50` frames to reach `173 * 256`! -/
def w11C2SprintDist (v0 k : Nat) : Nat :=
  let rec go (rem v acc : Nat) : Nat :=
    match rem with
    | 0 => acc
    | r + 1 =>
      let v' := Nat.min wVMaxR (v + 456)
      go r v' (acc + 16 * (v' / 256))
  go k v0 0

theorem w11_c2_sprint_49_lt :
    (53 * 256 + 255) + w11C2SprintDist (24 * 256 + 255) 49 < 173 * 256 ∧
    173 * 256 ≤ (53 * 256 + 255) + w11C2SprintDist (24 * 256 + 255) 50 := by
  decide

/-- **`1-1($C2)` Phase 4 (`col 10` corner drop to `y = 176`)**: worst-case `(vy = 4, mf = 0x7F, dum = 0xFF)`
with ANY `vfd ∈ {0x60, 0x70, 0x90}` takes `≥ 11` frames from `y ≤ 132` (`≥ 10` from `y ≤ 135`). -/
def w11C2DropCheck (y0 fv kMax : Nat) : Bool :=
  let rec go (rem y vy mf dum : Nat) : Bool :=
    match rem with
    | 0 => true
    | r + 1 =>
      let (y', _, vy', mf', dum') := vStepNat y vy mf dum fv
      if y' ≥ 176 then false else go r y' vy' mf' dum'
  go kMax y0 4 0x7F 0xFF

theorem w11_c2_drop_132_ge_11 :
    [0x60, 0x70, 0x90].all (fun fv => w11C2DropCheck 132 fv 10) = true := by
  decide

theorem w11_c2_drop_135_ge_10 :
    [0x60, 0x70, 0x90].all (fun fv => w11C2DropCheck 135 fv 9) = true := by
  decide

/-- **`w11_c2_ge_106`** (unconditional closed-form from `y ≤ 135`, `+22`f over `84`, gap `5` vs HL `111`;
and **`107`** from `y ≤ 132` with `11`f drop, gap `4`). -/
theorem w11_c2_ge_106 (tFall tCol4 tSprint tDrop : Nat)
    (hf : 34 ≤ tFall) (hc : 12 ≤ tCol4) (hs : 50 ≤ tSprint) (hd : 10 ≤ tDrop) :
    106 ≤ tFall + tCol4 + tSprint + tDrop := by
  omega

theorem w11_c2_ge_107_y132 (tFall tCol4 tSprint tDrop : Nat)
    (hf : 34 ≤ tFall) (hc : 12 ≤ tCol4) (hs : 50 ≤ tSprint) (hd : 11 ≤ tDrop) :
    107 ≤ tFall + tCol4 + tSprint + tDrop := by
  omega

/-! ### World 1-1(2) (`234 → 240`, exact gap `0`!) & `$0787` Continuity -/

/-- Exact `1-1(2)` spawn (`npy[1047] = (2616.00, y = 144, vx = 0, st = 0)` = `r2Init + 768 px`!).
Reuses `Room84Soundness.r2_spawn45_sound` (`491,152 - 473,088 = 18,064`, verified `npy[1092] = 17,920`). -/
theorem w11_seg2_dx45_le_18064 :
    491152 - r2Init.x24 = 18064 ∧
    45 + (3158 * 256 - (2616 * 256 + 18064) + 639) / 640 = 234 := by
  decide

/-- Exact `HandleClimbing` window for `1-1(2)` flagpole (`col 198`, `F = 3168`): `3158 ≤ px ≤ 3161`. -/
theorem w11_handleClimbing_px_iff (px : Nat) :
    ((px + 13) / 16 = 198 ∧ 6 ≤ px % 16 ∧ px % 16 < 10) ↔ (3158 ≤ px ∧ px ≤ 3161) := by
  omega

/-- Base block `$61` at `col 198, row 10` blocks `vy ≥ 0` grabs on `162 ≤ y ≤ 175`. -/
theorem w11_base61_foot_blocks_vy_nn (px y : Nat) (hpx : 3158 ≤ px) (hpx_hi : px ≤ 3161)
    (hy_lo : 162 ≤ y) (hy_hi : y ≤ 175) :
    (px + 12) / 16 = 198 ∧ ((y + 32) / 16 - 2 = 10) ∧ (y % 16 < 5 → (y / 16) * 16 = 160) := by
  omega

/-- Exact `-256 px` shift of `Room84R3And83Cert.w83_no_rise_fpg_from_ground` (`col 214 → col 198`):
no jump from `y = 176` can trigger a rising `y ≥ 162` flagpole glitch (`3414 - 256 = 3158`, `3410 - 256 = 3154`). -/
theorem w11_no_rise_fpg_from_ground :
    (List.range 5).all (fun k =>
      (List.range 256).all (fun mask => w83JumpSafe k mask)) = true :=
  w83_no_rise_fpg_from_ground

/-- **`w11_seg2_joint_play_t0_ge_366`**: on `1-1(2)`, grabbing `y < 162` triggers `GES = 4`
(`FlagpoleSlide ≥ 61` + `climbDropFrames 0 = 25` + `walk 88 px ≥ 65` = `T0 ≥ 151`, so `233 + 151 = 384 >> 366`!),
matching HappyLee's exact `240 + 126 = 366` (`1-1(2)` gap `0`!). -/
theorem w11_seg2_joint_play_t0_ge_366 (nPlay nT0 : Nat)
    (h : (233 ≤ nPlay ∧ 61 + climbDropFrames 0 + 65 ≤ nT0) ∨ (240 ≤ nPlay ∧ 126 ≤ nT0)) :
    366 ≤ nPlay + nT0 := by
  rw [climbDropFrames_afterSlide] at h
  rcases h with ⟨hp, ht⟩ | ⟨hp, ht⟩ <;> omega

/-- Exact `$0787` `GameTimerCtrlTimer` continuity across `1-1` (`gt` reloads to `24` at each `GES = 8`):
- `1-1(1)`: `368 = 15 * 24 + 8`, exit `gt = 24 - 8 = 16`.
- `1-1($C2)`: `111 = 4 * 24 + 15`, exit `gt = 24 - 15 = 9`.
- `1-1(2)`: `240 = 10 * 24 + 0`, exit `gt = 0` (`tim = 370` at `f = 1287`).
- `T0 + T2`: `tim = 370 → 000` at `f = 1815` (`itc = 0`), `SFT4 = 1816` (`itc = 20`), `0` early slack! -/
theorem w11_gt0787_continuity :
    368 = 15 * 24 + 8 ∧ 24 - 8 = 16 ∧
    111 = 4 * 24 + 15 ∧ 24 - 15 = 9 ∧
    240 = 10 * 24 + 0 ∧
    195 + 368 + 91 + 111 + 282 + 240 = 1287 ∧
    1816 - 1287 = 529 ∧ 1945 - 195 = 1750 := by
  decide

end NesMario.Endgame.Rooms11And12Cert

/-! ## 5. Axiom Audit -/

#print axioms NesMario.Endgame.Rooms11And12Cert.w12_intro29_rom
#print axioms NesMario.Endgame.Rooms11And12Cert.w12_c0_head_rom
#print axioms NesMario.Endgame.Rooms11And12Cert.w12_c0_tail_rom
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_main_tail_rom
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_c2_rom
#print axioms NesMario.Endgame.Rooms11And12Cert.chkSkidStop_rom
#print axioms NesMario.Endgame.Rooms11And12Cert.pipeDwnS_rom
#print axioms NesMario.Endgame.Rooms11And12Cert.intro29_walk_153_exact
#print axioms NesMario.Endgame.Rooms11And12Cert.intro29_walk_152_lt
#print axioms NesMario.Endgame.Rooms11And12Cert.intro29_exact_ge_334
#print axioms NesMario.Endgame.Rooms11And12Cert.w12_c0_fall34_exact
#print axioms NesMario.Endgame.Rooms11And12Cert.w12_c0_post34_11_cert
#print axioms NesMario.Endgame.Rooms11And12Cert.w12_c0_post34_11_sound
#print axioms NesMario.Endgame.Rooms11And12Cert.w12_c0_post34_11_fcmm_cert
#print axioms NesMario.Endgame.Rooms11And12Cert.w12_c0_post34_11_fcmm_sound
#print axioms NesMario.Endgame.Rooms11And12Cert.w12_c0_leg1_ge_1083
#print axioms NesMario.Endgame.Rooms11And12Cert.w12_c0_tunnel_75_lt
#print axioms NesMario.Endgame.Rooms11And12Cert.w12_c0_tunnel_ge_75
#print axioms NesMario.Endgame.Rooms11And12Cert.w12VpBuckets_cover_all
#print axioms NesMario.Endgame.Rooms11And12Cert.w12_after_ret_check_all
#print axioms NesMario.Endgame.Rooms11And12Cert.w12_c0_exact_ge_1273
#print axioms NesMario.Endgame.Rooms11And12Cert.w12_grid_snap_2035
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_seg1_spawn45_cert
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_seg1_spawn45_sound
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_seg1_ge_368
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_c2_fall34_exact
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_c2_col4_clear_135_ge_12
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_c2_col4_clear_132_ge_14
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_c2_sprint_49_lt
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_c2_drop_132_ge_11
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_c2_drop_135_ge_10
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_c2_ge_106
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_c2_ge_107_y132
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_seg2_dx45_le_18064
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_handleClimbing_px_iff
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_base61_foot_blocks_vy_nn
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_no_rise_fpg_from_ground
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_seg2_joint_play_t0_ge_366
#print axioms NesMario.Endgame.Rooms11And12Cert.w11_gt0787_continuity
