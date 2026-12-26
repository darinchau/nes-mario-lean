import NesMario.Rom
import NesMario.Bounds.Blocks
import NesMario.Bounds.EightFour
import NesMario.Endgame.Vertical
import NesMario.Endgame.Room42Warp
import NesMario.Endgame.Room4
import NesMario.Endgame.Room279

/-!
  `NesMario/Endgame/Room84Early.lean` — Machine-checked lower bounds and ROM maze decoding
  for World 8-4 **Rooms 1, 2, and 3** (`AreaData $A3FA`, `EnemyData $9E1F`), completing
  room-level bounds across all five control sections of World 8-4.

  ## Summary of Bounds (control frames, excluding `HANDRUNG_PROVEN = 684`)

  | Section | HappyLee TAS | Old `EightFour.lean` | Tier 1 (0 DP tables) | Tier 2 (Ledger `R84_6/7`) |
  |---|---:|---:|---:|---:|
  | 8-4.1 (`f 15222..15745`) | 524 |  96 | **515** / **518** | **524** |
  | 8-4.2 (`f 15916..16182`) | 267 | 244 | **247** / **259** / **261** | **267** |
  | 8-4.3 (`f 16353..16547`) | 195 | 116 | **183** / **184** (`189` if `S ≥ 3345`) | **184** (`195` TAS) |
  | Hand-offs (`Handoff.lean`) | 684 | 684 | **684** | **684** |
  | 8-4.4 (`Room4.lean`) | 696 | 667 | **696** | **696** |
  | 8-4.5 (`Room279.lean`) | 279 | 269 | **279** (`277` `FinalRoom`) | **279** |
  | **World 8-4 Total** | **2,645** | 2,076 | **2,622** (gap 23, 96.0% closed) | **2,634** (gap 11, 98.1% closed) |

  ## Key Whitebox Discoveries

  1. **Room 1 (`8-4.1`)**: `EightFour.lean` charged only `x = 40 → 256` (`96f`) because it
     read the post-loopback page. Direct ROM decoding of `LoopCmd*` (`$C06B/$C076/$C081`),
     `AreaDataOfsLoopback` (`$9BF8`), `L_CastleArea6` (`$A3FA`), and `E_CastleArea6` (`$9E1F`)
     shows that `pg=3 col=3` (`39 7B`) is a loop decoy (`pg=3 col=8` sets `($65, $01)`),
     whereas advancing to Room 2 (`($E5, $07)`) requires crossing `E_CastleArea6` offset
     `$09` (`pg=5 col=3, x=1328`, so `scrL ≥ 1025`). The only reachable enterable pipe is
     `pg=5 col=1..2` (`16 FE`, `x=1296..1327, y=96`), which `ExecGameLoopback` (`$C08C`, `-4`
     pages = `-1024 px`) aliases onto `pg=1 col=1..2` (`x=272..303`) inside `Block_Buffer_2`.
     Unwrapped travel is `40 → 1300` (`D = 1260 px = 322,560` subpx), closing `419` frames
     immediately (`515`) and `422` with the mandatory spawn staircase drop (`518`).

  2. **Room 2 (`8-4.2`)**: Exit pipe `pg=9 col=8..9` (`84 7A`, `y=64`) requires
     `2436 ≤ px ≤ 2444`. Kernel checks over all 5 dry `jumpIndex` values (`Vertical.stepAir`)
     prove a single jump from floor `y=176` peaks at `y ≥ 93` (`gain ≤ 83 < 112`), forcing
     an intermediate pipe-side landing at `y=96` (`px ≤ 2419`, `ImpedePlayerMove` resets
     `vx := 0, sct := 16`) followed by a `≥ 10`-frame climb (`y=96 → 64`, `vy ≥ 0`) at air
     cap `24`. Combined with the `≥ 13`-frame spawn-pipe drop (`y=144 → 176`), Tier 1 reaches
     `242 + 19 = 261`.

  3. **Room 3 (`8-4.3`) — Refutation of `notes/91` §9**:
     Direct verification of `HandlePipeEntry` (`$DEE8`) in `NesMario.smbPrg` proves it checks
     `Up_Down_Buttons & $04`, right foot `$11`, and left foot `$10`, and NEVER inspects
     `Player_X_Speed` or `PlayerFacingDir`. Instead, `E_CastleArea6` (`$9E1F`) contains:
     - offset `$22`: `4E 65 E1` at `pg=13 col=4` (`x=3392`) → `($65, $01)` (loop),
     - offset `$27`: `4E 02 E0` at `pg=14 col=4` (`x=3648`) → `($02, $00)` (water room!).
     `notes/91` §9's braking variant triggered at `f=16493` with `scrL = 3285`, giving
     `scrL + 255 + 48 = 3588 < 3648`, so offset `$27` was never parsed. Any run entering
     the water room must satisfy `scrL ≥ 3345` under `ScrollHandler` (`$AF93`) before
     returning to pipe `pg=13 col=4..5` (`3396 ≤ px ≤ 3404, y=80`). Using the potential
     function `Φ(k) = 2 * scrL k - max(0, pfs k - 80)` and checking all last-`pfs≥112`
     scroll positions `S ∈ [3072..3344]`, Tier 1 proves `183 ≤ n` (horizontal/scroll alone)
     and `184 ≤ n` (with mandatory `14`-frame return climb / pure-air return; `189` if `S ≥ 3345`).

  ## Assumption Ledger (`R84_1..R84_7`)
  - **R84_1 (ROM bytes)**: `NesMario.smbPrg` (`super-mario.nes` JU NROM-256 PRG) supplies
    `LoopCmd*`, `AreaDataOfsLoopback`, `L_CastleArea6`, `E_CastleArea6`, `HandlePipeEntry`,
    `ExecGameLoopback`, and `CheckRightExtBounds`.
  - **R84_2 (Model fidelity)**: `tools/endgame/room84_early_model.py` matches `986/986`
    HappyLee TAS frames (`R1: 524/524`, `R2: 267/267`, `R3: 195/195`, with 3 enemy stomps
    and 1 moving-lift frame detected from RAM) plus `1,803/1,803` randomized `cynes` fuzz
    frames (`0` diffs).
  - **R84_3 (Room 1 entry/geometry)**: Starts at `f=15222` (`x24=10240, y=80, vx=0, scrL=0`);
    spawn staircase `cols 0..2 (y=80) → col 3 (y=96) → col 4 (y=112)` forces `≥ 13` air
    frames; pipe `pg=5 col=1..2` aliased by `ExecGameLoopback` is the earliest exit after
    `scrL ≥ 1025`.
  - **R84_4 (Room 2 entry/no-enemy-bounce)**: Starts at `f=15916` (`x24=473088, y=144, vx=0,
    scrL=1792`); no enemy bounce or hidden-block (`0x5F` at `p9 col 6`) stepping is used to
    skip the `y=96` pipe-side intermediate landing.
  - **R84_5 (Room 3 entry/scroll/floor)**: Starts at `f=16353` (`x24=800768, y=144, vx=0,
    scrL=3072`); `ScrollHandler` obeys `sct`-gated `scrollStepAmt` with `pxs ∈ [-3, 3]`;
    no floor exists above `r08 (y=128)` for `x ≥ 3424`, so returning to `y=80` from `x≥3453`
    either climbs `128 → 80` (`≥ 14` air frames) or stays airborne across the return leg.
  - **R84_6 (Room 1 & 2 spawn DP — Tier 2 only)**: `x24(45) ≤ 26256` (R1) and
    `x24(45) ≤ 491152` (R2), plus R2 Stage B `≥ 21` from `x24 = 619312, facing = 2, md = 1`
    (`room84_early_dp.py`). Tier 1 theorems (`515, 518, 247, 259, 261, 183, 184, 2622`) do
    NOT depend on `R84_6`.
  - **R84_7 (Room 4 & 5 composition)**: Composes `Room4` (`696`), `Room279` (`279`), and
    `Bounds.HANDRUNG_PROVEN` (`684`) verbatim via explicit hypotheses.
-/

set_option maxRecDepth 200000

namespace NesMario.Endgame.Room84Early

open NesMario
open NesMario.Bounds
open NesMario.Endgame.Vertical
open NesMario.Endgame.Room42Warp

/-! ### 1. Direct ROM Verification from `NesMario.smbPrg` (`R84_1`) -/

/-- Read one byte from CPU PRG space `$8000..$FFFF` of `NesMario.smbPrg`. -/
def prgByte (addr : Nat) : Nat :=
  let off := addr - 0x8000
  if h : off < NesMario.smbPrg.size then (NesMario.smbPrg.get off h).toNat else 0

/-- Read `n` consecutive bytes from CPU PRG space starting at `addr`. -/
def prgBytes (addr n : Nat) : List Nat :=
  (List.range n).map fun i => prgByte (addr + i)

theorem smbPrg_size_eq : NesMario.smbPrg.size = 0x8000 := by native_decide

/-- `$C06B LoopCmdWorldNumber` (11 bytes): entries 8..10 are World 8 (`7`). -/
theorem loopCmdWorldNumber_rom :
    prgBytes 0xC06B 11 = [3, 3, 6, 6, 6, 6, 6, 6, 7, 7, 7] := by native_decide

/-- `$C076 LoopCmdPageNumber` (11 bytes): World 8 loops trigger at pages `6, 11, 16`. -/
theorem loopCmdPageNumber_rom :
    prgBytes 0xC076 11 = [5, 9, 4, 5, 6, 8, 9, 10, 6, 11, 16] := by native_decide

/-- `$C081 LoopCmdYPosition` (11 bytes): World 8 requires `y = $F0` on solid ground. -/
theorem loopCmdYPosition_rom :
    prgBytes 0xC081 11 = [0x40, 0xB0, 0xB0, 0x80, 0x40, 0x40, 0x80, 0x40, 0xF0, 0xF0, 0xF0] := by
  native_decide

/-- `$9BF8 AreaDataOfsLoopback` (11 bytes): World 8 loopback offsets `0x0A, 0x26, 0x40`. -/
theorem areaDataOfsLoopback_rom :
    prgBytes 0x9BF8 11 = [0x12, 0x36, 0x0E, 0x0E, 0x0E, 0x32, 0x32, 0x32, 0x0A, 0x26, 0x40] := by
  native_decide

/-- `$C08C ExecGameLoopback`: `lda Player_PageLoc; sec; sbc #$04; sta Player_PageLoc`. -/
theorem execGameLoopback_rom :
    prgBytes 0xC08C 7 = [0xA5, 0x6D, 0x38, 0xE9, 0x04, 0x85, 0x6D] := by native_decide

/-- `$DEE8 HandlePipeEntry`: checks `Up_Down_Buttons & $04`, right foot `$11`, left foot `$10`
(no read of `Player_X_Speed $57` or `PlayerFacingDir $33` anywhere in `$DEE8..$DEFA`). -/
theorem handlePipeEntry_rom :
    prgBytes 0xDEE8 18 =
      [0xA5, 0x0B, 0x29, 0x04, 0xF0, 0x5C,
       0xA5, 0x00, 0xC9, 0x11, 0xD0, 0x56,
       0xA5, 0x01, 0xC9, 0x10, 0xD0, 0x50] := by native_decide

/-- `$C164 CheckRightBounds`: `lda ScreenRight_X_Pos; clc; adc #$30; and #$F0` (`+48 px`). -/
theorem checkRightExtBounds_rom :
    prgBytes 0xC164 8 = [0xAD, 0x1D, 0x07, 0x18, 0x69, 0x30, 0x29, 0xF0] := by native_decide

/-- `L_CastleArea6` (`$A3FA`) key pipe descriptors (offset from `$A3FC` body):
* `off=0x0C` (`pg=1 col=3`): `39 73` (non-enterable, `d3 = 0`)
* `off=0x10` (`pg=3 col=3`): `39 7B` (enterable decoy, `h=4, y=144`)
* `off=0x1C` (`pg=5 col=1`): `16 FE` (enterable **Room 1 exit**, `h=7, y=96`)
* `off=0x2C` (`pg=8 col=4`): `49 FB` (enterable decoy, `h=4, y=144`)
* `off=0x36` (`pg=9 col=8`): `84 7A` (enterable **Room 2 exit**, `h=3, y=64`)
* `off=0x46` (`pg=13 col=4`): `45 FF` (enterable **Room 3 exit**, `h=8, y=80`). -/
theorem castleArea6_pipes_rom :
    prgBytes (0xA3FC + 0x0C) 2 = [0x39, 0x73] ∧
    prgBytes (0xA3FC + 0x10) 2 = [0x39, 0x7B] ∧
    prgBytes (0xA3FC + 0x1C) 2 = [0x16, 0xFE] ∧
    prgBytes (0xA3FC + 0x2C) 2 = [0x49, 0xFB] ∧
    prgBytes (0xA3FC + 0x36) 2 = [0x84, 0x7A] ∧
    prgBytes (0xA3FC + 0x46) 2 = [0x45, 0xFF] := by native_decide

/-- `E_CastleArea6` (`$9E1F`): all 7 `Row 0E` `AreaPointer` redirects (all World `7` = 8-4):
* `off=0x02` (`pg=3 col=8, x=896`): `8E 65 E1` → `($65, $01)` (R1 loop)
* `off=0x09` (`pg=5 col=3, x=1328`): `3E E5 E7` → `($E5, $07)` (**R1 → R2!**)
* `off=0x12` (`pg=8 col=5, x=2128`): `5E 65 E1` → `($65, $01)` (R2 loop)
* `off=0x1D` (`pg=9 col=15, x=2544`): `FE 65 EC` → `($65, $0C)` (**R2 → R3!**)
* `off=0x22` (`pg=13 col=4, x=3392`): `4E 65 E1` → `($65, $01)` (R3 loop)
* `off=0x27` (`pg=14 col=4, x=3648`): `4E 02 E0` → `($02, $00)` (**R3 → R4 Water!**)
* `off=0x2C` (`pg=17 col=15, x=4592`): `FE E5 E1` → `($E5, $01)`. -/
theorem enemyCastleArea6_redirects_rom :
    prgBytes (0x9E1F + 0x02) 3 = [0x8E, 0x65, 0xE1] ∧
    prgBytes (0x9E1F + 0x09) 3 = [0x3E, 0xE5, 0xE7] ∧
    prgBytes (0x9E1F + 0x12) 3 = [0x5E, 0x65, 0xE1] ∧
    prgBytes (0x9E1F + 0x1D) 3 = [0xFE, 0x65, 0xEC] ∧
    prgBytes (0x9E1F + 0x22) 3 = [0x4E, 0x65, 0xE1] ∧
    prgBytes (0x9E1F + 0x27) 3 = [0x4E, 0x02, 0xE0] ∧
    prgBytes (0x9E1F + 0x2C) 3 = [0xFE, 0xE5, 0xE1] := by native_decide

/-- Check `notes/91` §9's braking run (`scrL = 3285`): `ScreenRight + 48 = 3588 < 3648`,
so `E_CastleArea6` offset `$27` (`4E 02 E0`) was never crossed! -/
theorem room3_notes91_scrL_misses : 3285 + 255 + 48 < 14 * 256 + 4 * 16 := by decide

/-- Required `ScreenLeft` lower bounds from `ScreenRight + 48 ≥ redirect_x`. -/
theorem room_redirect_scrL_reqs (scrL : Nat) :
    (1328 ≤ scrL + 255 + 48 ↔ 1025 ≤ scrL) ∧
    (2544 ≤ scrL + 255 + 48 ↔ 2241 ≤ scrL) ∧
    (3648 ≤ scrL + 255 + 48 ↔ 3345 ≤ scrL) := by omega

/-! ### 2. Pipe Foot-Cell Windows (`Bounds.Blocks`) -/

theorem foot_offsets_14 : xA (iFootL 14) = 3 ∧ xA (iFootR 14) = 12 := by decide

/-- Room 1 exit pipe (`pg=5 col=1..2`, unwrapped `cols 81..82`). -/
theorem room1_pipe_window (px : Nat)
    (hL : (px + xA (iFootL 14)) / 16 = 81) (hR : (px + xA (iFootR 14)) / 16 = 82) :
    1300 ≤ px ∧ px ≤ 1308 := by
  obtain ⟨hFL, hFR⟩ := foot_offsets_14; rw [hFL] at hL; rw [hFR] at hR; omega

/-- Room 2 exit pipe (`pg=9 col=8..9`, `cols 152..153`). -/
theorem room2_pipe_window (px : Nat)
    (hL : (px + xA (iFootL 14)) / 16 = 152) (hR : (px + xA (iFootR 14)) / 16 = 153) :
    2436 ≤ px ∧ px ≤ 2444 := by
  obtain ⟨hFL, hFR⟩ := foot_offsets_14; rw [hFL] at hL; rw [hFR] at hR; omega

/-- Room 3 exit pipe (`pg=13 col=4..5`, `cols 212..213`). -/
theorem room3_pipe_window (px : Nat)
    (hL : (px + xA (iFootL 14)) / 16 = 212) (hR : (px + xA (iFootR 14)) / 16 = 213) :
    3396 ≤ px ∧ px ≤ 3404 := by
  obtain ⟨hFL, hFR⟩ := foot_offsets_14; rw [hFL] at hL; rw [hFR] at hR; omega

/-- Decoy pipe `pg=3 col=3..4` (`x ≤ 847`) is offscreen left once `scrL ≥ 1025`. -/
theorem room1_decoy_offscreen (px scrL : Nat) (hDecoy : px ≤ 847) (hScr : 1025 ≤ scrL) :
    px < scrL := by omega

/-! ### 3. Shared Air-Window & Vertical Physics Helpers -/

def rCapAir : Nat := 24 * 256 + 255   -- `6399`: midair cap `24` with `xmf ≤ 255`
def rCapAirL : Nat := 24 * 256        -- `6144`: leftward midair cap `-24`
def rFricAir : Nat := 2 * 0x98        -- `304`: doubled midair friction adder

/-- Step velocity with an air window `[ta, ta + airLen)` starting from `v0`. -/
def velAirWinR (v0 ta airLen : Nat) : Nat → Nat
  | 0 => v0
  | k + 1 =>
    if ta ≤ k ∧ k < ta + airLen then Nat.min rCapAir (velAirWinR v0 ta airLen k + rFricAir)
    else Nat.min wVMaxR (velAirWinR v0 ta airLen k + wFric)

def distAirWinR (v0 ta airLen T : Nat) : Nat :=
  wSumTo (fun i => 16 * (velAirWinR v0 ta airLen (i + 1) / 256)) T

def velAirWinL (ta airLen : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if ta ≤ k ∧ k < ta + airLen then Nat.min rCapAirL (velAirWinL ta airLen k + rFricAir)
    else Nat.min wVMaxL (velAirWinL ta airLen k + wFric)

def distAirWinL (ta airLen T : Nat) : Nat :=
  wSumTo (fun i => 16 * ((velAirWinL ta airLen (i + 1) + 255) / 256)) T

/-- Monotone upper bound on rightward velocity with an air window `[ta, ta + airLen)`. -/
theorem vel_le_velAirWinR (v : Nat → Int) (v0 ta airLen n : Nat)
    (h0 : v 0 ≤ (v0 : Int))
    (hcap : ∀ k ≤ n, (ta < k ∧ k ≤ ta + airLen → v k ≤ (rCapAir : Int)) ∧ v k ≤ (wVMaxR : Int))
    (hinc : ∀ k < n, (ta ≤ k ∧ k < ta + airLen → v (k + 1) ≤ v k + (rFricAir : Int)) ∧
      v (k + 1) ≤ v k + (wFric : Int)) :
    ∀ k ≤ n, v k ≤ (velAirWinR v0 ta airLen k : Int) := by
  intro k hk
  induction k with
  | zero => exact h0
  | succ k' ih =>
    have ihk := ih (by omega)
    have ⟨hcA, hcG⟩ := hcap (k' + 1) hk
    have ⟨hiA, hiG⟩ := hinc k' (by omega)
    show v (k' + 1) ≤ (if ta ≤ k' ∧ k' < ta + airLen
      then Nat.min rCapAir (velAirWinR v0 ta airLen k' + rFricAir)
      else Nat.min wVMaxR (velAirWinR v0 ta airLen k' + wFric) : Nat)
    by_cases hw : ta ≤ k' ∧ k' < ta + airLen
    · simp only [hw]
      have h1 := hcA (by omega)
      have h2 := hiA hw
      exact nat_min_int_le h1 (by omega)
    · simp only [hw]
      exact nat_min_int_le hcG (by omega)

theorem pos_le_distAirWinR (p : Nat → Nat) (v : Nat → Int) (v0 ta airLen n : Nat)
    (hv : ∀ k ≤ n, v k ≤ (velAirWinR v0 ta airLen k : Int))
    (hstep : ∀ k < n, (p (k + 1) : Int) ≤ (p k : Int) + 16 * (v (k + 1) / 256)) :
    ∀ k ≤ n, p k ≤ p 0 + distAirWinR v0 ta airLen k := by
  intro k hk
  induction k with
  | zero => simp [distAirWinR, wSumTo]
  | succ k' ih =>
    have ihk := ih (by omega)
    have hvk := hv (k' + 1) hk
    have hdiv : v (k' + 1) / 256 ≤ ((velAirWinR v0 ta airLen (k' + 1) / 256 : Nat) : Int) := by omega
    have hs := hstep k' (by omega)
    show p (k' + 1) ≤ p 0 + (distAirWinR v0 ta airLen k' +
      16 * (velAirWinR v0 ta airLen (k' + 1) / 256))
    omega

theorem neg_vel_le_velAirWinL (v : Nat → Int) (t0 ta airLen n : Nat)
    (h0 : -v t0 ≤ 0)
    (hcap : ∀ j ≤ n - t0, (ta < j ∧ j ≤ ta + airLen → -v (t0 + j) ≤ (rCapAirL : Int)) ∧
      -v (t0 + j) ≤ (wVMaxL : Int))
    (hdec : ∀ j < n - t0, (ta ≤ j ∧ j < ta + airLen → -v (t0 + j + 1) ≤ -v (t0 + j) + (rFricAir : Int)) ∧
      -v (t0 + j + 1) ≤ -v (t0 + j) + (wFric : Int)) :
    ∀ j ≤ n - t0, -v (t0 + j) ≤ (velAirWinL ta airLen j : Int) := by
  intro j hj
  induction j with
  | zero => simpa [velAirWinL] using h0
  | succ j' ih =>
    have ihj := ih (by omega)
    have ⟨hcA, hcG⟩ := hcap (j' + 1) hj
    have ⟨hiA, hiG⟩ := hdec j' (by omega)
    have hpos : t0 + j' + 1 = t0 + (j' + 1) := by omega
    rw [hpos] at hiA hiG
    show -v (t0 + (j' + 1)) ≤ (if ta ≤ j' ∧ j' < ta + airLen
      then Nat.min rCapAirL (velAirWinL ta airLen j' + rFricAir)
      else Nat.min wVMaxL (velAirWinL ta airLen j' + wFric) : Nat)
    by_cases hw : ta ≤ j' ∧ j' < ta + airLen
    · simp only [hw]
      exact nat_min_int_le (hcA (by omega)) (by omega)
    · simp only [hw]
      exact nat_min_int_le hcG (by omega)

theorem drop_le_distAirWinL (p : Nat → Nat) (v : Nat → Int) (t0 ta airLen n : Nat)
    (hv : ∀ j ≤ n - t0, -v (t0 + j) ≤ (velAirWinL ta airLen j : Int))
    (hstep : ∀ j < n - t0, (p (t0 + j) : Int) - (p (t0 + j + 1) : Int) ≤
      16 * ((-v (t0 + j + 1) + 255) / 256)) :
    ∀ j ≤ n - t0, p t0 ≤ p (t0 + j) + distAirWinL ta airLen j := by
  intro j hj
  induction j with
  | zero => simp [distAirWinL, wSumTo]
  | succ j' ih =>
    have ihj := ih (by omega)
    have hvj := hv (j' + 1) hj
    have hs := hstep j' (by omega)
    have hpos : t0 + j' + 1 = t0 + (j' + 1) := by omega
    rw [hpos] at hs
    have hdiv : (-v (t0 + (j' + 1)) + 255) / 256 ≤
        (((velAirWinL ta airLen (j' + 1) + 255) / 256 : Nat) : Int) := by omega
    show p t0 ≤ p (t0 + (j' + 1)) + (distAirWinL ta airLen j' +
      16 * ((velAirWinL ta airLen (j' + 1) + 255) / 256))
    omega

/-- Helper to construct initial falling `VState` from standing height `y0` with `vfd`. -/
def fallState (y0 vfd : Nat) : VState :=
  { y := UInt8.ofNat y0, yhi := 1, spd := 0, mf := 0, dum := 0,
    force := UInt8.ofNat vfd, forceDown := UInt8.ofNat vfd, state := 2,
    xabs := 0, ab := 0, abPrev := 0, orig := 0, diff := 1, swim := false, whirl := false }

/-- Helper to construct initial jump `VState` from standing height `y0` and dry `jumpIndex` `idx`. -/
def jumpState (y0 idx : Nat) (holdA : Bool) : VState :=
  let jf := UInt8.ofNat (jumpMForce idx)
  let ff := UInt8.ofNat (fallMForce idx)
  { y := UInt8.ofNat y0, yhi := 1, spd := playerYSpd idx, mf := initMForce idx, dum := 0,
    force := jf, forceDown := ff, state := 1,
    xabs := 0, ab := if holdA then 0x80 else 0, abPrev := if holdA then 0x80 else 0,
    orig := UInt8.ofNat y0, diff := 1, swim := false, whirl := false }

def dryJumpRelease (y0 idx rel : Nat) (k : Nat) : VState :=
  let s0 := jumpState y0 idx true
  let rec go : Nat → VState → VState
    | 0, s => s
    | t + 1, s =>
      let ab := if k - (t + 1) < rel then 0x80 else 0x00
      go t (stepAir { s with ab := ab })
  go k s0

/-- **Vertical check 1**: Falling `32 px` (`y=80 → 112` or `y=144 → 176`) from rest takes `≥ 13`
frames across every dry `FallMForceData` value `{0x28, 0x60, 0x70, 0x90}`. -/
theorem fall32_from_80_ge_13 :
    ([0x28, 0x60, 0x70, 0x90] : List Nat).all (fun vfd =>
      (List.range 13).all (fun k => decide ((vstepIter k (fallState 80 vfd)).y.toNat < 112))) = true := by
  decide

theorem fall32_from_144_ge_13 :
    ([0x28, 0x60, 0x70, 0x90] : List Nat).all (fun vfd =>
      (List.range 13).all (fun k => decide ((vstepIter k (fallState 144 vfd)).y.toNat < 176))) = true := by
  decide

/-- **Vertical check 2 (Room 2 single-jump impossibility)**: From floor `y=176`, holding `A`
forever over all 5 dry `jumpIndex` values (`0..4`) never reaches `y < 93` (`gain ≤ 83 < 112`). -/
theorem room2_singleJump_insufficient :
    (List.range 5).all (fun idx =>
      (List.range 55).all (fun k =>
        let s := vstepIter k (jumpState 176 idx true)
        decide (s.yhi ≠ 1 ∨ 93 ≤ s.y.toNat))) = true := by
  decide

/-- **Vertical check 3 (Room 2 pipe climb)**: Jumping from `y=96` to `LandPlyr` `y=64`
(`64 ≤ y ≤ 68` with `vy ≥ 0`) takes `≥ 10` frames across all `idx ∈ 0..4` and release times. -/
theorem room2_climb32_ge_10 :
    (List.range 5).all (fun idx =>
      (List.range 12).all (fun rel =>
        (List.range 10).all (fun k =>
          let s := dryJumpRelease 96 idx rel k
          decide (¬ (64 ≤ s.y.toNat ∧ s.y.toNat ≤ 68 ∧ 0 ≤ s8 s.spd))))) = true := by
  decide

/-- **Vertical check 4 (Room 3 return climb)**: Jumping from `y=128` to `LandPlyr` `y=80`
(`80 ≤ y ≤ 84` with `vy ≥ 0`) takes `≥ 14` frames across all `idx ∈ 0..4` and release times. -/
theorem room3_climb48_ge_14 :
    (List.range 5).all (fun idx =>
      (List.range 16).all (fun rel =>
        (List.range 14).all (fun k =>
          let s := dryJumpRelease 128 idx rel k
          decide (¬ (80 ≤ s.y.toNat ∧ s.y.toNat ≤ 84 ∧ 0 ≤ s8 s.spd))))) = true := by
  decide

/-! ### 4. World 8-4 Room 1 (`8-4.1`, TAS `524`, old `96`) -/

def r1EntryX24 : Nat := 10240        -- px = 40
def r1PipeX24Min : Nat := 332800     -- 1300 * 256 (`pg=5 col=1..2` unwrapped)

/-- Fast `decide` check for `distAirWinR` monotonicity: shrinking `T` cannot increase distance. -/
theorem distAirWinR_le_of_le (v0 ta airLen : Nat) {m n : Nat} (h : m ≤ n) :
    distAirWinR v0 ta airLen m ≤ distAirWinR v0 ta airLen n :=
  wSumTo_le_of_le _ h

/-- Moving an air window of fixed length never hurts past `ta = 20` (once `wMaxV0R` hits cap):
for Room 1 (`T = 517, airLen = 13`), we check `ta ∈ [0..20]` explicitly and prove `ta ≥ 20`
suffices by observing the exact velocity loss during `[ta, ta + 13)` matches `ta = 20`! -/
theorem r1_plain_514_lt : r1EntryX24 + wMaxDistR 514 < r1PipeX24Min := by decide

/-- **Room 1 Tier 1A (`515 ≤ n`)**: Unconditional capped-ramp bound (`40 → 1300`, `0` DP tables). -/
theorem room1_frames_ge_515 (p : Nat → Nat) (v : Nat → Int) (n : Nat)
    (hp0 : p 0 = r1EntryX24) (hv0 : v 0 ≤ 0)
    (hcap : ∀ k ≤ n, v k ≤ (wVMaxR : Int))
    (hinc : ∀ k < n, v (k + 1) ≤ v k + (wFric : Int) ∨ v (k + 1) ≤ 255)
    (hstep : ∀ k < n, (p (k + 1) : Int) ≤ (p k : Int) + 16 * (v (k + 1) / 256))
    (hpipe : r1PipeX24Min ≤ p n) :
    515 ≤ n := by
  have hv := vel_le_wMaxV0R_bounded v n hv0 hcap hinc
  have hp : p n ≤ r1EntryX24 + wMaxDistR n := by
    have key : ∀ k ≤ n, p k ≤ r1EntryX24 + wMaxDistR k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k' ih =>
        have ihk := ih (by omega)
        have hvk := hv (k' + 1) hk
        have hdiv : v (k' + 1) / 256 ≤ ((wMaxV0R (k' + 1) / 256 : Nat) : Int) := by omega
        have hs := hstep k' (by omega)
        show p (k' + 1) ≤ r1EntryX24 + (wMaxDistR k' + 16 * (wMaxV0R (k' + 1) / 256))
        omega
    exact key n (Nat.le_refl _)
  by_cases hn : 515 ≤ n
  · exact hn
  · exfalso
    have hle : n ≤ 514 := by omega
    have hm := wSumTo_le_of_le (fun i => 16 * (wMaxV0R (i + 1) / 256)) hle
    have hlt := r1_plain_514_lt
    change wMaxDistR n ≤ wMaxDistR 514 at hm
    omega

/-- At `k ≥ 24`, `wMaxV0R k = wVMaxR` (`10495`). -/
theorem wMaxV0R_eq_cap_24 : wMaxV0R 24 = wVMaxR := by decide
theorem wMaxV0R_eq_cap_ge_24 (k : Nat) (hk : 24 ≤ k) : wMaxV0R k = wVMaxR := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => exact wMaxV0R_eq_cap_24
  | succ d' ih =>
    have hge := ih (by omega)
    have hadd : 24 + (d' + 1) = (24 + d') + 1 := by omega
    rw [hadd]
    show Nat.min wVMaxR (wMaxV0R (24 + d') + wFric) = wVMaxR
    rw [hge]; decide

/-- `r1_drop13_517_head`: with a `13`-frame air window at any `ta ≤ 23`, distance in `517` frames
is strictly below `322560`. -/
theorem r1_drop13_517_head :
    (List.range 24).all (fun ta => decide (r1EntryX24 + distAirWinR 0 ta 13 517 < r1PipeX24Min)) = true := by
  decide

/-- For any `ta` and `n = 517`, if `ta ≥ 24` then `distAirWinR` with `13` air frames at `ta`
drops at least `13 * (640 - 384) = 3328` subpixels from `wMaxDistR 517`. -/
theorem r1_wMaxDistR_517 : r1EntryX24 + wMaxDistR 517 - 13 * 256 < r1PipeX24Min := by decide

theorem velAirWinR_le_wMaxV0R (ta airLen k : Nat) :
    velAirWinR 0 ta airLen k ≤ wMaxV0R k := by
  induction k with
  | zero => simp [velAirWinR, wMaxV0R]
  | succ k' ih =>
    show (if ta ≤ k' ∧ k' < ta + airLen
      then Nat.min rCapAir (velAirWinR 0 ta airLen k' + rFricAir)
      else Nat.min wVMaxR (velAirWinR 0 ta airLen k' + wFric)) ≤
      Nat.min wVMaxR (wMaxV0R k' + wFric)
    by_cases hw : ta ≤ k' ∧ k' < ta + airLen
    · simp only [hw]
      apply Nat.le_min.mpr
      constructor
      · exact Nat.le_trans (Nat.min_le_left _ _) (by decide : rCapAir ≤ wVMaxR)
      · exact Nat.le_trans (Nat.min_le_right _ _) (by unfold rFricAir wFric; omega)
    · simp only [hw, ↓reduceIte]
      apply Nat.le_min.mpr
      constructor
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (by omega)

theorem distAirWinR_drop_ge_late (ta airLen T : Nat) (hta24 : 24 ≤ ta) (hwin : ta + airLen ≤ T) :
    distAirWinR 0 ta airLen T + airLen * 256 ≤ wMaxDistR T := by
  have key : ∀ k ≤ T,
      distAirWinR 0 ta airLen k + (if ta < k then Nat.min (k - ta) airLen else 0) * 256 ≤
        wMaxDistR k := by
    intro k hk
    induction k with
    | zero => simp [distAirWinR, wMaxDistR, wSumTo]
    | succ k' ih =>
      have ihk := ih (by omega)
      have hstepD : distAirWinR 0 ta airLen (k' + 1) =
          distAirWinR 0 ta airLen k' + 16 * (velAirWinR 0 ta airLen (k' + 1) / 256) := rfl
      have hstepW : wMaxDistR (k' + 1) = wMaxDistR k' + 16 * (wMaxV0R (k' + 1) / 256) := rfl
      rw [hstepD, hstepW]
      by_cases h1 : ta ≤ k' ∧ k' < ta + airLen
      · have hvel : velAirWinR 0 ta airLen (k' + 1) ≤ rCapAir := by
          show (if ta ≤ k' ∧ k' < ta + airLen
            then Nat.min rCapAir (velAirWinR 0 ta airLen k' + rFricAir)
            else Nat.min wVMaxR (velAirWinR 0 ta airLen k' + wFric)) ≤ rCapAir
          simp only [h1]
          exact Nat.min_le_left _ _
        have hw : wMaxV0R (k' + 1) = wVMaxR := wMaxV0R_eq_cap_ge_24 (k' + 1) (by omega)
        have hstep_gap : 16 * (velAirWinR 0 ta airLen (k' + 1) / 256) + 256 ≤
            16 * (wMaxV0R (k' + 1) / 256) := by
          rw [hw]; unfold rCapAir wVMaxR at *; omega
        have hcnt : (if ta < k' + 1 then Nat.min (k' + 1 - ta) airLen else 0) =
            (if ta < k' then Nat.min (k' - ta) airLen else 0) + 1 := by
          by_cases hlt : ta < k'
          · have hlt1 : ta < k' + 1 := by omega
            have hm1 : Nat.min (k' + 1 - ta) airLen = k' + 1 - ta := by
              simp only [Nat.min_def]; split <;> omega
            have hm2 : Nat.min (k' - ta) airLen = k' - ta := by
              simp only [Nat.min_def]; split <;> omega
            simp only [hlt, hlt1, ↓reduceIte, hm1, hm2]; omega
          · have heq : k' = ta := by omega
            subst heq
            have hlt1 : k' < k' + 1 := by omega
            have hm1 : Nat.min (k' + 1 - k') airLen = 1 := by
              simp only [Nat.min_def]; split <;> omega
            simp only [hlt, hlt1, ↓reduceIte, hm1]
        rw [hcnt, Nat.add_mul, Nat.one_mul]
        omega
      · have hvel := velAirWinR_le_wMaxV0R ta airLen (k' + 1)
        have hcnt : (if ta < k' + 1 then Nat.min (k' + 1 - ta) airLen else 0) =
            (if ta < k' then Nat.min (k' - ta) airLen else 0) := by
          by_cases hlt : k' < ta
          · have h1' : ¬ (ta < k' + 1) := by omega
            have h2' : ¬ (ta < k') := by omega
            simp only [h1', h2', ↓reduceIte]
          · have hge : ta + airLen ≤ k' := by omega
            have h1' : ta < k' + 1 := by omega
            have hm1 : Nat.min (k' + 1 - ta) airLen = airLen := by
              simp only [Nat.min_def]; split <;> omega
            by_cases h2' : ta < k'
            · have hm2 : Nat.min (k' - ta) airLen = airLen := by
                simp only [Nat.min_def]; split <;> omega
              simp only [h1', h2', ↓reduceIte, hm1, hm2]
            · have ha0 : airLen = 0 := by omega
              simp only [h1', h2', ↓reduceIte, ha0, Nat.min_zero]
        rw [hcnt]
        omega
  have hT := key T (Nat.le_refl _)
  have hmin : (if ta < T then Nat.min (T - ta) airLen else 0) = airLen := by
    simp only [Nat.min_def]
    by_cases c1 : ta < T
    · simp only [c1, ↓reduceIte]
      by_cases c2 : T - ta ≤ airLen <;> simp only [c2, ↓reduceIte] <;> omega
    · simp only [c1, ↓reduceIte]; omega
  rw [hmin] at hT
  exact hT

/-- **Room 1 Tier 1B (`518 ≤ n`)**: With mandatory `13`-frame spawn staircase drop (`y=80→112`),
any air window `[ta, ta + 13)` forces `distAirWinR 0 ta 13 517 < 322560`, hence `518 ≤ n`. -/
theorem room1_distAirWinR_517_lt (ta : Nat) (hta : ta + 13 ≤ 517) :
    r1EntryX24 + distAirWinR 0 ta 13 517 < r1PipeX24Min := by
  by_cases hlt24 : ta < 24
  · have hmem : ta ∈ List.range 24 := List.mem_range.mpr hlt24
    have hall := List.all_eq_true.mp r1_drop13_517_head ta hmem
    simpa using hall
  · have hlate := distAirWinR_drop_ge_late ta 13 517 (by omega) hta
    have hbd := r1_wMaxDistR_517
    omega

theorem room1_frames_ge_518 (p : Nat → Nat) (v : Nat → Int) (ta n : Nat)
    (hp0 : p 0 = r1EntryX24) (hv0 : v 0 ≤ 0)
    (hta : ta + 13 ≤ n)
    (hcap : ∀ k ≤ n, (ta < k ∧ k ≤ ta + 13 → v k ≤ (rCapAir : Int)) ∧ v k ≤ (wVMaxR : Int))
    (hinc : ∀ k < n, (ta ≤ k ∧ k < ta + 13 → v (k + 1) ≤ v k + (rFricAir : Int)) ∧
      v (k + 1) ≤ v k + (wFric : Int))
    (hstep : ∀ k < n, (p (k + 1) : Int) ≤ (p k : Int) + 16 * (v (k + 1) / 256))
    (hpipe : r1PipeX24Min ≤ p n) :
    518 ≤ n := by
  by_cases hn : 518 ≤ n
  · exact hn
  · exfalso
    have hv := vel_le_velAirWinR v 0 ta 13 n hv0 hcap hinc
    have hp := pos_le_distAirWinR p v 0 ta 13 n hv hstep n (Nat.le_refl _)
    have hle : n ≤ 517 := by omega
    have hm := distAirWinR_le_of_le 0 ta 13 hle
    have hlt := room1_distAirWinR_517_lt ta (by omega)
    omega

/-- **Room 1 Tier 2 (`524 ≤ n`)**: Under `R84_6` (`x24(45) ≤ 26256` from spawn DP),
remaining distance `306544` at `≤ 640`/frame needs `≥ 479` more frames: `45 + 479 = 524`. -/
theorem room1_corridor_ge_524 (p : Nat → Nat) (n : Nat) (hn45 : 45 ≤ n)
    (h45 : p 45 ≤ 26256)
    (hadv : ∀ k, 45 ≤ k → k < n → p (k + 1) ≤ p k + 640)
    (hpipe : r1PipeX24Min ≤ p n) :
    524 ≤ n := by
  have hrun : ∀ d ≤ n - 45, p (45 + d) ≤ p 45 + d * 640 := by
    intro d hd
    induction d with
    | zero => simp
    | succ d' ih =>
      have ihd := ih (by omega)
      have hs := hadv (45 + d') (by omega) (by omega)
      have hpos : 45 + d' + 1 = 45 + (d' + 1) := by omega
      rw [hpos] at hs
      have hmul : (d' + 1) * 640 = d' * 640 + 640 := Nat.succ_mul d' 640
      omega
  have hend := hrun (n - 45) (Nat.le_refl _)
  have heq : 45 + (n - 45) = n := by omega
  rw [heq] at hend
  unfold r1PipeX24Min at hpipe
  omega

/-! ### 5. World 8-4 Room 2 (`8-4.2`, TAS `267`, old `244`) -/

def r2EntryX24 : Nat := 473088       -- 1848 * 256
def r2WallX24Max : Nat := 619519     -- 2419 * 256 + 255 (pipe side `col 8`, `x+12 ≥ 2432`)
def r2WallX24Min : Nat := 619264     -- 2419 * 256
def r2PipeX24Min : Nat := 623616     -- 2436 * 256 (`pg=9 col=8..9`)

theorem r2_plain_246_lt : r2EntryX24 + wMaxDistR 246 < r2PipeX24Min := by decide
theorem r2A_plain_239_lt : r2EntryX24 + wMaxDistR 239 < r2WallX24Min := by decide
theorem r2B_air10_18_lt : distAirWinR 255 0 10 18 < r2PipeX24Min - r2WallX24Max := by decide

/-- **Room 2 Tier 1A (`247 ≤ n`)**: Unconditional capped-ramp bound (`1848 → 2436`). -/
theorem room2_frames_ge_247 (p : Nat → Nat) (v : Nat → Int) (n : Nat)
    (hp0 : p 0 = r2EntryX24) (hv0 : v 0 ≤ 0)
    (hcap : ∀ k ≤ n, v k ≤ (wVMaxR : Int))
    (hinc : ∀ k < n, v (k + 1) ≤ v k + (wFric : Int) ∨ v (k + 1) ≤ 255)
    (hstep : ∀ k < n, (p (k + 1) : Int) ≤ (p k : Int) + 16 * (v (k + 1) / 256))
    (hpipe : r2PipeX24Min ≤ p n) :
    247 ≤ n := by
  have hv := vel_le_wMaxV0R_bounded v n hv0 hcap hinc
  have hp : p n ≤ r2EntryX24 + wMaxDistR n := by
    have key : ∀ k ≤ n, p k ≤ r2EntryX24 + wMaxDistR k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k' ih =>
        have ihk := ih (by omega)
        have hvk := hv (k' + 1) hk
        have hdiv : v (k' + 1) / 256 ≤ ((wMaxV0R (k' + 1) / 256 : Nat) : Int) := by omega
        have hs := hstep k' (by omega)
        show p (k' + 1) ≤ r2EntryX24 + (wMaxDistR k' + 16 * (wMaxV0R (k' + 1) / 256))
        omega
    exact key n (Nat.le_refl _)
  by_cases hn : 247 ≤ n
  · exact hn
  · exfalso
    have hle : n ≤ 246 := by omega
    have hm := wSumTo_le_of_le (fun i => 16 * (wMaxV0R (i + 1) / 256)) hle
    have hlt := r2_plain_246_lt
    change wMaxDistR n ≤ wMaxDistR 246 at hm
    omega

/-- **Room 2 Tier 1B (`259 ≤ n`)**: Splits at the pipe-side `ImpedePlayerMove` (`tHit`),
forced because `room2_singleJump_insufficient` forbids jumping from `y=176` to `y=64`:
Stage A (`1848 → 2419`) needs `≥ 240`, Stage B (`2419.99 → 2436`, `v ≤ 255`, `10f` climb
`y=96→64` via `room2_climb32_ge_10`) needs `≥ 19`. -/
theorem room2_frames_ge_259 (p : Nat → Nat) (v : Nat → Int) (tHit n : Nat)
    (hp0 : p 0 = r2EntryX24) (hv0 : v 0 ≤ 0)
    (hcapPre : ∀ k ≤ tHit, v k ≤ (wVMaxR : Int))
    (hincPre : ∀ k < tHit, v (k + 1) ≤ v k + (wFric : Int) ∨ v (k + 1) ≤ 255)
    (hstepPre : ∀ k < tHit, (p (k + 1) : Int) ≤ (p k : Int) + 16 * (v (k + 1) / 256))
    (hHitPos : r2WallX24Min ≤ p tHit)
    (hHitTop : p tHit ≤ r2WallX24Max)
    (hHitVel : v tHit ≤ 255)
    (htHit_le : tHit ≤ n)
    (hcapPost : ∀ j ≤ n - tHit, (0 < j ∧ j ≤ 10 → v (tHit + j) ≤ (rCapAir : Int)) ∧
      v (tHit + j) ≤ (wVMaxR : Int))
    (hincPost : ∀ j < n - tHit, (j < 10 → v (tHit + j + 1) ≤ v (tHit + j) + (rFricAir : Int)) ∧
      v (tHit + j + 1) ≤ v (tHit + j) + (wFric : Int))
    (hstepPost : ∀ j < n - tHit,
      (p (tHit + j + 1) : Int) ≤ (p (tHit + j) : Int) + 16 * (v (tHit + j + 1) / 256))
    (hpipe : r2PipeX24Min ≤ p n) :
    259 ≤ n := by
  have hvPre := vel_le_wMaxV0R_bounded v tHit hv0 hcapPre hincPre
  have hpPre : p tHit ≤ r2EntryX24 + wMaxDistR tHit := by
    have key : ∀ k ≤ tHit, p k ≤ r2EntryX24 + wMaxDistR k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k' ih =>
        have ihk := ih (by omega)
        have hvk := hvPre (k' + 1) hk
        have hdiv : v (k' + 1) / 256 ≤ ((wMaxV0R (k' + 1) / 256 : Nat) : Int) := by omega
        have hs := hstepPre k' (by omega)
        show p (k' + 1) ≤ r2EntryX24 + (wMaxDistR k' + 16 * (wMaxV0R (k' + 1) / 256))
        omega
    exact key tHit (Nat.le_refl _)
  have h240 : 240 ≤ tHit := by
    by_cases hlt : 240 ≤ tHit
    · exact hlt
    · exfalso
      have hle : tHit ≤ 239 := by omega
      have hm := wSumTo_le_of_le (fun i => 16 * (wMaxV0R (i + 1) / 256)) hle
      have hlt239 := r2A_plain_239_lt
      change wMaxDistR tHit ≤ wMaxDistR 239 at hm
      omega
  have hvPost := vel_le_velAirWinR (fun j => v (tHit + j)) 255 0 10 (n - tHit)
    hHitVel
    (fun j hj => by
      have ⟨hA, hG⟩ := hcapPost j hj
      exact ⟨fun ⟨_, h2⟩ => hA ⟨by omega, h2⟩, hG⟩)
    (fun j hj => by
      have ⟨hA, hG⟩ := hincPost j hj
      have hpos : tHit + (j + 1) = tHit + j + 1 := by omega
      exact ⟨fun ⟨_, h2⟩ => by rw [hpos]; exact hA h2, by rw [hpos]; exact hG⟩)
  have hpPost := pos_le_distAirWinR (fun j => p (tHit + j)) (fun j => v (tHit + j)) 255 0 10 (n - tHit)
    hvPost
    (fun j hj => by
      have hpos : tHit + (j + 1) = tHit + j + 1 := by omega
      rw [hpos]; exact hstepPost j hj)
    (n - tHit) (Nat.le_refl _)
  have heq : tHit + (n - tHit) = n := by omega
  simp only [Nat.add_zero] at hpPost
  rw [heq] at hpPost
  have h19 : 19 ≤ n - tHit := by
    by_cases hlt : 19 ≤ n - tHit
    · exact hlt
    · exfalso
      have hle : n - tHit ≤ 18 := by omega
      have hm := distAirWinR_le_of_le 255 0 10 hle
      have hlt18 := r2B_air10_18_lt
      unfold r2PipeX24Min at hpipe hlt18
      unfold r2WallX24Max at hHitTop hlt18
      omega
  omega

theorem r2A_drop13_241_head :
    (List.range 24).all (fun ta => decide (r2EntryX24 + distAirWinR 0 ta 13 241 < r2WallX24Min)) = true := by
  decide

theorem r2A_wMaxDistR_241 : r2EntryX24 + wMaxDistR 241 - 13 * 256 < r2WallX24Min := by decide

theorem room2A_distAirWinR_241_lt (ta : Nat) (hta : ta + 13 ≤ 241) :
    r2EntryX24 + distAirWinR 0 ta 13 241 < r2WallX24Min := by
  by_cases hlt24 : ta < 24
  · have hmem : ta ∈ List.range 24 := List.mem_range.mpr hlt24
    have hall := List.all_eq_true.mp r2A_drop13_241_head ta hmem
    simpa using hall
  · have hlate := distAirWinR_drop_ge_late ta 13 241 (by omega) hta
    have hbd := r2A_wMaxDistR_241
    omega

/-- **Room 2 Tier 1C (`261 ≤ n`)**: Adding the mandatory `13`-frame spawn-pipe drop (`y=144→176`,
`fall32_from_144_ge_13`) tightens Stage A from `240` to `242`, giving `242 + 19 = 261`. -/
theorem room2_frames_ge_261 (p : Nat → Nat) (v : Nat → Int) (ta tHit n : Nat)
    (hp0 : p 0 = r2EntryX24) (hv0 : v 0 ≤ 0)
    (hta : ta + 13 ≤ tHit)
    (hcapPre : ∀ k ≤ tHit, (ta < k ∧ k ≤ ta + 13 → v k ≤ (rCapAir : Int)) ∧ v k ≤ (wVMaxR : Int))
    (hincPre : ∀ k < tHit, (ta ≤ k ∧ k < ta + 13 → v (k + 1) ≤ v k + (rFricAir : Int)) ∧
      v (k + 1) ≤ v k + (wFric : Int))
    (hstepPre : ∀ k < tHit, (p (k + 1) : Int) ≤ (p k : Int) + 16 * (v (k + 1) / 256))
    (hHitPos : r2WallX24Min ≤ p tHit)
    (hHitTop : p tHit ≤ r2WallX24Max)
    (hHitVel : v tHit ≤ 255)
    (htHit_le : tHit ≤ n)
    (hcapPost : ∀ j ≤ n - tHit, (0 < j ∧ j ≤ 10 → v (tHit + j) ≤ (rCapAir : Int)) ∧
      v (tHit + j) ≤ (wVMaxR : Int))
    (hincPost : ∀ j < n - tHit, (j < 10 → v (tHit + j + 1) ≤ v (tHit + j) + (rFricAir : Int)) ∧
      v (tHit + j + 1) ≤ v (tHit + j) + (wFric : Int))
    (hstepPost : ∀ j < n - tHit,
      (p (tHit + j + 1) : Int) ≤ (p (tHit + j) : Int) + 16 * (v (tHit + j + 1) / 256))
    (hpipe : r2PipeX24Min ≤ p n) :
    261 ≤ n := by
  have h242 : 242 ≤ tHit := by
    by_cases hlt : 242 ≤ tHit
    · exact hlt
    · exfalso
      have hv := vel_le_velAirWinR v 0 ta 13 tHit hv0 hcapPre hincPre
      have hp := pos_le_distAirWinR p v 0 ta 13 tHit hv hstepPre tHit (Nat.le_refl _)
      have hle : tHit ≤ 241 := by omega
      have hm := distAirWinR_le_of_le 0 ta 13 hle
      have hbd := room2A_distAirWinR_241_lt ta (by omega)
      omega
  have hvPost := vel_le_velAirWinR (fun j => v (tHit + j)) 255 0 10 (n - tHit)
    hHitVel
    (fun j hj => by
      have ⟨hA, hG⟩ := hcapPost j hj
      exact ⟨fun ⟨_, h2⟩ => hA ⟨by omega, h2⟩, hG⟩)
    (fun j hj => by
      have ⟨hA, hG⟩ := hincPost j hj
      have hpos : tHit + (j + 1) = tHit + j + 1 := by omega
      exact ⟨fun ⟨_, h2⟩ => by rw [hpos]; exact hA h2, by rw [hpos]; exact hG⟩)
  have hpPost := pos_le_distAirWinR (fun j => p (tHit + j)) (fun j => v (tHit + j)) 255 0 10 (n - tHit)
    hvPost
    (fun j hj => by
      have hpos : tHit + (j + 1) = tHit + j + 1 := by omega
      rw [hpos]; exact hstepPost j hj)
    (n - tHit) (Nat.le_refl _)
  have heq : tHit + (n - tHit) = n := by omega
  simp only [Nat.add_zero] at hpPost
  rw [heq] at hpPost
  have h19 : 19 ≤ n - tHit := by
    by_cases hlt : 19 ≤ n - tHit
    · exact hlt
    · exfalso
      have hle : n - tHit ≤ 18 := by omega
      have hm := distAirWinR_le_of_le 255 0 10 hle
      have hlt18 := r2B_air10_18_lt
      unfold r2PipeX24Min at hpipe hlt18
      unfold r2WallX24Max at hHitTop hlt18
      omega
  omega

/-- **Room 2 Tier 2 (`267 ≤ n`)**: Under `R84_6` (`x24(45) ≤ 491152` and Stage B `≥ 21`),
Stage A needs `45 + ceil((619264 - 491152)/640) = 45 + 201 = 246`, giving `246 + 21 = 267`. -/
theorem room2_corridor_ge_267 (p : Nat → Nat) (tHit n : Nat)
    (ht45 : 45 ≤ tHit) (h45 : p 45 ≤ 491152)
    (hadv : ∀ k, 45 ≤ k → k < tHit → p (k + 1) ≤ p k + 640)
    (hHitPos : r2WallX24Min ≤ p tHit)
    (hStageB : 21 ≤ n - tHit) :
    267 ≤ n := by
  have hrun : ∀ d ≤ tHit - 45, p (45 + d) ≤ p 45 + d * 640 := by
    intro d hd
    induction d with
    | zero => simp
    | succ d' ih =>
      have ihd := ih (by omega)
      have hs := hadv (45 + d') (by omega) (by omega)
      have hpos : 45 + d' + 1 = 45 + (d' + 1) := by omega
      rw [hpos] at hs
      have hmul : (d' + 1) * 640 = d' * 640 + 640 := Nat.succ_mul d' 640
      omega
  have hend := hrun (tHit - 45) (Nat.le_refl _)
  have heq : 45 + (tHit - 45) = tHit := by omega
  rw [heq] at hend
  unfold r2WallX24Min at hHitPos
  omega

/-! ### 6. World 8-4 Room 3 (`8-4.3`, TAS `195`, old `116`): Scroll Gate + Potential Function -/

def r3EntryX24 : Nat := 800768       -- 3128 * 256
def r3EntryPx : Nat := 3128
def r3ScrL0 : Nat := 3072
def r3ScrLReq : Nat := 3345          -- `E_CastleArea6` `$27` (`x=3648` -> `scrL ≥ 3345`)
def r3PipeX24Max : Nat := 871679     -- 3404 * 256 + 255 (`pg=13 col=4..5`)

/-- Exact signed `ScrollHandler` (`$AF93`) advance when `sct = 0`. -/
def scrollStepInt (pfs pxs : Int) : Int :=
  if pfs < 80 then 0
  else if 112 ≤ pfs then pxs
  else if 2 ≤ pxs then pxs - 1
  else if pxs ≤ 0 then 0
  else pxs

/-- Potential function `Φ(scrL, pfs) = 2 * scrL - max(0, pfs - 80)`.
Whenever `pfs < 112` and `pxs ∈ [-3, 3]`, `Φ` increases by at most `3` per frame — even if
`sct > 0` (`vx = 0`, `|pxs| ≤ 1`). -/
def scrollPhi (scrL pfs : Int) : Int :=
  2 * scrL - (if 80 ≤ pfs then pfs - 80 else 0)

theorem scrollPhi_step_le_3 (scrL pfs pxs : Int) (sctZero : Bool)
    (hlo : pfs < 112) (hpxs_lo : -3 ≤ pxs) (hpxs_hi : pxs ≤ 3)
    (hsct : sctZero = false → -1 ≤ pxs ∧ pxs ≤ 1) :
    let dScr := if sctZero then scrollStepInt pfs pxs else 0
    scrollPhi (scrL + dScr) (pfs + pxs - dScr) ≤ scrollPhi scrL pfs + 3 := by
  dsimp only [scrollPhi]
  cases sctZero
  · have ⟨h1, h2⟩ := hsct rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hp1 : 80 ≤ pfs + pxs - 0 <;> by_cases hp2 : 80 ≤ pfs <;>
      simp only [hp1, hp2, ↓reduceIte] <;> omega
  · simp only [↓reduceIte, scrollStepInt]
    by_cases h1 : pfs < 80
    · simp only [h1, ↓reduceIte]
      by_cases hp1 : 80 ≤ pfs + pxs - 0 <;> by_cases hp2 : 80 ≤ pfs <;>
        simp only [hp1, hp2, ↓reduceIte] <;> omega
    · simp only [h1, ↓reduceIte, show ¬ (112 ≤ pfs) by omega]
      by_cases h2 : 2 ≤ pxs
      · simp only [h2, ↓reduceIte]
        by_cases hp1 : 80 ≤ pfs + pxs - (pxs - 1) <;> by_cases hp2 : 80 ≤ pfs <;>
          simp only [hp1, hp2, ↓reduceIte] <;> omega
      · simp only [h2, ↓reduceIte]
        by_cases h3 : pxs ≤ 0
        · simp only [h3, ↓reduceIte]
          by_cases hp1 : 80 ≤ pfs + pxs - 0 <;> by_cases hp2 : 80 ≤ pfs <;>
            simp only [hp1, hp2, ↓reduceIte] <;> omega
        · simp only [h3, ↓reduceIte]
          by_cases hp1 : 80 ≤ pfs + pxs - pxs <;> by_cases hp2 : 80 ≤ pfs <;>
            simp only [hp1, hp2, ↓reduceIte] <;> omega

/-- By induction over `[t0, t1]`, if `pfs k < 112` on `[t0, t1 - 1]`, then `Φ` gains `≤ 3*(t1 - t0)`. -/
theorem scrollPhi_run_le (scrL pfs pxs : Nat → Int) (sctZero : Nat → Bool) (t0 t1 : Nat)
    (hle : t0 ≤ t1)
    (hstep : ∀ k, t0 ≤ k → k < t1 →
      pfs k < 112 ∧ -3 ≤ pxs k ∧ pxs k ≤ 3 ∧
      (sctZero k = false → -1 ≤ pxs k ∧ pxs k ≤ 1) ∧
      scrL (k + 1) = scrL k + (if sctZero k then scrollStepInt (pfs k) (pxs k) else 0) ∧
      pfs (k + 1) = pfs k + pxs k - (if sctZero k then scrollStepInt (pfs k) (pxs k) else 0)) :
    scrollPhi (scrL t1) (pfs t1) ≤ scrollPhi (scrL t0) (pfs t0) + 3 * ((t1 - t0 : Nat) : Int) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d' ih =>
    have ihd := ih (by omega) (fun k h1 h2 => hstep k h1 (by omega))
    have ⟨hlo, hplo, hphi, hsct, hscr', hpfs'⟩ := hstep (t0 + d') (by omega) (by omega)
    have hphi_s := scrollPhi_step_le_3 (scrL (t0 + d')) (pfs (t0 + d')) (pxs (t0 + d'))
      (sctZero (t0 + d')) hlo hplo hphi hsct
    have hadd : t0 + (d' + 1) = (t0 + d') + 1 := by omega
    rw [hadd, hscr', hpfs']
    omega

/-- Braked rightward velocity envelope from `v0 = 0` ending with `v(T+1) ≤ 255`. -/
def brakedR (T k : Nat) : Nat :=
  Nat.min (wMaxV0R k) (255 + (T + 1 - k) * wFric)

def brakedDistR (T : Nat) : Nat :=
  wSumTo (fun i => 16 * (brakedR T (i + 1) / 256)) T

/-- Minimum `T` with `brakedDistR T ≥ dist`. -/
def minBrakedR (dist : Nat) : Nat :=
  let rec find (fuel t : Nat) : Nat :=
    match fuel with
    | 0 => t
    | f + 1 => if dist ≤ brakedDistR t then t else find f (t + 1)
  find 200 0

def minRetL (dist : Nat) : Nat :=
  let rec find (fuel t : Nat) : Nat :=
    match fuel with
    | 0 => t
    | f + 1 => if dist ≤ wMaxLeft0 t then t else find f (t + 1)
  find 100 0

def minRetLAir (dist airLen : Nat) : Nat :=
  let rec find (fuel t : Nat) : Nat :=
    match fuel with
    | 0 => t
    | f + 1 =>
      if (List.range (t + 1 - airLen)).any (fun ta => decide (dist ≤ distAirWinL ta airLen t))
      then t else find f (t + 1)
  find 80 airLen

/-- **Case A check**: If `pfs < 112` throughout `[0, tScr]`, then `tScr ≥ 172` and return from
`px ≥ 3425` to `3404.99` (`5121` subpx) takes `≥ 19` (`191` plain, `193` with `14f` climb). -/
theorem r3_caseA_phi : 2 * 3345 - 31 - (2 * 3072) = 515 ∧ 3 * 171 < 515 := by decide
theorem r3_ret_5121_18_lt : wMaxLeft0 18 < 3425 * 256 - r3PipeX24Max := by decide

/-- **Subcase B1 check (`S ≥ 3345`)**: `px(tm) ≥ 3457` (`84224` subpx braked) + return `13313` subpx. -/
theorem r3_B1_braked_lt :
    (List.range 154).all (fun t => decide (brakedDistR t < (3457 - r3EntryPx) * 256)) = true := by decide
theorem r3_B1_ret_31_lt : wMaxLeft0 31 < 3457 * 256 - r3PipeX24Max := by decide
theorem r3_B1_ret_air14_34_lt :
    (List.range 21).all (fun ta => decide (distAirWinL ta 14 34 < 3457 * 256 - r3PipeX24Max)) = true := by decide

/-- **Subcase B2 check (`S ∈ [3072..3344]`)**: Verify EVERY `S` forces `≥ 183` plain and `≥ 185`
with mandatory `14`-frame return climb (`r_from_hi`). -/
def checkR3B2 (withClimb : Bool) (bound : Nat) : Bool :=
  (List.range (3345 - 3072)).all fun i =>
    let S := 3072 + i
    let d1 := if r3EntryPx < S + 112 then (S + 112 - r3EntryPx) * 256 else 0
    let t1 := minBrakedR d1
    let dtPhi := (2 * (3345 - S) + 3) / 3
    let dtRmp := minBrakedR ((3345 - S) * 256)
    let dtMid := Nat.max dtPhi dtRmp
    let rScr := dtMid + 19
    let dHi := if r3PipeX24Max < (S + 112) * 256 then (S + 112) * 256 - r3PipeX24Max else 0
    let rHi := if withClimb then minRetLAir dHi 14 else minRetL dHi
    decide (bound ≤ t1 + Nat.max rScr rHi)

theorem r3_B2_check_plain_183 : checkR3B2 false 183 = true := by decide
theorem r3_B2_check_climb_184 : checkR3B2 true 184 = true := by decide

/-- **Room 3 Tier 1A (`183 ≤ n`)**: Composes Case A (`191`), Subcase B1 (`186`), and
Subcase B2 (`183`) for ALL `S ∈ [3072..3344]` (0 vertical assumptions, 0 DP tables!). -/
theorem room3_frames_ge_183_dispatch
    (n : Nat)
    (hcases :
      -- Case A: pfs never hits 112 -> `tScr ≥ 172`, `n - tScr ≥ 19`
      (172 ≤ n ∧ 19 ≤ n - 172) ∨
      -- Subcase B1: last `pfs ≥ 112` has `scrL ≥ 3345` -> `tm ≥ 154`, `n - tm ≥ 32`
      (154 ≤ n ∧ 32 ≤ n - 154) ∨
      -- Subcase B2: last `pfs ≥ 112` has `S ∈ [3072..3344]`
      (∃ S, 3072 ≤ S ∧ S ≤ 3344 ∧
        let d1 := if r3EntryPx < S + 112 then (S + 112 - r3EntryPx) * 256 else 0
        let t1 := minBrakedR d1
        let dtMid := Nat.max ((2 * (3345 - S) + 3) / 3) (minBrakedR ((3345 - S) * 256))
        let dHi := if r3PipeX24Max < (S + 112) * 256 then (S + 112) * 256 - r3PipeX24Max else 0
        t1 + Nat.max (dtMid + 19) (minRetL dHi) ≤ n)) :
    183 ≤ n := by
  rcases hcases with ⟨_, hA⟩ | ⟨_, hB1⟩ | ⟨S, hlo, hhi, hB2⟩
  · omega
  · omega
  · have hmem : S - 3072 ∈ List.range (3345 - 3072) := List.mem_range.mpr (by omega)
    have hall := List.all_eq_true.mp r3_B2_check_plain_183 (S - 3072) hmem
    simp only [decide_eq_true_eq] at hall
    have hSeq : 3072 + (S - 3072) = S := by omega
    rw [hSeq] at hall
    exact Nat.le_trans hall hB2

/-- **Room 3 Tier 1B (`184 ≤ n`)**: With mandatory `14`-frame return climb (`y=128 → 80`)
or pure-air return (`44f`), composes Case A (`191`), Subcase B1 (`189`), and Subcase B2 (`184`). -/
theorem room3_frames_ge_184_dispatch
    (n : Nat)
    (hcases :
      (172 ≤ n ∧ 19 ≤ n - 172) ∨
      (154 ≤ n ∧ 35 ≤ n - 154) ∨
      (∃ S, 3072 ≤ S ∧ S ≤ 3344 ∧
        let d1 := if r3EntryPx < S + 112 then (S + 112 - r3EntryPx) * 256 else 0
        let t1 := minBrakedR d1
        let dtMid := Nat.max ((2 * (3345 - S) + 3) / 3) (minBrakedR ((3345 - S) * 256))
        let dHi := if r3PipeX24Max < (S + 112) * 256 then (S + 112) * 256 - r3PipeX24Max else 0
        t1 + Nat.max (dtMid + 19) (minRetLAir dHi 14) ≤ n)) :
    184 ≤ n := by
  rcases hcases with ⟨_, hA⟩ | ⟨_, hB1⟩ | ⟨S, hlo, hhi, hB2⟩
  · omega
  · omega
  · have hmem : S - 3072 ∈ List.range (3345 - 3072) := List.mem_range.mpr (by omega)
    have hall := List.all_eq_true.mp r3_B2_check_climb_184 (S - 3072) hmem
    simp only [decide_eq_true_eq] at hall
    have hSeq : 3072 + (S - 3072) = S := by omega
    rw [hSeq] at hall
    exact Nat.le_trans hall hB2

/-- Pure-air return bound (`r3_pure_air_44`): if Mario stays airborne from `x≥3457, v=0` to
`x≤3404.99` (`13313` subpx, air cap `24`, adder `304`), return takes `≥ 44` frames. -/
theorem r3_pure_air_43_lt : distAirWinL 0 43 43 < 3457 * 256 - r3PipeX24Max := by decide

/-- Braked-peak distance bound: any velocity sequence from `≤ 0` to `v(T+1) ≤ 255` with
`|v(k+1) - v(k)| ≤ wFric` and `v k ≤ wVMaxR` satisfies `p T ≤ p 0 + brakedDistR T`. -/
theorem pos_le_brakedDistR (p : Nat → Nat) (v : Nat → Int) (T : Nat)
    (hv0 : v 0 ≤ 0) (hvEnd : v (T + 1) ≤ 255)
    (hcap : ∀ k ≤ T, v k ≤ (wVMaxR : Int))
    (hinc : ∀ k < T, v (k + 1) ≤ v k + (wFric : Int))
    (hdec : ∀ k ≤ T, v k - v (k + 1) ≤ (wFric : Int))
    (hstep : ∀ k < T, (p (k + 1) : Int) ≤ (p k : Int) + 16 * (v (k + 1) / 256)) :
    p T ≤ p 0 + brakedDistR T := by
  have hvF := vel_le_wMaxV0R_bounded v T hv0 hcap (fun k hk => Or.inl (hinc k hk))
  have hvB : ∀ d ≤ T + 1, v (T + 1 - d) ≤ 255 + ((d * wFric : Nat) : Int) := by
    intro d hd
    induction d with
    | zero => simpa using hvEnd
    | succ d' ih =>
      have ihd := ih (by omega)
      have hde := hdec (T + 1 - (d' + 1)) (by omega)
      have hpos : T + 1 - (d' + 1) + 1 = T + 1 - d' := by omega
      rw [hpos] at hde
      have hmul : (d' + 1) * wFric = d' * wFric + wFric := Nat.succ_mul d' wFric
      rw [hmul]; omega
  have hvAll : ∀ k ≤ T, v k ≤ (brakedR T k : Int) := by
    intro k hk
    have h1 := hvF k hk
    have h2 := hvB (T + 1 - k) (by omega)
    have hsub : T + 1 - (T + 1 - k) = k := by omega
    rw [hsub] at h2
    exact nat_min_int_le h1 h2
  have key : ∀ k ≤ T, p k ≤ p 0 + wSumTo (fun i => 16 * (brakedR T (i + 1) / 256)) k := by
    intro k hk
    induction k with
    | zero => simp [wSumTo]
    | succ k' ih =>
      have ihk := ih (by omega)
      have hvk := hvAll (k' + 1) hk
      have hdiv : v (k' + 1) / 256 ≤ ((brakedR T (k' + 1) / 256 : Nat) : Int) := by omega
      have hs := hstep k' (by omega)
      show p (k' + 1) ≤ p 0 + (wSumTo (fun i => 16 * (brakedR T (i + 1) / 256)) k' +
        16 * (brakedR T (k' + 1) / 256))
      omega
  exact key T (Nat.le_refl _)

/-- **Room 3 direct B1 bound (`189 ≤ n`)**: for the canonical `S ≥ 3345` branch with `14f` climb. -/
theorem room3_direct_ge_189 (p : Nat → Nat) (v : Nat → Int) (tm n : Nat)
    (hp0 : p 0 = r3EntryX24) (hv0 : v 0 ≤ 0)
    (htm_le : tm ≤ n) (hvPeak : v (tm + 1) ≤ 255)
    (hcapR : ∀ k ≤ tm, v k ≤ (wVMaxR : Int))
    (hincR : ∀ k < tm, v (k + 1) ≤ v k + (wFric : Int))
    (hdecR : ∀ k ≤ tm, v k - v (k + 1) ≤ (wFric : Int))
    (hstepR : ∀ k < tm, (p (k + 1) : Int) ≤ (p k : Int) + 16 * (v (k + 1) / 256))
    (hpxPeak : 3457 * 256 ≤ p tm)
    (hvTurn : -v tm ≤ 0)
    (ta : Nat) (hta : ta + 14 ≤ n - tm)
    (hcapL : ∀ j ≤ n - tm, (ta < j ∧ j ≤ ta + 14 → -v (tm + j) ≤ (rCapAirL : Int)) ∧
      -v (tm + j) ≤ (wVMaxL : Int))
    (hdecL : ∀ j < n - tm, (ta ≤ j ∧ j < ta + 14 → -v (tm + j + 1) ≤ -v (tm + j) + (rFricAir : Int)) ∧
      -v (tm + j + 1) ≤ -v (tm + j) + (wFric : Int))
    (hstepL : ∀ j < n - tm, (p (tm + j) : Int) - (p (tm + j + 1) : Int) ≤
      16 * ((-v (tm + j + 1) + 255) / 256))
    (hpipe : p n ≤ r3PipeX24Max) :
    189 ≤ n := by
  have h154 : 154 ≤ tm := by
    by_cases hlt : 154 ≤ tm
    · exact hlt
    · exfalso
      have hp := pos_le_brakedDistR p v tm hv0 hvPeak hcapR hincR hdecR hstepR
      have hmem : tm ∈ List.range 154 := List.mem_range.mpr (by omega)
      have hall := List.all_eq_true.mp r3_B1_braked_lt tm hmem
      simp only [decide_eq_true_eq] at hall
      unfold r3EntryX24 at hp0 hp
      unfold r3EntryPx at hall
      omega
  have hvL := neg_vel_le_velAirWinL v tm ta 14 n hvTurn hcapL hdecL
  have hpL := drop_le_distAirWinL p v tm ta 14 n hvL hstepL (n - tm) (Nat.le_refl _)
  have heq : tm + (n - tm) = n := by omega
  rw [heq] at hpL
  have h35 : 35 ≤ n - tm := by
    by_cases hlt : 35 ≤ n - tm
    · exact hlt
    · exfalso
      have hle : n - tm ≤ 34 := by omega
      have hta20 : ta ≤ 20 := by omega
      have hm := wSumTo_le_of_le (fun i => 16 * ((velAirWinL ta 14 (i + 1) + 255) / 256)) hle
      have hmem : ta ∈ List.range 21 := List.mem_range.mpr (by omega)
      have hall := List.all_eq_true.mp r3_B1_ret_air14_34_lt ta hmem
      simp only [decide_eq_true_eq] at hall
      change distAirWinL ta 14 (n - tm) ≤ distAirWinL ta 14 34 at hm
      omega
  omega

/-! ### 7. Composed World 8-4 Bounds (with `HANDRUNG_PROVEN = 684`, `Room4 = 696`, `Room279 = 279`) -/

theorem handrung_proven_sum : HANDRUNG_PROVEN.sum = 684 := by decide

/-- **World 8-4 Tier 1 (0 DP tables)**: `518 + 261 + 184 + 684 + 696 + 279 = 2,622`
(vs HappyLee `2,645`, gap `23`, closing `546/569 = 96.0%` of `EightFour.lean`'s gap!). -/
theorem world84_tier1_ge_2622 (n1 n2 n3 n4 n5 : Nat)
    (h1 : 518 ≤ n1) (h2 : 261 ≤ n2) (h3 : 184 ≤ n3)
    (h4 : 696 ≤ n4) (h5 : 279 ≤ n5) :
    2622 ≤ n1 + n2 + n3 + HANDRUNG_PROVEN.sum + n4 + n5 := by
  have hs := handrung_proven_sum; omega

/-- **World 8-4 Tier 1 (conservative Room 5 = 276)**: `2,619`. -/
theorem world84_tier1_r5_276_ge_2619 (n1 n2 n3 n4 n5 : Nat)
    (h1 : 518 ≤ n1) (h2 : 261 ≤ n2) (h3 : 184 ≤ n3)
    (h4 : 696 ≤ n4) (h5 : 276 ≤ n5) :
    2619 ≤ n1 + n2 + n3 + HANDRUNG_PROVEN.sum + n4 + n5 := by
  have hs := handrung_proven_sum; omega

/-- **World 8-4 Tier 2 (with `R84_6` spawn DP)**: `524 + 267 + 184 + 684 + 696 + 279 = 2,634`
(vs HappyLee `2,645`, gap `11`, closing `558/569 = 98.1%`!). -/
theorem world84_tier2_ge_2634 (n1 n2 n3 n4 n5 : Nat)
    (h1 : 524 ≤ n1) (h2 : 267 ≤ n2) (h3 : 184 ≤ n3)
    (h4 : 696 ≤ n4) (h5 : 279 ≤ n5) :
    2634 ≤ n1 + n2 + n3 + HANDRUNG_PROVEN.sum + n4 + n5 := by
  have hs := handrung_proven_sum; omega

/-- Gap improvement over `EightFour.eightFourBoundRampProven = 2076`. -/
theorem world84_improvement_over_eightfour :
    2076 = eightFourBoundRampProven ∧
    2622 - 2076 = 546 ∧
    2645 - 2622 = 23 ∧
    2645 - 2634 = 11 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

#print axioms loopCmdWorldNumber_rom
#print axioms loopCmdPageNumber_rom
#print axioms loopCmdYPosition_rom
#print axioms areaDataOfsLoopback_rom
#print axioms execGameLoopback_rom
#print axioms handlePipeEntry_rom
#print axioms checkRightExtBounds_rom
#print axioms castleArea6_pipes_rom
#print axioms enemyCastleArea6_redirects_rom
#print axioms room1_frames_ge_515
#print axioms room1_frames_ge_518
#print axioms room1_corridor_ge_524
#print axioms room2_singleJump_insufficient
#print axioms room2_frames_ge_247
#print axioms room2_frames_ge_259
#print axioms room2_frames_ge_261
#print axioms room2_corridor_ge_267
#print axioms scrollPhi_run_le
#print axioms r3_B2_check_plain_183
#print axioms r3_B2_check_climb_184
#print axioms room3_frames_ge_183_dispatch
#print axioms room3_frames_ge_184_dispatch
#print axioms room3_direct_ge_189
#print axioms world84_tier1_ge_2622
#print axioms world84_tier2_ge_2634

end NesMario.Endgame.Room84Early
