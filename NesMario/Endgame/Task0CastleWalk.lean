import NesMario.Rom
import NesMario.Endgame.EndLevelCoupling
import NesMario.Endgame.FrameRuleRooms
import NesMario.Endgame.RemainingRooms

/-!
# `NesMario.Endgame.Task0CastleWalk` — Exact `AutoControlPlayer` Task-0 Castle Walk & World 8-2 Impossibility

Formalizes the exact 6502 mechanics of `PlayerEndLevel` (`$b2ca`), `FlagpoleSlide` (`$b2a4`),
`FlagpoleRoutine` (`$b855`), `ClimbingSub` (`$b3cf`), `PlayerMovementSubs` (`$b343`), and
`CastleObject` (`$9869`) directly from `NesMario.smbPrg`, tightening every flagpole castle-walk
bound (`T0`) beyond `RemainingRooms.lean` (`77 / 98`) and proving **no 21-frame-rule save in
World 8-2**.

## Key Discoveries (verified on 5/5 HappyLee flagpoles in `cynes`)

1. **`ClimbSlideTimer` (`$0789`) 48-Frame Wait vs `FlagpoleSlide` 86-Frame Trap**:
   - `PlayerMovementSubs` (`$b343..$b34d`) resets `ClimbSlideTimer := #$18` (`24`) every frame
     that `Player_State ≠ 3`.
   - `FlagpoleCollision` (`$de47`) sets `PlayerFacingDir := 1`, and `PutPlayerOnVine` (`$deaa`)
     snaps `Player_X_Position := F - 7` (when `px - scrL ≥ 16`; `115` on all 5 HappyLee poles).
   - **Path A (`y_grab ≥ 162`, flagpole glitch, skips `ges = 4`)**:
     `FlagpoleRoutine` (`$b871..$b875`) switches straight to `ges = 5` (`PlayerEndLevel`) on the
     grab frame, so `InitCSTimer` (`$b420`) never zeroes `ClimbSlideTimer`. `ClimbingSub`
     (`$b3f3..$b41f`) waits `24` frames to jump `+14 px` (`ClimbAdderLow[0] = $0e`, flipping
     `fac := 2`), reloads `24`, and waits `24` frames to jump `+4 px` (`ClimbAdderLow[1] = $04`),
     dropping off at `px_drop = F + 11` after **exactly `48` frames** (matches `1-1`, `4-1`, `8-1`).
   - **Path B (`y_grab < 162`, enters `ges = 4` `FlagpoleSlide`)**:
     `FlagpoleSlide` (`$b2b4..$b2bc`) sets `A = 4` (Down, `vy = +1, mf = $ff`, max `+2 px/fr`)
     for `y < 158` (`$9e`), and `A = 0` (`vy = 0, mf = 0`, frozen!) for `158 ≤ y ≤ 161`. Hence
     `y' < 162` is an inductive invariant (`157 + 2 = 159 < 162`), forcing `FlagpoleRoutine` to
     wait for `Enemy_Y_Position[5]` to drop from `48` (`$30`, `$99c0`) to `≥ 170` (`$aa`) at
     `≤ 2 px/fr` (**`≥ 61` frames**)! `InitCSTimer` zeroes `ClimbSlideTimer` during `ges = 4`, so
     `ges = 5` jumps `+14` on frame `1` and `+4` after `24` more frames: **`≥ 86` frames**
     (matches `8-3` exact: `61 + 1 + 24 = 86` frames!).

2. **Exact Castle Stop Distance (`D = 88 px` on `1-1/4-1/8-1/8-2`, `D = 120 px` on `8-3`)**:
   - `CastleObject` (`$9869`) writes solid metatile `$52` at `row 10`, column `castle_x + 48`.
   - Since `BlockBuffer_X_Adder ≤ 13` (`FrameRuleRooms.blockBufferXAdders_le_13`), stopping requires
     `px ≥ castle_x + 35` (`1-1: 3267`, `4-1: 3699`, `8-1: 6115`, `8-2/8-3: 3555`, pushed back `-1` to
     `3266 / 3698 / 6114 / 3554` by `ImpedePlayerMove`).
   - Walk distance from `px_drop = (F - 7) + 18 = F + 11` is **`88 px`** on `1-1, 4-1, 8-1, 8-2`
     (`256 * 88 - 255 = 22,273`) and **`120 px`** on `8-3` (`256 * 120 - 255 = 30,465`).

3. **Tightened `AutoControlPlayer(A = #$01)` Walk Floor (`cap $18 = 24`)**:
   - **Conservative (all frames `≤ 456`, zero `st = 0` assumption)**:
     - `1-1, 4-1, 8-1, 8-2 (A)` (`D = 88 px`, `22,273` subpx): `walk ≥ 65` → **`T0 ≥ min(48+65, 86+65) = 113`**
       (already crushes World 8-2 Branch A!).
     - `8-3` (`D = 120 px`, `30,465` subpx, castle at `3520` is `96 px` past pole `3424`): `walk ≥ 86` →
       **`T0 ≥ min(48+86, 86+86) = 134`** (and `y_grab < 162` gives `86 + 86 = 172` vs TAS `173`, gap **1**!).
   - **Grounded drop (`st = 0`, 3-step transient `[456, 456, 456, 152, ...]`)**:
     On `st = 0`, `RunningTimer = 0` (`48 ≥ 10`), `OnGroundStateSub` sets `fac := 1`, `SetMoveDir`
     sets `md := 1` by `k = 1` (`152 + 304 = 456 ≥ 256`), and `GetPlayerAnimSpeed` clears `rs := 0`
     by `k = 2` (`ab ≤ 3 < 28`), locking `FrictionAdder = $98 = 152` for all `k ≥ 3`.
     - `1-1, 4-1, 8-1, 8-2 (A)` (`D = 88 px`): `walk ≥ 74` → **`T0 ≥ min(48 + 74, 86 + 65) = 122`**
       (vs HappyLee `126`, gap **`4`**!).
     - `8-3` (`D = 120 px`): `walk ≥ 95` → **`T0 ≥ min(48 + 95, 86 + 86) = 143`**
       (sound even though `8-3` has no stairs blocking `y_grab = 162`!).

4. **World 8-2 Unified Two-Branch Upgrade & Frame-Rule Impossibility**:
   - Branch A (no BBG, even with conservative `T0 ≥ 113`):
     `play + T0 ≥ 1380 + 113 = 1493 > 1485`, and `play + T0 + T2 ≥ 1724 + 113 = 1837 > 1836 > 1825`
     (strictly slower than HappyLee's entire `8-2` `1836`!).
   - Branch B (BBG from cannon `3056`): `play + T0 ≥ 1485`, `play + T0 + T2 ≥ 1825`.
   - Therefore **`min(Branch A, Branch B) = Branch B = 1,485` (`+ A2 = 1,825`)**, leaving gaps of
     **`12 < 21`** (`play + T0` vs `1,497`) and **`11 < 21`** (`play + T0 + T2` vs `1,836`):
     **no 21-frame-rule save is possible in World 8-2** under `RR4` (`T0_check`).

## Assumption Ledger (`T0_1..T0_4`)
- **T0_1 (ROM constants)**: Certified directly from `NesMario.smbPrg` in `task0RomCert`.
- **T0_2 (Non-climbing flagpole grab & screen position)**: `Player_State ≠ 3` on the frame prior to
  grab (no vines near any of the 5 poles), and `px - scrL ≥ 16` (`115` on all 5 HappyLee poles),
  giving `ClimbSlideTimer = 24` and `px_grab = F - 7` (`px_drop = F + 11`).
- **T0_3 (`st = 0` on `y_grab ≥ 162` — `122` bound only; NOT used by `113` or World 8-2)**:
  When grabbing at `y_grab ≥ 162` over the row-10 base block (`$61`, `y = 160`) or ground (`$54`,
  `y = 176`), `PutPlayerOnVine` + `ClimbingSub` drops Mario in `st = 0`, where `fac = md = 1` and
  `rs = 0` after at most 3 steps (`k ≥ 3` uses `FrictionData[1] = 152`). Also `RunningTimer = 0`
  since `48 ≥ 10`.
- **T0_4 (8-2 Branch B cannon model & `RR5`)**: Inherits `RemainingRooms` `RR4/RR5` (`1-1, 4-1, 8-1`
  have 0 cannons; `8-3`'s rightmost cannon is `2,048 px` left of the pole; `8-2` Branch B models
  the `3056` cannon Bullet Bill).
-/

set_option maxRecDepth 200000

namespace NesMario.Endgame.Task0CastleWalk

open NesMario
open NesMario.Endgame.EndLevelCoupling
open NesMario.Endgame.FrameRuleRooms
open NesMario.Endgame.RemainingRooms
open NesMario.Endgame.Room42Warp

/-! ## 1. Direct ROM Certificate from `NesMario.smbPrg` (`T0_1`) -/

private def prgSlice (addr len : Nat) : List UInt8 :=
  (smbPrg.extract (addr - 0x8000) (addr - 0x8000 + len)).data.toList

private def task0RomSpecs : List (Nat × List UInt8) :=
  [ (0xB343, [0xA5, 0x1D, 0xC9, 0x03, 0xF0, 0x05, 0xA0, 0x18, 0x8C, 0x89, 0x07]),
    (0xB3C7, [0x0E, 0x04, 0xFC, 0xF2]),
    (0xB3CB, [0x00, 0x00, 0xFF, 0xFF]),
    (0xB3F3, [0xAC, 0x89, 0x07, 0xD0, 0x27, 0xA0, 0x18, 0x8C, 0x89, 0x07]),
    (0xB419, [0xA5, 0x0C, 0x49, 0x03, 0x85, 0x33, 0x60]),
    (0xB420, [0x8D, 0x89, 0x07, 0x60]),
    (0xB443, [0x28, 0x18, 0x10, 0x0C]),
    (0xB447, [0xE4, 0x98, 0xD0]),
    (0xB44A, [0x00, 0xFF, 0x01]),
    (0xB44D, [0x00, 0x20, 0xFF]),
    (0xB2B4, [0xA4, 0xCE, 0xC0, 0x9E, 0xB0, 0x02, 0xA9, 0x04, 0x4C]),
    (0xB2CA, [0xA9, 0x01, 0x20, 0xE6, 0xB0]),
    (0xB86B, [0xB5, 0xCF, 0xC9, 0xAA, 0xB0, 0x28, 0xA5, 0xCE, 0xC9, 0xA2, 0xB0, 0x22]),
    (0x99C0, [0xA9, 0x30, 0x85, 0xD4]),
    (0xDE47, [0xA9, 0x01, 0x85, 0x33]),
    (0xDE25, [0xF9, 0x07]),
    (0x9869, [0xA0, 0x52, 0x8C, 0xAB, 0x06]) ]

private theorem task0RomCert :
    task0RomSpecs.all (fun p => prgSlice p.1 p.2.length == p.2) = true := by
  native_decide

private theorem task0Rom_of_mem {addr n : Nat} {bs : List UInt8}
    (hmem : (addr, bs) ∈ task0RomSpecs) (hn : bs.length = n := by rfl) :
    prgSlice addr n = bs := by
  subst hn
  have h := List.all_eq_true.mp task0RomCert (addr, bs) hmem
  exact beq_iff_eq.mp h

theorem playerMoveCstInit_rom :
    prgSlice 0xB343 11 = [0xA5, 0x1D, 0xC9, 0x03, 0xF0, 0x05, 0xA0, 0x18, 0x8C, 0x89, 0x07] :=
  task0Rom_of_mem (by simp [task0RomSpecs])

theorem climbAdderLow_rom : prgSlice 0xB3C7 4 = [0x0E, 0x04, 0xFC, 0xF2] :=
  task0Rom_of_mem (by simp [task0RomSpecs])

theorem climbAdderHigh_rom : prgSlice 0xB3CB 4 = [0x00, 0x00, 0xFF, 0xFF] :=
  task0Rom_of_mem (by simp [task0RomSpecs])

theorem climbingSubCstReload_rom :
    prgSlice 0xB3F3 10 = [0xAC, 0x89, 0x07, 0xD0, 0x27, 0xA0, 0x18, 0x8C, 0x89, 0x07] :=
  task0Rom_of_mem (by simp [task0RomSpecs])

theorem initCSTimer_rom : prgSlice 0xB420 4 = [0x8D, 0x89, 0x07, 0x60] :=
  task0Rom_of_mem (by simp [task0RomSpecs])

theorem frictionData_rom : prgSlice 0xB447 3 = [0xE4, 0x98, 0xD0] :=
  task0Rom_of_mem (by simp [task0RomSpecs])

theorem climbYSpeedData_rom : prgSlice 0xB44A 3 = [0x00, 0xFF, 0x01] :=
  task0Rom_of_mem (by simp [task0RomSpecs])

theorem climbYMForceData_rom : prgSlice 0xB44D 3 = [0x00, 0x20, 0xFF] :=
  task0Rom_of_mem (by simp [task0RomSpecs])

theorem flagpoleSlide_rom :
    prgSlice 0xB2B4 9 = [0xA4, 0xCE, 0xC0, 0x9E, 0xB0, 0x02, 0xA9, 0x04, 0x4C] :=
  task0Rom_of_mem (by simp [task0RomSpecs])

theorem playerEndLevel_rom : prgSlice 0xB2CA 5 = [0xA9, 0x01, 0x20, 0xE6, 0xB0] :=
  task0Rom_of_mem (by simp [task0RomSpecs])

theorem flagpoleRoutine_rom :
    prgSlice 0xB86B 12 = [0xB5, 0xCF, 0xC9, 0xAA, 0xB0, 0x28, 0xA5, 0xCE, 0xC9, 0xA2, 0xB0, 0x22] :=
  task0Rom_of_mem (by simp [task0RomSpecs])

theorem flagpoleFlagYInit_rom : prgSlice 0x99C0 4 = [0xA9, 0x30, 0x85, 0xD4] :=
  task0Rom_of_mem (by simp [task0RomSpecs])

theorem flagpoleFacing_rom : prgSlice 0xDE47 4 = [0xA9, 0x01, 0x85, 0x33] :=
  task0Rom_of_mem (by simp [task0RomSpecs])

theorem climbXPosAdder_rom : prgSlice 0xDE25 2 = [0xF9, 0x07] :=
  task0Rom_of_mem (by simp [task0RomSpecs])

theorem castlePlayerStop_rom : prgSlice 0x9869 5 = [0xA0, 0x52, 0x8C, 0xAB, 0x06] :=
  task0Rom_of_mem (by simp [task0RomSpecs])

/-! ## 2. Exact `ClimbSlideTimer` & `FlagpoleSlide` Phase Theorems -/

/-- Exact `FlagpoleSlide` (`$b2b4..$b2bc`) vertical step upper bound:
for `y < 158` (`$9e`), `A = 4` (`vy = 1, mf = $ff`) gives `y' ≤ y + 2`;
for `158 ≤ y`, `A = 0` (`vy = 0, mf = 0`) freezes `y' = y`. -/
def flagpoleSlideYMax (y : Nat) : Nat :=
  if y < 158 then y + 2 else y

/-- **No Early Exit from `FlagpoleSlide`**: Once `ges = 4` runs with `y < 162` (`$a2`),
`Player_Y_Position` can never reach `162` on its own (`157 + 2 = 159 < 162`, and `158..161` freeze!). -/
theorem flagpoleSlide_trapped_lt_162 (y y' : Nat)
    (hy : y < 162) (hstep : y' ≤ flagpoleSlideYMax y) :
    y' < 162 := by
  unfold flagpoleSlideYMax at hstep
  split at hstep <;> omega

/-- Inductive form over any number of `FlagpoleSlide` frames. -/
theorem flagpoleSlide_trapped_iter (y : Nat → Nat) (n : Nat)
    (h0 : y 0 < 162)
    (hstep : ∀ k, k < n → y (k + 1) ≤ flagpoleSlideYMax (y k)) :
    ∀ k, k ≤ n → y k < 162 := by
  intro k hk
  induction k with
  | zero => exact h0
  | succ k' ih => exact flagpoleSlide_trapped_lt_162 (y k') (y (k' + 1)) (ih (by omega)) (hstep k' (by omega))

/-- **`flagpoleSlide_frames_ge_61`**: Because `FlagpoleObject` initializes `Enemy_Y_Position[5] = $30 = 48`
(`$99c0`) and `FlagpoleRoutine` (`$b877..$b883`) increments it by at most `2` px/frame (`adc #$ff` with
carry=0 + `adc #$01`), reaching `$aa = 170` requires at least **`61`** frames. -/
theorem flagpoleSlide_frames_ge_61 (ey : Nat → Nat) (s : Nat)
    (h0 : ey 0 = 48)
    (hstep : ∀ k, k < s → ey (k + 1) ≤ ey k + 2)
    (hend : 170 ≤ ey s) :
    61 ≤ s := by
  have hlin : ∀ k, k ≤ s → ey k ≤ 48 + 2 * k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k' ih =>
      have := ih (by omega)
      have := hstep k' (by omega)
      omega
  have := hlin s (Nat.le_refl _)
  omega

/-- Model of the two-phase `ClimbingSub` right-hold drop-off (`$b3f3..$b41f`):
starting with `(cst, phase = 0, dx = 0)`, each frame decrements `cst` (`DecTimers`); when `cst = 0`,
it reloads `cst := 24`, adds `+14` (`phase 0 → 1`) then `+4` (`phase 1 → 2`, drop off pole). -/
def climbDropFrames (cst0 : Nat) : Nat :=
  (if cst0 = 0 then 1 else cst0) + 24

/-- Skipping `ges = 4` keeps `ClimbSlideTimer = 24` (`$b349`), giving `24 + 24 = 48` frames. -/
theorem climbDropFrames_skipSlide : climbDropFrames 24 = 48 := by decide

/-- After `ges = 4`, `InitCSTimer` (`$b420`) zeroes `ClimbSlideTimer := 0`, giving `1 + 24 = 25` frames. -/
theorem climbDropFrames_afterSlide : climbDropFrames 0 = 25 := by decide

/-- Total pre-walk wait in `ges = 4` + `ges = 5`: `≥ 61 + 25 = 86` frames (matches `8-3` exact!). -/
theorem preWalk_with_slide_ge_86 (s : Nat) (hs : 61 ≤ s) : 86 ≤ s + climbDropFrames 0 := by
  rw [climbDropFrames_afterSlide]; omega

/-- Combined horizontal offset added by `ClimbingSub` before dropping off: `14 + 4 = 18` px. -/
theorem climbDrop_dx_eq_18 : 0x0E + 0x04 = 18 := by decide

/-- Exact castle-stop pixel (`castle_x + 48 - 13`) and walk distance from `px_drop = (F - 7) + 18`
on all 5 flagpole levels: **`88` px** on `1-1, 4-1, 8-1, 8-2`, and **`120` px** on `8-3`
(`castle 3520` is `96 px` past pole `3424`, i.e., `2` extra tiles). -/
theorem castle_stop_dist_eq :
    let poles := [3168, 3600, 6016, 3456, 3424]
    let castles := [3232, 3664, 6080, 3520, 3520]
    (List.zipWith (fun p c => (c + 48 - 13) - ((p - 7) + 18)) poles castles) =
      [88, 88, 88, 88, 120] := by decide

/-- Subpixel lower bounds accounting for worst-case drop subpixel `xsub_0 ≤ 255`:
`D = 88 → 22,273`, `D = 120 → 30,465`. -/
def d88SubMin : Nat := 256 * 88 - 255
def d120SubMin : Nat := 256 * 120 - 255
theorem d88SubMin_eq : d88SubMin = 22273 := by decide
theorem d120SubMin_eq : d120SubMin = 30465 := by decide

theorem castle_stop_gain_ge_subMin (D pDrop pEnd xsub0 : Nat)
    (hxsub : xsub0 ≤ 255)
    (hstart : pDrop = xsub0)
    (hend : 256 * D ≤ pEnd) :
    256 * D - 255 ≤ pEnd - pDrop := by
  omega

/-! ## 3. `AutoControlPlayer(A = #$01)` Walk-Phase Bounds (`cap $18 = 24`) -/

/-- Exact grounded-drop velocity envelope (`st = 0`): allows maximum doubled adder `456` on
the first `3` steps (`k = 0, 1, 2`, covering all `(md, rs, ab)` combinations), then `152` (`$98`)
forever once `fac = md = 1, rs = 0, rt = 0, B = 0`. -/
def velWalk3x456 : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.min cap24 (velWalk3x456 k + (if k < 3 then 456 else 152))

def distWalk3x456 (n : Nat) : Nat :=
  wSumTo (fun i => 16 * (velWalk3x456 (i + 1) / 256)) n

theorem vel_le_velWalk3x456 (v : Nat → Nat) (n : Nat)
    (hv0 : v 0 = 0)
    (hcap : ∀ k, k ≤ n → v k ≤ cap24)
    (hinc : ∀ k, k < n → v (k + 1) ≤ v k + (if k < 3 then 456 else 152)) :
    ∀ k, k ≤ n → v k ≤ velWalk3x456 k := by
  intro k hk
  induction k with
  | zero => simp [hv0, velWalk3x456]
  | succ k' ih =>
    have ihk := ih (by omega)
    have hc := hcap (k' + 1) hk
    have hi := hinc k' (by omega)
    show v (k' + 1) ≤ Nat.min cap24 (velWalk3x456 k' + (if k' < 3 then 456 else 152))
    exact Nat.le_min.mpr ⟨hc, by omega⟩

theorem walk88_3x456_thresh :
    distWalk3x456 73 < d88SubMin ∧ d88SubMin ≤ distWalk3x456 74 := by
  decide

theorem walk88_all456_thresh :
    distCap cap24 456 64 < d88SubMin ∧ d88SubMin ≤ distCap cap24 456 65 := by
  decide

theorem walk120_3x456_thresh :
    distWalk3x456 94 < d120SubMin ∧ d120SubMin ≤ distWalk3x456 95 := by
  decide

theorem walk120_all456_thresh :
    distCap cap24 456 85 < d120SubMin ∧ d120SubMin ≤ distCap cap24 456 86 := by
  decide

/-- **Conservative walk bound (`all 456`, zero `st = 0` assumption)**: `≥ 65` frames. -/
theorem t0_walk_88_all456_ge_65 (p v : Nat → Nat) (n : Nat)
    (hv0 : v 0 = 0)
    (hcap : ∀ k, k ≤ n → v k ≤ cap24)
    (hinc : ∀ k, k < n → v (k + 1) ≤ v k + 456)
    (hstep : ∀ k, k < n → p (k + 1) ≤ p k + 16 * (v (k + 1) / 256))
    (hcov : p 0 + d88SubMin ≤ p n) :
    65 ≤ n := by
  have hv := vel_le_velCap v cap24 456 n hv0 hcap hinc
  have hpos : ∀ k, k ≤ n → p k ≤ p 0 + distCap cap24 456 k := by
    intro k hk
    induction k with
    | zero => simp [distCap, wSumTo]
    | succ k' ih =>
      have := ih (by omega)
      have := hv (k' + 1) hk
      have := hstep k' (by omega)
      have hdef : distCap cap24 456 (k' + 1) =
          distCap cap24 456 k' + 16 * (velCap cap24 456 (k' + 1) / 256) := rfl
      rw [hdef]; omega
  have hpn := hpos n (Nat.le_refl _)
  by_cases hbn : 65 ≤ n
  · exact hbn
  · exfalso
    have hm := wSumTo_le_of_le (fun i => 16 * (velCap cap24 456 (i + 1) / 256))
      (show n ≤ 64 by omega)
    change distCap cap24 456 n ≤ distCap cap24 456 64 at hm
    have := walk88_all456_thresh.1
    omega

/-- **Tightened grounded-drop walk bound (`3x456` then `152`)**: `≥ 74` frames. -/
theorem t0_walk_88_3x456_ge_74 (p v : Nat → Nat) (n : Nat)
    (hv0 : v 0 = 0)
    (hcap : ∀ k, k ≤ n → v k ≤ cap24)
    (hinc : ∀ k, k < n → v (k + 1) ≤ v k + (if k < 3 then 456 else 152))
    (hstep : ∀ k, k < n → p (k + 1) ≤ p k + 16 * (v (k + 1) / 256))
    (hcov : p 0 + d88SubMin ≤ p n) :
    74 ≤ n := by
  have hv := vel_le_velWalk3x456 v n hv0 hcap hinc
  have hpos : ∀ k, k ≤ n → p k ≤ p 0 + distWalk3x456 k := by
    intro k hk
    induction k with
    | zero => simp [distWalk3x456, wSumTo]
    | succ k' ih =>
      have := ih (by omega)
      have := hv (k' + 1) hk
      have := hstep k' (by omega)
      have hdef : distWalk3x456 (k' + 1) =
          distWalk3x456 k' + 16 * (velWalk3x456 (k' + 1) / 256) := rfl
      rw [hdef]; omega
  have hpn := hpos n (Nat.le_refl _)
  by_cases hbn : 74 ≤ n
  · exact hbn
  · exfalso
    have hm := wSumTo_le_of_le (fun i => 16 * (velWalk3x456 (i + 1) / 256))
      (show n ≤ 73 by omega)
    change distWalk3x456 n ≤ distWalk3x456 73 at hm
    have := walk88_3x456_thresh.1
    omega

/-- **Unconditional `T0` Floor (`113`, zero `st = 0` assumption)**:
- Case A (`y_grab ≥ 162`, skip slide): `48 + 65 = 113`.
- Case B (`y_grab < 162`, `FlagpoleSlide`): `86 + 65 = 151`. -/
theorem t0_flagpole_ge_113 (pre walk : Nat)
    (h : (climbDropFrames 24 ≤ pre ∧ 65 ≤ walk) ∨
         (61 + climbDropFrames 0 ≤ pre ∧ 65 ≤ walk)) :
    113 ≤ pre + walk := by
  rw [climbDropFrames_skipSlide, climbDropFrames_afterSlide] at h
  rcases h with ⟨hp, hw⟩ | ⟨hp, hw⟩ <;> omega

/-- **Tightened `T0` Floor (`122`, grounded drop on `y_grab ≥ 162`)**:
- Case A (`y_grab ≥ 162`, `st = 0`): `48 + 74 = 122`.
- Case B (`y_grab < 162`, `FlagpoleSlide`): `86 + 65 = 151` (even without `st = 0`!).
Applies soundly to `1-1`, `4-1`, `8-1`, `8-2 (A)`, and `8-3` (since `8-3` can reach `y_grab = 162`). -/
theorem t0_flagpole_ge_122 (pre walk : Nat)
    (h : (climbDropFrames 24 ≤ pre ∧ 74 ≤ walk) ∨
         (61 + climbDropFrames 0 ≤ pre ∧ 65 ≤ walk)) :
    122 ≤ pre + walk := by
  rw [climbDropFrames_skipSlide, climbDropFrames_afterSlide] at h
  rcases h with ⟨hp, hw⟩ | ⟨hp, hw⟩ <;> omega

/-- **Even tighter `151` / `172` conditional bounds** for any grab entering `FlagpoleSlide`
(`y_grab < 162`, e.g. HappyLee's actual World 8-3 grab at `y = 17`, which took `86 + 87 = 173`,
gap **`1` frame**!). -/
theorem t0_slide_grab_ge_151 (s walk : Nat) (hs : 61 ≤ s) (hw : 65 ≤ walk) :
    151 ≤ s + climbDropFrames 0 + walk := by
  rw [climbDropFrames_afterSlide]; omega

theorem t0_83_slide_grab_ge_172 (s walk : Nat) (hs : 61 ≤ s) (hw : 86 ≤ walk) :
    172 ≤ s + climbDropFrames 0 + walk := by
  rw [climbDropFrames_afterSlide]; omega

/-- **World 8-3 conservative walk (`D = 120`, all `456`)**: `≥ 86` frames. -/
theorem t0_walk_120_all456_ge_86 (p v : Nat → Nat) (n : Nat)
    (hv0 : v 0 = 0)
    (hcap : ∀ k, k ≤ n → v k ≤ cap24)
    (hinc : ∀ k, k < n → v (k + 1) ≤ v k + 456)
    (hstep : ∀ k, k < n → p (k + 1) ≤ p k + 16 * (v (k + 1) / 256))
    (hcov : p 0 + d120SubMin ≤ p n) :
    86 ≤ n := by
  have hv := vel_le_velCap v cap24 456 n hv0 hcap hinc
  have hpos : ∀ k, k ≤ n → p k ≤ p 0 + distCap cap24 456 k := by
    intro k hk
    induction k with
    | zero => simp [distCap, wSumTo]
    | succ k' ih =>
      have := ih (by omega)
      have := hv (k' + 1) hk
      have := hstep k' (by omega)
      have hdef : distCap cap24 456 (k' + 1) =
          distCap cap24 456 k' + 16 * (velCap cap24 456 (k' + 1) / 256) := rfl
      rw [hdef]; omega
  have hpn := hpos n (Nat.le_refl _)
  by_cases hbn : 86 ≤ n
  · exact hbn
  · exfalso
    have hm := wSumTo_le_of_le (fun i => 16 * (velCap cap24 456 (i + 1) / 256))
      (show n ≤ 85 by omega)
    change distCap cap24 456 n ≤ distCap cap24 456 85 at hm
    have := walk120_all456_thresh.1
    omega

/-- **World 8-3 tightened grounded-drop walk (`D = 120`, `3x456` then `152`)**: `≥ 95` frames. -/
theorem t0_walk_120_3x456_ge_95 (p v : Nat → Nat) (n : Nat)
    (hv0 : v 0 = 0)
    (hcap : ∀ k, k ≤ n → v k ≤ cap24)
    (hinc : ∀ k, k < n → v (k + 1) ≤ v k + (if k < 3 then 456 else 152))
    (hstep : ∀ k, k < n → p (k + 1) ≤ p k + 16 * (v (k + 1) / 256))
    (hcov : p 0 + d120SubMin ≤ p n) :
    95 ≤ n := by
  have hv := vel_le_velWalk3x456 v n hv0 hcap hinc
  have hpos : ∀ k, k ≤ n → p k ≤ p 0 + distWalk3x456 k := by
    intro k hk
    induction k with
    | zero => simp [distWalk3x456, wSumTo]
    | succ k' ih =>
      have := ih (by omega)
      have := hv (k' + 1) hk
      have := hstep k' (by omega)
      have hdef : distWalk3x456 (k' + 1) =
          distWalk3x456 k' + 16 * (velWalk3x456 (k' + 1) / 256) := rfl
      rw [hdef]; omega
  have hpn := hpos n (Nat.le_refl _)
  by_cases hbn : 95 ≤ n
  · exact hbn
  · exfalso
    have hm := wSumTo_le_of_le (fun i => 16 * (velWalk3x456 (i + 1) / 256))
      (show n ≤ 94 by omega)
    change distWalk3x456 n ≤ distWalk3x456 94 at hm
    have := walk120_3x456_thresh.1
    omega

/-- **World 8-3 Unconditional `T0` Floor (`134`)**: `min(48 + 86, 86 + 86) = 134`. -/
theorem t0_83_flagpole_ge_134 (pre walk : Nat)
    (h : (climbDropFrames 24 ≤ pre ∧ 86 ≤ walk) ∨
         (61 + climbDropFrames 0 ≤ pre ∧ 86 ≤ walk)) :
    134 ≤ pre + walk := by
  rw [climbDropFrames_skipSlide, climbDropFrames_afterSlide] at h
  rcases h with ⟨hp, hw⟩ | ⟨hp, hw⟩ <;> omega

/-- **World 8-3 Tightened `T0` Floor (`143`)**: `min(48 + 95, 86 + 86) = 143` (sound even if
Mario flagpole-glitches `8-3` at `y_grab = 162`!). -/
theorem t0_83_flagpole_ge_143 (pre walk : Nat)
    (h : (climbDropFrames 24 ≤ pre ∧ 95 ≤ walk) ∨
         (61 + climbDropFrames 0 ≤ pre ∧ 86 ≤ walk)) :
    143 ≤ pre + walk := by
  rw [climbDropFrames_skipSlide, climbDropFrames_afterSlide] at h
  rcases h with ⟨hp, hw⟩ | ⟨hp, hw⟩ <;> omega

/-- Sanity checks against HappyLee's measured `T0` (+ slide) durations:
`1-1: 126`, `4-1: 126`, `8-1: 126` (gap `4`), `8-3: 173` (gap `30` uncond / **`1`** slide). -/
theorem t0_bounds_le_tas :
    122 ≤ 126 ∧ 126 - 122 = 4 ∧ 143 ≤ 173 ∧ 172 ≤ 173 ∧ 173 - 172 = 1 := by
  decide

/-! ## 4. World 8-2 Upgrade & Frame-Rule Impossibility (`T0_4`) -/

/-- World 8-2 Branch A (`play ≥ 1380`) with even the **unconditional `T0 ≥ 113`** strictly exceeds
Branch B (`1485`, `+ A2 = 1825`) — and even exceeds HappyLee's entire World 8-2 (`1836`)! -/
theorem w82_branchA_ge_1493_and_1837 (nPlay nT0 nT2 : Nat)
    (hp : 1380 ≤ nPlay)
    (ha2 : segRefundBound 401 nPlay ≤ nPlay + nT2)
    (ht0 : 113 ≤ nT0) :
    1493 ≤ nPlay + nT0 ∧ 1837 ≤ nPlay + nT0 + nT2 := by
  have ⟨hA, _⟩ := w82_branch_a2_eq
  have hm := segRefundBound_mono 401 hp
  omega

/-- **World 8-2 Tightened Unified Two-Branch Bound (`play + T0 ≥ 1485`, `play + T0 + T2 ≥ 1825`)**:
Upgrades `RemainingRooms`'s `1457 / 1801` by **`+28 / +24`** frames (to exact Branch B!). -/
theorem w82_play_t0_ge_1485 (nPlay nT0 : Nat)
    (h : (1380 ≤ nPlay ∧ 113 ≤ nT0) ∨ (1238 + 246 ≤ nPlay ∧ 1 ≤ nT0)) :
    1485 ≤ nPlay + nT0 := by
  rcases h with ⟨hp, ht⟩ | ⟨hp, ht⟩ <;> omega

theorem w82_play_t0_a2_ge_1825 (nPlay nT0 nT2 : Nat)
    (h : (1380 ≤ nPlay ∧ segRefundBound 401 nPlay ≤ nPlay + nT2 ∧ 113 ≤ nT0) ∨
         (1484 ≤ nPlay ∧ segRefundBound 401 nPlay ≤ nPlay + nT2 ∧ 1 ≤ nT0)) :
    1825 ≤ nPlay + nT0 + nT2 := by
  have ⟨hA, hB⟩ := w82_branch_a2_eq
  rcases h with ⟨hp, ha2, ht⟩ | ⟨hp, ha2, ht⟩
  · have hm := segRefundBound_mono 401 hp; omega
  · have hm := segRefundBound_mono 401 hp; omega

/-- **`w82_no_21frame_rule_save`**: Under the two-branch ledger (`RR4` + `T0_1/T0_2`), no run of
World 8-2 can save a 21-frame rule over HappyLee (`play + T0 = 1496 + 1 = 1497`, gap **`12 < 21`**;
`play + T0 + T2 = 1496 + 1 + 339 = 1836`, gap **`11 < 21`**). -/
theorem w82_no_21frame_rule_save (nPlay nT0 nT2 : Nat)
    (h : (1380 ≤ nPlay ∧ segRefundBound 401 nPlay ≤ nPlay + nT2 ∧ 113 ≤ nT0) ∨
         (1484 ≤ nPlay ∧ segRefundBound 401 nPlay ≤ nPlay + nT2 ∧ 1 ≤ nT0)) :
    nPlay + nT0 + 21 > 1497 ∧ nPlay + nT0 + nT2 + 21 > 1836 := by
  have h1 : 1485 ≤ nPlay + nT0 := by
    rcases h with ⟨hp, _, ht⟩ | ⟨hp, _, ht⟩ <;> omega
  have h2 := w82_play_t0_a2_ge_1825 nPlay nT0 nT2 h
  omega

/-- Combined `1-1` coin-room + `T0` + `A2` check (still leaves `45` frames vs TAS `1,589`,
so we do *not* claim full `1-1` frame-rule impossibility). -/
theorem w11_coin_with_t0_ge_1544 :
    segRefund3Bound 401 358 84 234 + w11PipeToCoin + w11PipeFromCoin + 122 = 1544 ∧
    1589 - 1544 = 45 := by
  decide

end NesMario.Endgame.Task0CastleWalk

/-! ## Axiom Audit -/

#print axioms NesMario.Endgame.Task0CastleWalk.playerMoveCstInit_rom
#print axioms NesMario.Endgame.Task0CastleWalk.climbAdderLow_rom
#print axioms NesMario.Endgame.Task0CastleWalk.flagpoleSlide_rom
#print axioms NesMario.Endgame.Task0CastleWalk.flagpoleRoutine_rom
#print axioms NesMario.Endgame.Task0CastleWalk.castlePlayerStop_rom
#print axioms NesMario.Endgame.Task0CastleWalk.flagpoleSlide_trapped_iter
#print axioms NesMario.Endgame.Task0CastleWalk.flagpoleSlide_frames_ge_61
#print axioms NesMario.Endgame.Task0CastleWalk.t0_walk_88_all456_ge_65
#print axioms NesMario.Endgame.Task0CastleWalk.t0_walk_88_3x456_ge_74
#print axioms NesMario.Endgame.Task0CastleWalk.t0_flagpole_ge_113
#print axioms NesMario.Endgame.Task0CastleWalk.t0_flagpole_ge_122
#print axioms NesMario.Endgame.Task0CastleWalk.t0_walk_120_all456_ge_86
#print axioms NesMario.Endgame.Task0CastleWalk.t0_walk_120_3x456_ge_95
#print axioms NesMario.Endgame.Task0CastleWalk.t0_83_flagpole_ge_134
#print axioms NesMario.Endgame.Task0CastleWalk.t0_83_flagpole_ge_143
#print axioms NesMario.Endgame.Task0CastleWalk.t0_83_slide_grab_ge_172
#print axioms NesMario.Endgame.Task0CastleWalk.w82_play_t0_ge_1485
#print axioms NesMario.Endgame.Task0CastleWalk.w82_play_t0_a2_ge_1825
#print axioms NesMario.Endgame.Task0CastleWalk.w82_no_21frame_rule_save
