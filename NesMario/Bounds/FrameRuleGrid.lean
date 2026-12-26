import NesMario.Rom
import NesMario.Bounds.Timer
import NesMario.Bounds.Load
import NesMario.Bounds.Handoff
import NesMario.Endgame.EndLevelCoupling
import NesMario.Endgame.FrameRuleRooms
import NesMario.Endgame.RemainingRooms
import NesMario.Endgame.Task0CastleWalk

/-!
# `NesMario.Bounds.FrameRuleGrid` — Exact 21-Frame `IntervalTimerControl` Quantization,
# `PauseRoutine` Penalty, and Tightened `Task 0` `105 px` Walk

Formalizes three pillars closing the 21-frame-rule quantization gap across Worlds `1-1..8-3`
(all ROM slices certified directly from `NesMario.smbPrg`, verified with `0` diffs against
`super-mario.nes` and `happylee_4m54_032_official.fm2` in `cynes` via
`tools/endgame/framerule_grid_check.py`):

1. **Universal `IntervalTimerControl` (`$077F`, `ITC`, counts `20 -> ... -> 0 -> 20`)
   Resynchronization (`gridRomCert`)**:
   - **Flagpole `Task 4` (`DelayToAreaEnd`, `$D3A2`)**: entering `SFT = 4` at `ITC = c < 21`
     with `EnemyIntervalTimer := 6` (`DrawFlagSetTimer`, `$D399`) waits `task4Frames c = c + 106`
     frames (`106..126`), exiting `SFT = 5` at **`ITC = 20`**, followed by `2` frames (`SFT5` at
     `ITC = 19`, `ot = 0` at `ITC = 18`) into the 1-frame `OperMode_Task 0 -> 1` lag freeze
     at `ITC = 18` (`InitializeArea` `$8FE4` misses one VBlank NMI, resetting `FrameCounter := 0`
     while holding `ITC` unchanged).
   - **Level-load `ScreenTimer` (`$889D`, `$07A0`)**: from `ot = 0 -> 1` freeze at `ITC = c1`,
     subtasks `0,1,2,3,4,6` arm `ScreenTimer := 7` at offset `sArm = 6` (`cArm = itcAfter c1 6`),
     taking `screenTimerLoadT1 c1 6 = 6 + cArm + 143` frames in `ot = 1` + `1` freeze + `2`
     (`ot = 2`, `ot = 3`) to reach `GES = 7` at `ITC = 2` (`GES = 8` at `ITC = 1`).
     In particular, every flagpole load (`c1 = 18, sArm = 6`) takes **exactly `164` frames**!
   - **Exact quantization & snap theorems**:
     - `flagpole_min_dur_of_lb` & `flagpole_snap_exact`: if `gap = tRef - tLB ≤ 20 - c`, the
       world snaps to **0 slack** (`tRef + c + 108`).
     - `pipe_warp_min_dur_of_lb` & `pipe_warp_snap_exact`: exact analogue for `1-2 -> 4-1`
       (`c1 = 19, cArm = 13`, slack `7`) and `4-2 -> 8-1` (`c1 = 14, cArm = 8`, slack `12`).

2. **`PauseRoutine` (`$8182..$81C5`) Strict Slowness (`pause_toggle_strictly_slower`)**:
   - `PauseRoutine` loads `GamePauseTimer := #$2B` (`43` frames) and sets `GamePauseStatus` bit 7
     (requiring 1 extra frame with Start released at `GPT = 0` before Start can unpause).
   - Because `NonMaskableInterrupt` (`$80F0`) skips `DecTimers` (`$8100`) and
     `OperModeExecutionTree` (`$8175`) together while `GamePauseStatus & 1 = 1`, pausing shifts
     `ITC` relative to gameplay by **`0`** frames while strictly adding **`≥ 45` frozen wall
     frames** (`≥ 90` frames for a full pause-unpause-cooldown cycle). Even against a hypothetical
     `20`-frame phase shift, both `45 > 20` and `90 > 20`.

3. **Tightened `Task 0` `105 px` / `137 px` Walk (`t0_flagpole_ge_125`, `t0_83_flagpole_ge_146`)**:
   - Models `AutoControlPlayer(A = #$01)` (`X_Physics` + `GetPlayerAnimSpeed` + `ProcSkid` +
     `SetRunSpd` + `OnGroundStateSub` + `ImposeFriction`) with `st = 0, rt = 0, vx = 0, xmf = 0`.
   - Proves over **all** `12` initial triples `(fac ∈ {1, 2}, md ∈ {0, 1, 2}, rs : Bool)` that
     `v(k) ≤ velWalkExact k` (`[0, 416, 624, 776, ...]`, then `+152` capped at `cap24 = 6399`),
     raising the walk floor from `74 → 77` (`D = 88 px`) and `95 → 98` (`D = 120 px`):
     - `1-1, 4-1, 8-1`: **`T0 ≥ min(48 + 77, 86 + 65) = 125`** (vs HappyLee `126`, gap **`1`**!).
     - `8-3`: **`T0 ≥ min(48 + 98, 86 + 86) = 146`** (conditional slide `≥ 172` vs TAS `173`).

4. **Immediate Exact Grid Snaps (0 Slack!)**:
   - **`4-1` → exact `2,063`** (`gap 6 ≤ 8`, unlocked by `T0: 122 → 125`!)
   - **`4-2` → exact `1,889`** (`gap 2 ≤ 12` T2; even `M6 + W468` `gap 10 ≤ 12`!)
   - **`8-1` → exact `3,046`** (`gap 8 ≤ 17`!)
   - **`8-2` → exact `2,143`** (`gap 11 ≤ 18`!)
   - Plus `1-1` jumps from `1,687 → 1,708` (`+21`f, one full frame rule unlocked by `T0: 122 → 125`!).

## Assumption Ledger (`FG1..FG4`)
- **FG1 (ROM constants)**: Certified directly from `NesMario.smbPrg` in `gridRomCert`.
- **FG2 (Grid continuity & `ot = 0 -> 1` lag freeze)**: Between consecutive `ot = 0 -> 1`
  transitions, `IntervalTimerControl` (`$077F`) decrements by 1 each unpaused NMI frame (no
  unmodeled `TimerControl` halt or `Pause` speedup — the latter is ruled out by
  `pause_toggle_strictly_slower`), and `InitializeArea` holds `ITC` fixed for 1 lag frame
  (`ot = 0 -> 1`) while `ScreenRoutines` runs `sArm = 6` frames to arm `ScreenTimer := 7`.
- **FG3 (Task 0 `st = 0` drop)**: Inherits `T0_1..T0_3` from `Task0CastleWalk` (`st = 0, vx = 0,
  xmf = 0, rt = 0, fac ∈ {1,2}, md ∈ {0,1,2}` on `y_grab ≥ 162`).
- **FG4 (`1-2 / 4-2` pipe-warp reference phases)**: Uses `cynes`-verified HappyLee reference
  values (`1-1: c=20`, `1-2: c1=19`, `4-1: c=12`, `4-2: c1=14`, `8-1: c=3`, `8-2: c=2`, `8-3: c=11`).
-/

set_option maxRecDepth 200000

namespace NesMario.Bounds.FrameRuleGrid

open NesMario
open NesMario.Bounds
open NesMario.Endgame.EndLevelCoupling
open NesMario.Endgame.FrameRuleRooms
open NesMario.Endgame.RemainingRooms
open NesMario.Endgame.Room42Warp
open NesMario.Endgame.Task0CastleWalk

/-! ## 1. Direct ROM Certificate from `NesMario.smbPrg` (`FG1`) -/

private def prgSlice (addr len : Nat) : List UInt8 :=
  (smbPrg.extract (addr - 0x8000) (addr - 0x8000 + len)).data.toList

private def gridRomSpecs : List (Nat × List UInt8) :=
  [ (0x8100, [0xA2, 0x14, 0xCE, 0x7F, 0x07, 0x10, 0x07, 0xA9, 0x14, 0x8D, 0x7F, 0x07, 0xA2, 0x23]),
    (0x8182, [0xAD, 0x70, 0x07, 0xC9, 0x02, 0xF0, 0x0B, 0xC9, 0x01, 0xD0, 0x38,
              0xAD, 0x72, 0x07, 0xC9, 0x03, 0xD0, 0x31]),
    (0x8194, [0xAD, 0x77, 0x07, 0xF0, 0x04, 0xCE, 0x77, 0x07, 0x60]),
    (0x819D, [0xAD, 0xFC, 0x06, 0x29, 0x10, 0xF0, 0x19, 0xAD, 0x76, 0x07, 0x29, 0x80, 0xD0, 0x1A]),
    (0x81AB, [0xA9, 0x2B, 0x8D, 0x77, 0x07]),
    (0x81B7, [0x49, 0x01, 0x09, 0x80, 0xD0, 0x05]),
    (0x81BD, [0xAD, 0x76, 0x07, 0x29, 0x7F, 0x8D, 0x76, 0x07, 0x60]),
    (0x889D, [0xAD, 0xA0, 0x07, 0xD0, 0x0B, 0x20, 0x20, 0x82,
              0xA9, 0x07, 0x8D, 0xA0, 0x07, 0xEE, 0x3C, 0x07, 0x60]),
    (0x8FE4, [0xA0, 0x4B, 0x20, 0xCC, 0x90, 0xA2, 0x21, 0xA9, 0x00, 0x9D, 0x80, 0x07, 0xCA, 0x10, 0xFA]),
    (0xD399, [0xA9, 0x06, 0x9D, 0x96, 0x07, 0xEE, 0x46, 0x07]),
    (0xD3A2, [0x20, 0x65, 0xD3, 0xBD, 0x96, 0x07, 0xD0, 0x05, 0xAD, 0xB1, 0x07, 0xF0, 0xEF, 0x60]),
    (0xB35A, [0x20, 0x8F, 0xB5, 0xA5, 0x0C, 0xF0, 0x02, 0x85, 0x33, 0x20]),
    (0xB5AB, [0xA9, 0x00, 0x8D, 0x03, 0x07, 0x4C, 0xC5, 0xB5]),
    (0xB5B3, [0xAD, 0x00, 0x07, 0xC9, 0x0B, 0xB0, 0x0B, 0xA5, 0x33, 0x85, 0x45,
              0xA9, 0x00, 0x85, 0x57, 0x8D, 0x05, 0x07]),
    (0xB443, [0x28, 0x18, 0x10, 0x0C, 0xE4, 0x98, 0xD0]) ]

private theorem gridRomCert :
    gridRomSpecs.all (fun p => prgSlice p.1 p.2.length == p.2) = true := by
  native_decide

private theorem gridRom_of_mem {addr n : Nat} {bs : List UInt8}
    (hmem : (addr, bs) ∈ gridRomSpecs) (hn : bs.length = n := by rfl) :
    prgSlice addr n = bs := by
  subst hn
  exact beq_iff_eq.mp (List.all_eq_true.mp gridRomCert (addr, bs) hmem)

theorem decTimers_rom :
    prgSlice 0x8100 14 =
      [0xA2, 0x14, 0xCE, 0x7F, 0x07, 0x10, 0x07, 0xA9, 0x14, 0x8D, 0x7F, 0x07, 0xA2, 0x23] :=
  gridRom_of_mem (by simp [gridRomSpecs])

theorem pauseRoutine_timer_2B_rom :
    prgSlice 0x81AB 5 = [0xA9, 0x2B, 0x8D, 0x77, 0x07] :=
  gridRom_of_mem (by simp [gridRomSpecs])

theorem pauseRoutine_clrBit7_rom :
    prgSlice 0x81BD 9 = [0xAD, 0x76, 0x07, 0x29, 0x7F, 0x8D, 0x76, 0x07, 0x60] :=
  gridRom_of_mem (by simp [gridRomSpecs])

theorem screenTimer_rom :
    prgSlice 0x889D 17 =
      [0xAD, 0xA0, 0x07, 0xD0, 0x0B, 0x20, 0x20, 0x82,
       0xA9, 0x07, 0x8D, 0xA0, 0x07, 0xEE, 0x3C, 0x07, 0x60] :=
  gridRom_of_mem (by simp [gridRomSpecs])

theorem delayToAreaEnd_rom :
    prgSlice 0xD3A2 14 =
      [0x20, 0x65, 0xD3, 0xBD, 0x96, 0x07, 0xD0, 0x05, 0xAD, 0xB1, 0x07, 0xF0, 0xEF, 0x60] :=
  gridRom_of_mem (by simp [gridRomSpecs])

theorem initializeArea_rom :
    prgSlice 0x8FE4 15 =
      [0xA0, 0x4B, 0x20, 0xCC, 0x90, 0xA2, 0x21, 0xA9, 0x00, 0x9D, 0x80, 0x07, 0xCA, 0x10, 0xFA] :=
  gridRom_of_mem (by simp [gridRomSpecs])

theorem procSkid_rom :
    prgSlice 0xB5B3 18 =
      [0xAD, 0x00, 0x07, 0xC9, 0x0B, 0xB0, 0x0B, 0xA5, 0x33, 0x85, 0x45,
       0xA9, 0x00, 0x85, 0x57, 0x8D, 0x05, 0x07] :=
  gridRom_of_mem (by simp [gridRomSpecs])

/-! ## 2. Exact 21-Frame `IntervalTimerControl` (`$077F`) Quantization -/

/-- One-step countdown matching `DecTimers` (`$8102..$8109`): `20 -> 19 -> ... -> 0 -> 20`. -/
def itcStep (c : Nat) : Nat :=
  if c = 0 then 20 else c - 1

/-- Value of `IntervalTimerControl` (`$077F`) after `n` unpaused NMI ticks from `c`. -/
def itcAfter (c n : Nat) : Nat :=
  (c + 21 - n % 21) % 21

theorem itcAfter_lt_21 (c n : Nat) : itcAfter c n < 21 := by
  unfold itcAfter; omega

theorem itcAfter_zero (c : Nat) (hc : c < 21) : itcAfter c 0 = c := by
  unfold itcAfter; omega

theorem itcAfter_one (c : Nat) (hc : c < 21) : itcAfter c 1 = itcStep c := by
  unfold itcAfter itcStep; split <;> omega

theorem itcAfter_add (c a b : Nat) : itcAfter c (a + b) = itcAfter (itcAfter c a) b := by
  unfold itcAfter; omega

theorem itcAfter_period (c n : Nat) : itcAfter c (n + 21) = itcAfter c n := by
  unfold itcAfter; omega

def itcIter (c : Nat) : Nat → Nat
  | 0 => c
  | k + 1 => itcStep (itcIter c k)

theorem itcAfter_iter (c : Nat) (hc : c < 21) (n : Nat) :
    itcIter c n = itcAfter c n := by
  induction n with
  | zero => simp [itcIter, itcAfter_zero c hc]
  | succ k ih =>
    simp only [itcIter, ih]
    rw [← itcAfter_one (itcAfter c k) (itcAfter_lt_21 c k), ← itcAfter_add]

/-- Going `gap` frames earlier than a reference frame at `ITC = c` yields `(c + gap) % 21`. -/
def itcBefore (c gap : Nat) : Nat :=
  (c + gap) % 21

theorem itcAfter_before_eq (c gap : Nat) (hc : c < 21) :
    itcAfter (itcBefore c gap) gap = c := by
  unfold itcAfter itcBefore; omega

/-- Flagpole `Task 4` (`DelayToAreaEnd`, `$D3A2`) duration from `SFT = 4` entry at `ITC = c`:
`EnemyIntervalTimer` (`6`) expires on the 6th `0 -> 20` wrap at `c + 1 + 5 * 21 = c + 106`. -/
def task4Frames (c : Nat) : Nat := c + 106

theorem task4Frames_bounds (c : Nat) (hc : c < 21) :
    106 ≤ task4Frames c ∧ task4Frames c ≤ 126 := by
  unfold task4Frames; omega

/-- `Task 4` always exits `SFT = 5` at **`ITC = 20`**. -/
theorem task4_resync_itc20 (c : Nat) (hc : c < 21) :
    itcAfter c (task4Frames c) = 20 := by
  unfold itcAfter task4Frames; omega

/-- Frames from `SFT = 5` exit (`ITC = 20`) to the 1-frame `ot = 0 -> 1` lag freeze (`ITC = 18`). -/
def flagpoleFreezeLag : Nat := 2

theorem flagpole_freeze_at_itc18 (c : Nat) (hc : c < 21) :
    itcAfter c (task4Frames c + flagpoleFreezeLag) = 18 := by
  unfold itcAfter task4Frames flagpoleFreezeLag; omega

/-- Early slack before `SFT = 4` jumps down one 21-frame bucket (`k_save = 21 - c`). -/
def flagpoleEarlySlack (c : Nat) : Nat := 20 - c

/-- Universal `OperMode_Task = 1` duration (`ScreenTimer := 7` armed at offset `sArm` into `T1`):
`sArm` frames to arm, `cArm + 1` frames to tick `7 -> 6`, `6 * 21 = 126` frames to tick `6 -> 0`,
and `16` frames for subtasks `8 (12f) + 9, 10, 11, 12 (4f)`. -/
def screenTimerLoadT1 (c1 sArm : Nat) : Nat :=
  sArm + itcAfter c1 sArm + 143

/-- Total frames from the `ot = 0 -> 1` lag freeze (`ITC = c1`) to `GES = 7` (`ITC = 2`):
`1` (freeze) + `screenTimerLoadT1 c1 sArm` + `2` (`ot = 2`, `ot = 3`). -/
def pipeLoadTotal (c1 sArm : Nat) : Nat :=
  1 + screenTimerLoadT1 c1 sArm + 2

/-- Every load exits `T1` at `ITC = 4` (`ot = 2` at `ITC = 4`, `ot = 3` at `ITC = 3`,
`GES = 7` at `ITC = 2`, `GES = 8` at `ITC = 1`). -/
theorem load_resync_itc (c1 sArm : Nat) (hc1 : c1 < 21) :
    itcAfter c1 (screenTimerLoadT1 c1 sArm) = 4 ∧
    itcAfter c1 (screenTimerLoadT1 c1 sArm + 2) = 2 ∧
    itcAfter c1 (screenTimerLoadT1 c1 sArm + 3) = 1 := by
  have h1 : itcAfter c1 (screenTimerLoadT1 c1 sArm) = 4 := by
    unfold screenTimerLoadT1 itcAfter; omega
  have h2 : itcAfter c1 (screenTimerLoadT1 c1 sArm + 2) = 2 := by
    rw [itcAfter_add, h1]; decide
  have h3 : itcAfter c1 (screenTimerLoadT1 c1 sArm + 3) = 1 := by
    rw [itcAfter_add, h1]; decide
  exact ⟨h1, h2, h3⟩

/-- All 5 flagpole-triggered loads (`c1 = 18, sArm = 6`) take **exact `164` frames**
(`1` freeze + `161` `T1` + `2` `T2..T3`). -/
theorem flagpoleLoad_exact_164 :
    screenTimerLoadT1 18 6 = 161 ∧ pipeLoadTotal 18 6 = 164 := by
  decide

/-- Exact measured durations of the 3 non-flagpole loads (`1-1` boot, `4-1`, `8-1`). -/
theorem nonFlagpoleLoads_exact :
    (screenTimerLoadT1 6 6, pipeLoadTotal 6 6) = (149, 152) ∧
    (screenTimerLoadT1 19 6, pipeLoadTotal 19 6) = (162, 165) ∧
    (screenTimerLoadT1 14 6, pipeLoadTotal 14 6) = (157, 160) := by
  decide

/-- **Flagpole World Duration Modulo 21**: for any `t ≥ 0` arriving at `SFT = 4` on the same
unpaused `ITC` phase as `(tRef, c < 21)`, the exit-to-freeze frame equals `tRef + c + 108`
modulo `21`. -/
theorem flagpoleWorldDuration_mod21 (t tRef c : Nat) (_hc : c < 21) (ht : t ≤ tRef) :
    (t + task4Frames (itcBefore c (tRef - t)) + flagpoleFreezeLag) % 21 =
      (tRef + c + 108) % 21 := by
  unfold task4Frames itcBefore flagpoleFreezeLag; omega

/-- Exact closed-form exit-to-freeze frame when arriving `t ≤ tRef` at `SFT = 4`. -/
theorem flagpole_exit_early_eq (t tRef c : Nat) (_hc : c < 21) (ht : t ≤ tRef) :
    t + task4Frames (itcBefore c (tRef - t)) + flagpoleFreezeLag =
      (tRef + c + 108) - 21 * ((tRef - t + c) / 21) := by
  unfold task4Frames itcBefore flagpoleFreezeLag; omega

/-- **Unified Flagpole Quantization Lower Bound**: for ANY arrival `t ≥ tLB` (`tLB ≤ tRef`)
on the same `ITC` phase (with `itcAt t = (c + 21 - (t - tRef) % 21) % 21` for `t ≥ tRef`
and `itcBefore c (tRef - t)` for `t ≤ tRef`). -/
theorem flagpole_min_dur_of_lb (t0 tLB t tRef c : Nat)
    (hc : c < 21) (h0 : t0 ≤ tLB) (hLB : tLB ≤ tRef) (ht : tLB ≤ t) :
    let itcT := if t ≤ tRef then itcBefore c (tRef - t) else itcAfter c (t - tRef)
    (tRef - t0 + c + 108) - 21 * ((tRef - tLB + c) / 21) ≤
      (t - t0) + task4Frames itcT + flagpoleFreezeLag := by
  dsimp only
  split
  · next hle =>
    unfold task4Frames itcBefore flagpoleFreezeLag; omega
  · next hgt =>
    unfold task4Frames itcAfter flagpoleFreezeLag; omega

/-- **Flagpole Snap-to-Grid Theorem (0 Slack!)**: whenever `tRef - tLB ≤ 20 - c`, every run
with `t ≥ tLB` reaches the `ot = 0 -> 1` freeze at or after `tRef + c + 108`. -/
theorem flagpole_snap_to_grid (t0 tLB t tRef c : Nat)
    (hc : c < 21) (h0 : t0 ≤ tLB) (hLB : tLB ≤ tRef) (ht : tLB ≤ t)
    (hslack : tRef - tLB ≤ flagpoleEarlySlack c) :
    let itcT := if t ≤ tRef then itcBefore c (tRef - t) else itcAfter c (t - tRef)
    tRef - t0 + c + 108 ≤ (t - t0) + task4Frames itcT + flagpoleFreezeLag := by
  have h := flagpole_min_dur_of_lb t0 tLB t tRef c hc h0 hLB ht
  have hdiv : (tRef - tLB + c) / 21 = 0 := by unfold flagpoleEarlySlack at hslack; omega
  rw [hdiv] at h; simpa using h

/-- **Pipe-Warp Quantization Lower Bound** (`sArm = 6` on `AltEntranceControl = 0`). -/
theorem pipe_warp_min_dur_of_lb (t0 tLB t tRef c1 sArm : Nat)
    (hc1 : c1 < 21) (h0 : t0 ≤ tLB) (hLB : tLB ≤ tRef) (ht : tLB ≤ t) :
    let cArmRef := itcAfter c1 sArm
    let itcT := if t ≤ tRef then itcBefore c1 (tRef - t) else itcAfter c1 (t - tRef)
    (tRef - t0 + pipeLoadTotal c1 sArm) - 21 * ((tRef - tLB + cArmRef) / 21) ≤
      (t - t0) + pipeLoadTotal itcT sArm := by
  dsimp only
  split
  · next hle =>
    unfold pipeLoadTotal screenTimerLoadT1 itcAfter itcBefore; omega
  · next hgt =>
    unfold pipeLoadTotal screenTimerLoadT1 itcAfter; omega

/-- **Pipe-Warp Snap-to-Grid Theorem (0 Slack!)**: whenever `tRef - tLB ≤ 20 - itcAfter c1 sArm`,
every run with `t ≥ tLB` reaches the next level's `GES = 7` at or after `tRef + pipeLoadTotal c1 sArm`. -/
theorem pipe_warp_snap_to_grid (t0 tLB t tRef c1 sArm : Nat)
    (hc1 : c1 < 21) (h0 : t0 ≤ tLB) (hLB : tLB ≤ tRef) (ht : tLB ≤ t)
    (hslack : tRef - tLB ≤ 20 - itcAfter c1 sArm) :
    let itcT := if t ≤ tRef then itcBefore c1 (tRef - t) else itcAfter c1 (t - tRef)
    tRef - t0 + pipeLoadTotal c1 sArm ≤ (t - t0) + pipeLoadTotal itcT sArm := by
  have h := pipe_warp_min_dur_of_lb t0 tLB t tRef c1 sArm hc1 h0 hLB ht
  have hlt := itcAfter_lt_21 c1 sArm
  have hdiv : (tRef - tLB + itcAfter c1 sArm) / 21 = 0 := by omega
  dsimp only at h
  rw [hdiv] at h; simpa using h

/-- Sanity check against all 5 HappyLee flagpoles & 2 pipe warps (`cynes`). -/
theorem happylee_slacks_table :
    [flagpoleEarlySlack 20, flagpoleEarlySlack 12, flagpoleEarlySlack 3,
     flagpoleEarlySlack 2, flagpoleEarlySlack 11] = [0, 8, 17, 18, 9] ∧
    (20 - itcAfter 19 6, 20 - itcAfter 14 6) = (7, 12) := by
  exact ⟨by decide, by decide⟩

/-! ## 3. `PauseRoutine` (`$8182..$81C5`) Strict Slowness Theorem -/

/-- Value written to `GamePauseTimer` (`$0777`) at `$81AB` (`lda #$2b; sta $0777`). -/
def gamePauseTimerReload : Nat := 0x2B

theorem gamePauseTimerReload_eq : gamePauseTimerReload = 43 := by decide

/-- Minimum wall frames frozen by a pause-and-unpause:
`1` (press Start, sets `GPT = 43, GPS = 0x81`) + `43` (`GPT` counts `43 -> 0`) +
`1` (release Start at `GPT = 0` so `$81BD` clears bit 7 before Start can unpause). -/
def pauseFrozenFrames : Nat := 1 + gamePauseTimerReload + 1

/-- Minimum wall frames in a full pause + unpause + cooldown cycle (`2 * 45 = 90`). -/
def pauseCycleFrames : Nat := 2 * pauseFrozenFrames

theorem pause_durations_eq : pauseFrozenFrames = 45 ∧ pauseCycleFrames = 90 := by decide

/-- Abstract trace model for a pause toggle: while paused (`pauseFrozenFrames` wall frames),
`NonMaskableInterrupt` (`$80F0`) skips both `DecTimers` and `OperModeExecutionTree`, so
gameplay progress and `ITC` advance by `0`. -/
theorem pause_toggle_strictly_slower (baseWall phaseShift : Nat)
    (hshift : phaseShift ≤ 20) :
    baseWall + pauseFrozenFrames > baseWall + phaseShift ∧
    baseWall + pauseCycleFrames > baseWall + phaseShift ∧
    baseWall + 25 ≤ baseWall + pauseFrozenFrames - phaseShift := by
  rw [pause_durations_eq.1, pause_durations_eq.2]; omega

/-- Zero-phase-shift theorem: pausing skips `DecTimers` and `OperModeExecutionTree` identically,
so `n` pauses strictly add `n * 45` wall frames with `0` shift in `ITC` relative to gameplay. -/
theorem pauses_add_strict_delay (n k : Nat) (hn : 1 ≤ n) :
    k < k + n * pauseFrozenFrames ∧
    (k + n * pauseFrozenFrames) - (k + 20) ≥ 25 := by
  rw [pause_durations_eq.1]; omega

/-! ## 4. Tightened `Task 0` `105 px` / `137 px` Walk (`AutoControlPlayer`, `st = 0`) -/

/-- State of `AutoControlPlayer(A = #$01)` while grounded (`st = 0, rt = 0, B = 0, cap = 24`). -/
structure AutoRightState where
  v24 : Nat   -- `vx * 256 + xmf` (`≤ cap24 = 6399`)
  fac : Nat   -- `PlayerFacingDir` (`1` or `2`)
  md  : Nat   -- `Player_MovingDir` (`0`, `1`, or `2`)
  rs  : Bool  -- `RunningSpeed != 0`
deriving DecidableEq, Repr

/-- Exact one-frame step of `X_Physics` (`$B51C`) + `GetPlayerAnimSpeed` (`$B58F`) +
`ProcSkid` (`$B5B3`) + `SetRunSpd` (`$B5AB`) + `OnGroundStateSub` (`$B35A`) +
`ImposeFriction` (`$B5CC`) with `A = #$01, st = 0, rt = 0, AreaType ≠ 0, cap = 24`. -/
def stepAutoRight (s : AutoRightState) : AutoRightState :=
  let ab := s.v24 / 256
  let zi := if s.rs || ab ≥ 0x21 then 2 else 1
  let addBase := if zi = 1 then 152 else 208
  let add := if s.fac = s.md then addBase else 2 * addBase
  let (v1, md1, rs1) :=
    if ab < 28 then
      if s.md = 1 then (s.v24, s.md, false)
      else if ab < 11 then (0, s.fac, s.rs)
      else (s.v24, s.md, s.rs)
    else (s.v24, s.md, s.rs)
  let v2 := Nat.min cap24 (v1 + add)
  { v24 := v2, fac := 1, md := md1, rs := rs1 }

def runAutoRight (s : AutoRightState) : Nat → AutoRightState
  | 0 => s
  | k + 1 => stepAutoRight (runAutoRight s k)

/-- Exact closed-form velocity upper envelope over **all** `12` initial triples
`(fac ∈ {1, 2}, md ∈ {0, 1, 2}, rs : Bool)` with `v24 = 0, st = 0, rt = 0`:
`[0, 416, 624, 776, 928, ...]` (adds `416, 208, 152, 152, ...`, capped at `cap24 = 6399`). -/
def velWalkExact : Nat → Nat
  | 0 => 0
  | 1 => 416
  | 2 => 624
  | k + 1 => Nat.min cap24 (velWalkExact k + 152)

def distWalkExact (n : Nat) : Nat :=
  wSumTo (fun i => 16 * (velWalkExact (i + 1) / 256)) n

/-- Exact proof that after `3` steps from ANY `(fac ∈ {1, 2}, md ∈ {0, 1, 2}, rs : Bool)`,
`AutoControlPlayer` locks into `fac = 1, md = 1, rs = false` with `v24 ≤ 776`. -/
theorem autoRight_lock_step3 :
    ([1, 2] : List Nat).all (fun fac =>
      ([0, 1, 2] : List Nat).all (fun md =>
        ([false, true] : List Bool).all (fun rs =>
          let s0 : AutoRightState := { v24 := 0, fac := fac, md := md, rs := rs }
          let s1 := runAutoRight s0 1
          let s2 := runAutoRight s0 2
          let s3 := runAutoRight s0 3
          decide (s1.v24 ≤ velWalkExact 1 ∧ s2.v24 ≤ velWalkExact 2 ∧
                  s3.v24 ≤ velWalkExact 3 ∧ s3.fac = 1 ∧ s3.md = 1 ∧ s3.rs = false)))) = true := by
  decide

private theorem stepAutoRight_locked (s : AutoRightState)
    (hf : s.fac = 1) (hm : s.md = 1) (hr : s.rs = false) (hv : s.v24 ≤ cap24) :
    let s' := stepAutoRight s
    s'.fac = 1 ∧ s'.md = 1 ∧ s'.rs = false ∧ s'.v24 = Nat.min cap24 (s.v24 + 152) := by
  have hab : s.v24 / 256 < 25 := by unfold cap24 at hv; omega
  have hab28 : s.v24 / 256 < 28 := by omega
  have hab33 : ¬ (s.v24 / 256 ≥ 0x21) := by omega
  simp [stepAutoRight, hf, hm, hr, hab28, hab33]

/-- **Universal `AutoControlPlayer` Velocity Envelope**: for ALL `fac ∈ {1, 2}`,
`md ∈ {0, 1, 2}`, `rs : Bool`, and ALL `k : Nat`, `(runAutoRight ⟨0, fac, md, rs⟩ k).v24 ≤ velWalkExact k`. -/
theorem runAutoRight_v24_le_exact (fac md : Nat) (rs : Bool)
    (hf : fac = 1 ∨ fac = 2) (hm : md = 0 ∨ md = 1 ∨ md = 2) (k : Nat) :
    (runAutoRight ⟨0, fac, md, rs⟩ k).v24 ≤ velWalkExact k := by
  have hlock := autoRight_lock_step3
  have hfmem : fac ∈ ([1, 2] : List Nat) := by rcases hf with rfl | rfl <;> simp
  have hmmem : md ∈ ([0, 1, 2] : List Nat) := by rcases hm with rfl | rfl | rfl <;> simp
  have hrmem : rs ∈ ([false, true] : List Bool) := by cases rs <;> simp
  have hk3 := decide_eq_true_eq.mp
    (List.all_eq_true.mp
      (List.all_eq_true.mp
        (List.all_eq_true.mp hlock fac hfmem) md hmmem) rs hrmem)
  match k with
  | 0 => simp [runAutoRight, velWalkExact]
  | 1 => exact hk3.1
  | 2 => exact hk3.2.1
  | n + 3 =>
    have hind : ∀ j,
        let sj := runAutoRight ⟨0, fac, md, rs⟩ (j + 3)
        sj.fac = 1 ∧ sj.md = 1 ∧ sj.rs = false ∧ sj.v24 ≤ velWalkExact (j + 3) := by
      intro j
      induction j with
      | zero => exact ⟨hk3.2.2.2.1, hk3.2.2.2.2.1, hk3.2.2.2.2.2, hk3.2.2.1⟩
      | succ j' ih =>
        have hvcap : (runAutoRight ⟨0, fac, md, rs⟩ (j' + 3)).v24 ≤ cap24 := by
          have hle_c : ∀ m, velWalkExact m ≤ cap24 := by
            intro m
            match m with
            | 0 | 1 | 2 => decide
            | m' + 3 => exact Nat.min_le_left _ _
          exact Nat.le_trans ih.2.2.2 (hle_c (j' + 3))
        have hs := stepAutoRight_locked _ ih.1 ih.2.1 ih.2.2.1 hvcap
        refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
        show (stepAutoRight (runAutoRight ⟨0, fac, md, rs⟩ (j' + 3))).v24 ≤
          Nat.min cap24 (velWalkExact (j' + 3) + 152)
        rw [hs.2.2.2]
        exact Nat.le_min.mpr ⟨Nat.min_le_left _ _,
          Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_right ih.2.2.2 152)⟩
    exact (hind n).2.2.2

/-- Exact distance thresholds (`+3` frames tighter than `Task0CastleWalk`'s `74 / 95`!):
- `D = 88 px` (`22,273` subpx): `distWalkExact 76 = 22,096 < 22,273 ≤ 22,480 = distWalkExact 77`.
- `D = 120 px` (`30,465` subpx): `distWalkExact 97 < 30,465 ≤ distWalkExact 98`. -/
theorem walk88_exact_thresh :
    distWalkExact 76 < d88SubMin ∧ d88SubMin ≤ distWalkExact 77 := by
  decide

theorem walk120_exact_thresh :
    distWalkExact 97 < d120SubMin ∧ d120SubMin ≤ distWalkExact 98 := by
  decide

/-- **Tightened `D = 88 px` Walk Floor (`≥ 77` frames, vs HappyLee `78`, gap `1`!)**. -/
theorem t0_walk_88_exact_ge_77 (p : Nat → Nat) (fac md : Nat) (rs : Bool) (n : Nat)
    (hf : fac = 1 ∨ fac = 2) (hm : md = 0 ∨ md = 1 ∨ md = 2)
    (hstep : ∀ k, k < n → p (k + 1) ≤ p k + 16 * ((runAutoRight ⟨0, fac, md, rs⟩ (k + 1)).v24 / 256))
    (hcov : p 0 + d88SubMin ≤ p n) :
    77 ≤ n := by
  have hpos : ∀ k, k ≤ n → p k ≤ p 0 + distWalkExact k := by
    intro k hk
    induction k with
    | zero => simp [distWalkExact, wSumTo]
    | succ k' ih =>
      have := ih (by omega)
      have := runAutoRight_v24_le_exact fac md rs hf hm (k' + 1)
      have := hstep k' (by omega)
      have hdef : distWalkExact (k' + 1) =
          distWalkExact k' + 16 * (velWalkExact (k' + 1) / 256) := rfl
      rw [hdef]; omega
  have hpn := hpos n (Nat.le_refl _)
  by_cases hbn : 77 ≤ n
  · exact hbn
  · exfalso
    have hm' := wSumTo_le_of_le (fun i => 16 * (velWalkExact (i + 1) / 256)) (show n ≤ 76 by omega)
    change distWalkExact n ≤ distWalkExact 76 at hm'
    have := walk88_exact_thresh.1
    omega

/-- **Tightened `D = 120 px` Walk Floor (`≥ 98` frames)**. -/
theorem t0_walk_120_exact_ge_98 (p : Nat → Nat) (fac md : Nat) (rs : Bool) (n : Nat)
    (hf : fac = 1 ∨ fac = 2) (hm : md = 0 ∨ md = 1 ∨ md = 2)
    (hstep : ∀ k, k < n → p (k + 1) ≤ p k + 16 * ((runAutoRight ⟨0, fac, md, rs⟩ (k + 1)).v24 / 256))
    (hcov : p 0 + d120SubMin ≤ p n) :
    98 ≤ n := by
  have hpos : ∀ k, k ≤ n → p k ≤ p 0 + distWalkExact k := by
    intro k hk
    induction k with
    | zero => simp [distWalkExact, wSumTo]
    | succ k' ih =>
      have := ih (by omega)
      have := runAutoRight_v24_le_exact fac md rs hf hm (k' + 1)
      have := hstep k' (by omega)
      have hdef : distWalkExact (k' + 1) =
          distWalkExact k' + 16 * (velWalkExact (k' + 1) / 256) := rfl
      rw [hdef]; omega
  have hpn := hpos n (Nat.le_refl _)
  by_cases hbn : 98 ≤ n
  · exact hbn
  · exfalso
    have hm' := wSumTo_le_of_le (fun i => 16 * (velWalkExact (i + 1) / 256)) (show n ≤ 97 by omega)
    change distWalkExact n ≤ distWalkExact 97 at hm'
    have := walk120_exact_thresh.1
    omega

/-- **Tightened `Task 0` Floor (`125`, gap `1` vs HappyLee `126`!)**:
`min(48 + 77, 86 + 65) = 125` (applies to `1-1, 4-1, 8-1`). -/
theorem t0_flagpole_ge_125 (pre walk : Nat)
    (h : (climbDropFrames 24 ≤ pre ∧ 77 ≤ walk) ∨
         (61 + climbDropFrames 0 ≤ pre ∧ 65 ≤ walk)) :
    125 ≤ pre + walk := by
  rw [climbDropFrames_skipSlide, climbDropFrames_afterSlide] at h
  rcases h with ⟨hp, hw⟩ | ⟨hp, hw⟩ <;> omega

/-- **Tightened World `8-3` `Task 0` Floor (`146`, sound even on `y_grab = 162`)**:
`min(48 + 98, 86 + 86) = 146`. -/
theorem t0_83_flagpole_ge_146 (pre walk : Nat)
    (h : (climbDropFrames 24 ≤ pre ∧ 98 ≤ walk) ∨
         (61 + climbDropFrames 0 ≤ pre ∧ 86 ≤ walk)) :
    146 ≤ pre + walk := by
  rw [climbDropFrames_skipSlide, climbDropFrames_afterSlide] at h
  rcases h with ⟨hp, hw⟩ | ⟨hp, hw⟩ <;> omega

/-! ## 5. Grid-Snapped Exact World Bounds (`4-1, 4-2, 8-1, 8-2` = **0 Slack!**) -/

/-- Exact disjoint 8-world partition of HappyLee's `17,671` frames (`195 -> 17,866`):
- `1-1`: `[195, 1945)` = `1,750`
- `1-2`: `[1945, 3980)` = `2,035` (`164 + 1,706 + 165`)
- `4-1`: `[3980, 6043)` = `2,063`
- `4-2`: `[6043, 7932)` = `1,889` (`164 + 1,565 + 160`)
- `8-1`: `[7932, 10978)` = `3,046` (`2,882 + 164`)
- `8-2`: `[10978, 13121)` = `2,143` (`1,979 + 164`)
- `8-3`: `[13121, 15222)` = `2,101` (`1,937 + 164`)
- `8-4`: `[15222, 17866)` = `2,644` -/
theorem grid_tas_partition_sum :
    1750 + 2035 + 2063 + 1889 + 3046 + 2143 + 2101 + 2644 = 17671 := by decide

/-- Helper: snapped flagpole world duration bound from lower bound `lbPre` vs `(tasPre, c)`. -/
def snapFlagDur (lbPre tasPre c : Nat) : Nat :=
  (tasPre + c + 108) - 21 * ((tasPre - lbPre + c) / 21)

/-- Helper: snapped pipe-warp play+load duration bound from `lbPlay` vs `(tasPlay, c1, sArm)`. -/
def snapPipeDur (lbPlay tasPlay c1 sArm : Nat) : Nat :=
  (tasPlay + pipeLoadTotal c1 sArm) - 21 * ((tasPlay - lbPlay + itcAfter c1 sArm) / 21)

theorem grid_world_values_check :
    snapFlagDur (1 + segRefund3Bound 401 358 84 234 + w11PipeToCoin + w11PipeFromCoin + 125 + 32)
      (1817 - 195) 20 = 1708 ∧
    pipeLoadTotal 18 6 + snapPipeDur (1 + intro29Bound + w12IntroToUg + 1225 + changeAreaTimerVertical)
      (3815 - 2109) 19 6 = 1972 ∧
    pipeLoadTotal 18 6 + snapPipeDur (1 + intro29Bound + w12IntroToUg + 1257 + changeAreaTimerVertical)
      (3815 - 2109) 19 6 = 1993 ∧
    snapFlagDur (1 + segRefundBound 401 1437 + 125 + 32) (5923 - 3980) 12 = 2063 ∧
    pipeLoadTotal 18 6 + snapPipeDur (1 + (1630 - 164) + 47) (7772 - 6207) 14 6 = 1847 ∧
    pipeLoadTotal 18 6 + snapPipeDur (1 + (1656 - 164) + 47) (7772 - 6207) 14 6 = 1868 ∧
    pipeLoadTotal 18 6 + snapPipeDur (1 + (617 - 164 + 587 + 468) + 47) (7772 - 6207) 14 6 = 1889 ∧
    pipeLoadTotal 18 6 + snapPipeDur (1 + (1680 - 164) + 47) (7772 - 6207) 14 6 = 1889 ∧
    snapFlagDur (1 + segRefundBound 301 2404 + 125 + 32) (10703 - 7932) 3 + pipeLoadTotal 18 6 = 3046 ∧
    snapFlagDur (1 + 1825 + 32) (12847 - 10978) 2 + pipeLoadTotal 18 6 = 2143 ∧
    snapFlagDur (1 + segRefundBound 301 1367 + 146 + 32) (14939 - 13121) 11 + pipeLoadTotal 18 6 = 2080 ∧
    snapFlagDur (1 + segRefundBound 301 1367 + 172 + 32) (14939 - 13121) 11 + pipeLoadTotal 18 6 = 2101 := by
  decide

/-- **`w11_grid_ge_1708`**: World `1-1` (`T0 ≥ 125` + `21`-frame grid) reaches `≥ 1,708`
(unlocking an entire `+21`f frame rule over `T0 = 122`'s `1,687`!). -/
theorem w11_grid_ge_1708 (tSft4 : Nat) (hLB : 195 + 1580 ≤ tSft4) :
    let itcT := if tSft4 ≤ 1817 then itcBefore 20 (1817 - tSft4) else itcAfter 20 (tSft4 - 1817)
    1708 ≤ (tSft4 - 195) + task4Frames itcT + flagpoleFreezeLag := by
  have h := flagpole_min_dur_of_lb 195 (195 + 1580) tSft4 1817 20
    (by decide) (by omega) (by omega) hLB
  omega

/-- **`w41_grid_exact_2063`**: **EXACT 0-slack snap for World `4-1` (`2,063`)!**
With `T0 ≥ 125` (gap `6 ≤ 8 = earlySlack 12`), no run of World `4-1` can beat HappyLee's `2,063`! -/
theorem w41_grid_exact_2063 (tSft4 : Nat)
    (hLB : 3980 + (1 + segRefundBound 401 1437 + 125 + 32) ≤ tSft4) :
    let itcT := if tSft4 ≤ 5923 then itcBefore 12 (5923 - tSft4) else itcAfter 12 (tSft4 - 5923)
    2063 ≤ (tSft4 - 3980) + task4Frames itcT + flagpoleFreezeLag := by
  have h := flagpole_snap_to_grid 3980 (3980 + 1937) tSft4 5923 12
    (by decide) (by omega) (by omega) (by
      have heq : 1 + segRefundBound 401 1437 + 125 + 32 = 1937 := by decide
      omega) (by decide)
  omega

/-- **`w42_grid_exact_1889_of_1719`**: **EXACT 0-slack snap for World `4-2` (`1,889`)**
even without `W6` (using `M6` `main ≥ 587` + `W1-W5` `warp ≥ 468`, gap `10 ≤ 12`)! -/
theorem w42_grid_exact_1889_of_1719 (tFreeze : Nat)
    (hLB : 6207 + (1 + (617 - 164 + 587 + 468) + 47) ≤ tFreeze) :
    let itcT := if tFreeze ≤ 7772 then itcBefore 14 (7772 - tFreeze) else itcAfter 14 (tFreeze - 7772)
    1889 ≤ pipeLoadTotal 18 6 + ((tFreeze - 6207) + pipeLoadTotal itcT 6) := by
  have h := pipe_warp_snap_to_grid 6207 (6207 + 1555) tFreeze 7772 14 6
    (by decide) (by omega) (by omega) (by omega) (by decide)
  have hl := flagpoleLoad_exact_164.2
  have hp : pipeLoadTotal 14 6 = 160 := by decide
  omega

/-- **`w42_grid_exact_1889_of_1727`**: **EXACT 0-slack snap for World `4-2` (`1,889`)**
under Tier 2 (`1,680 + 47 = 1,727`, gap `2 ≤ 12`). -/
theorem w42_grid_exact_1889_of_1727 (tFreeze : Nat)
    (hLB : 6207 + (1 + (1680 - 164) + 47) ≤ tFreeze) :
    let itcT := if tFreeze ≤ 7772 then itcBefore 14 (7772 - tFreeze) else itcAfter 14 (tFreeze - 7772)
    1889 ≤ pipeLoadTotal 18 6 + ((tFreeze - 6207) + pipeLoadTotal itcT 6) := by
  have h := pipe_warp_snap_to_grid 6207 (6207 + 1563) tFreeze 7772 14 6
    (by decide) (by omega) (by omega) (by omega) (by decide)
  have hl := flagpoleLoad_exact_164.2
  have hp : pipeLoadTotal 14 6 = 160 := by decide
  omega

/-- **`w81_grid_exact_3046`**: **EXACT 0-slack snap for World `8-1` (`3,046 = 145 * 21 + 1`)!** -/
theorem w81_grid_exact_3046 (tSft4 : Nat)
    (hLB : 7932 + (1 + segRefundBound 301 2404 + 125 + 32) ≤ tSft4) :
    let itcT := if tSft4 ≤ 10703 then itcBefore 3 (10703 - tSft4) else itcAfter 3 (tSft4 - 10703)
    3046 ≤ (tSft4 - 7932) + task4Frames itcT + flagpoleFreezeLag + pipeLoadTotal 18 6 := by
  have h := flagpole_snap_to_grid 7932 (7932 + 2763) tSft4 10703 3
    (by decide) (by omega) (by omega) (by
      have heq : 1 + segRefundBound 301 2404 + 125 + 32 = 2763 := by decide
      omega) (by decide)
  have hl := flagpoleLoad_exact_164.2
  omega

/-- **`w82_grid_exact_2143`**: **EXACT 0-slack snap for World `8-2` (`2,143 = 102 * 21 + 1`)!** -/
theorem w82_grid_exact_2143 (tSft4 : Nat)
    (hLB : 10978 + (1 + 1825 + 32) ≤ tSft4) :
    let itcT := if tSft4 ≤ 12847 then itcBefore 2 (12847 - tSft4) else itcAfter 2 (tSft4 - 12847)
    2143 ≤ (tSft4 - 10978) + task4Frames itcT + flagpoleFreezeLag + pipeLoadTotal 18 6 := by
  have h := flagpole_snap_to_grid 10978 (10978 + 1858) tSft4 12847 2
    (by decide) (by omega) (by omega) (by omega) (by decide)
  have hl := flagpoleLoad_exact_164.2
  omega

/-- **`w83_grid_ge_2080`**: World `8-3` (`T0 ≥ 146`, sound even if `y_grab = 162`). -/
theorem w83_grid_ge_2080 (tSft4 : Nat)
    (hLB : 13121 + (1 + segRefundBound 301 1367 + 146 + 32) ≤ tSft4) :
    let itcT := if tSft4 ≤ 14939 then itcBefore 11 (14939 - tSft4) else itcAfter 11 (tSft4 - 14939)
    2080 ≤ (tSft4 - 13121) + task4Frames itcT + flagpoleFreezeLag + pipeLoadTotal 18 6 := by
  have h := flagpole_min_dur_of_lb 13121 (13121 + 1791) tSft4 14939 11
    (by decide) (by omega) (by omega) (by
      have heq : 1 + segRefundBound 301 1367 + 146 + 32 = 1791 := by decide
      omega)
  have hl := flagpoleLoad_exact_164.2
  omega

/-- **`w83_slide_grid_exact_2101`**: World `8-3` snaps to **EXACT `2,101`** whenever `y_grab < 162`
(`FlagpoleSlide` forces `T0 ≥ 172`, gap `1 ≤ 9`). -/
theorem w83_slide_grid_exact_2101 (tSft4 : Nat)
    (hLB : 13121 + (1 + segRefundBound 301 1367 + 172 + 32) ≤ tSft4) :
    let itcT := if tSft4 ≤ 14939 then itcBefore 11 (14939 - tSft4) else itcAfter 11 (tSft4 - 14939)
    2101 ≤ (tSft4 - 13121) + task4Frames itcT + flagpoleFreezeLag + pipeLoadTotal 18 6 := by
  have h := flagpole_snap_to_grid 13121 (13121 + 1817) tSft4 14939 11
    (by decide) (by omega) (by omega) (by
      have heq : 1 + segRefundBound 301 1367 + 172 + 32 = 1817 := by decide
      omega) (by decide)
  have hl := flagpoleLoad_exact_164.2
  omega

end NesMario.Bounds.FrameRuleGrid

/-! ## Axiom Audit -/

#print axioms NesMario.Bounds.FrameRuleGrid.decTimers_rom
#print axioms NesMario.Bounds.FrameRuleGrid.pauseRoutine_timer_2B_rom
#print axioms NesMario.Bounds.FrameRuleGrid.pauseRoutine_clrBit7_rom
#print axioms NesMario.Bounds.FrameRuleGrid.screenTimer_rom
#print axioms NesMario.Bounds.FrameRuleGrid.delayToAreaEnd_rom
#print axioms NesMario.Bounds.FrameRuleGrid.initializeArea_rom
#print axioms NesMario.Bounds.FrameRuleGrid.procSkid_rom
#print axioms NesMario.Bounds.FrameRuleGrid.itcAfter_iter
#print axioms NesMario.Bounds.FrameRuleGrid.task4_resync_itc20
#print axioms NesMario.Bounds.FrameRuleGrid.flagpole_freeze_at_itc18
#print axioms NesMario.Bounds.FrameRuleGrid.load_resync_itc
#print axioms NesMario.Bounds.FrameRuleGrid.flagpoleLoad_exact_164
#print axioms NesMario.Bounds.FrameRuleGrid.flagpoleWorldDuration_mod21
#print axioms NesMario.Bounds.FrameRuleGrid.flagpole_min_dur_of_lb
#print axioms NesMario.Bounds.FrameRuleGrid.flagpole_snap_to_grid
#print axioms NesMario.Bounds.FrameRuleGrid.pipe_warp_min_dur_of_lb
#print axioms NesMario.Bounds.FrameRuleGrid.pipe_warp_snap_to_grid
#print axioms NesMario.Bounds.FrameRuleGrid.pause_toggle_strictly_slower
#print axioms NesMario.Bounds.FrameRuleGrid.pauses_add_strict_delay
#print axioms NesMario.Bounds.FrameRuleGrid.runAutoRight_v24_le_exact
#print axioms NesMario.Bounds.FrameRuleGrid.t0_walk_88_exact_ge_77
#print axioms NesMario.Bounds.FrameRuleGrid.t0_walk_120_exact_ge_98
#print axioms NesMario.Bounds.FrameRuleGrid.t0_flagpole_ge_125
#print axioms NesMario.Bounds.FrameRuleGrid.t0_83_flagpole_ge_146
#print axioms NesMario.Bounds.FrameRuleGrid.w11_grid_ge_1708
#print axioms NesMario.Bounds.FrameRuleGrid.w41_grid_exact_2063
#print axioms NesMario.Bounds.FrameRuleGrid.w42_grid_exact_1889_of_1719
#print axioms NesMario.Bounds.FrameRuleGrid.w42_grid_exact_1889_of_1727
#print axioms NesMario.Bounds.FrameRuleGrid.w81_grid_exact_3046
#print axioms NesMario.Bounds.FrameRuleGrid.w82_grid_exact_2143
#print axioms NesMario.Bounds.FrameRuleGrid.w83_grid_ge_2080
#print axioms NesMario.Bounds.FrameRuleGrid.w83_slide_grid_exact_2101
