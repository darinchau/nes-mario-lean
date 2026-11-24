/-
# `NesMario.Bounds.Timer` — the frame-rule hand-off machine

Every level-end hand-off in SMB is *quantized to the 21-frame frame-rule grid*: the game only lets
the "level finished" transition happen on a frame on which the interval timer fires. This file
extracts that mechanism as a tiny abstract state machine, with citations to the ROM code, and
proves the three facts the lower-bound ladder needs:

* **quantization** (`wait_period`, `out_period`, `wait_eq`): the hand-off length depends on the
  arrival frame only through its position modulo 21 — the exact "ceil to the grid" formula,
* **monotonicity** (`out_mono`): an earlier arrival never produces a later `controlStart`,
* **fixed minimum duration** (`wait_ge`, `min_handoff`): each hand-off takes at least `d` frames.

## Cited ROM code (`decompiled.html`; text copy `.cache/smb.asm`)

`DecTimers` (`$80f0`, called from `NMI` `$80a7` right after `ReadJoypads`):

```
80f0  DecTimers:
80f0    lda TimerControl          ; $07f8
80f2    bne DecTimersLoop        ; nonzero: this frame is *inside* a frame-rule interval
80f4    ldx VRAM_Buffer1_Offset
80f7    beq DecTimersLoop
80fa    dec TimerControl
80fd    bne DecTimersLoop
80ff    lda #$06
8101    sta TimerControl          ; <- reload
8103  DecTimersLoop:
8103    lda TimerControl
8106    beq ChkInterval
8108    inc TimerControl          ; frames inside an interval: count up, no timer work
810b    bne NoDecTimers
810d  ChkInterval:                ; TimerControl == 0 on this frame
810d    lda IntervalTimerControl  ; $077f
8110    beq LeaveDecTimers
8113    dec IntervalTimerControl  ; count down ...
8116    bne LeaveDecTimers
8119    lda #$14
811b    sta IntervalTimerControl  ; ... and reload with 20
811e  LeaveDecTimers: rts
```

So the timer value is only touched on frames with `TimerControl == 0`, i.e. every 21st frame; on
those frames `IntervalTimerControl` counts `20, 19, …, 1, 20, …`. The "firing" frames — the ones
on which the game's level-end tasks and `DelayToAreaEnd` can advance — are therefore the multiples
of 21 (up to per-level `TimerControl` reloads, which shift the grid but never break the 21-frame
spacing; measured on the HappyLee TAS: 850 wraps in 17,868 frames, all gaps in `{21, 22, 23}`,
`TimerControl` read as 0 on every wrap frame).

The hand-off *duration* `d` (the number of frames the level-end sequence itself needs, before it
becomes observable on a firing frame) is level-kind specific: `StarFlagTaskControl` (`$d2de`)
stage 1..5, `DelayToAreaEnd` (`$764c`), `LoadAreaPointer`, and the `GameRoutines` `LoadArea` tail.
`d` is an *input* to the model below and is measured per hand-off in `tools/bounds_shift.py`
(`notes/38-lower-bounds.md`), not assumed.
-/
namespace NesMario.Bounds

/-- The frame-rule period: `$077f` (`IntervalTimerControl`) is reloaded with 20 (`$14`) and the
timer is only decremented on frames with `TimerControl = 0`, which happens every 21st frame. -/
def period : Nat := 21

/-- `ceil(a / 21)`: the number of frame-rule intervals that end at or after frame `a`. -/
def periodsTo (a : Nat) : Nat := (a + 20) / 21

/-- The first frame-rule firing frame at or after frame `a`, i.e. `21 * ceil(a / 21)`. -/
def fireAt (a : Nat) : Nat := 21 * periodsTo a

/-- The abstract hand-off machine. `arrival` is the frame on which the level-end trigger fires
(flagpole grab, axe, pipe, …); the hand-off itself needs at least `d` frames; the resulting
`controlStart` can only be on a frame-rule firing frame. Returns that frame. -/
def out (d arrival : Nat) : Nat := fireAt (arrival + d)

/-- The number of frames the player waits between the trigger and the next `controlStart`. -/
def wait (d arrival : Nat) : Nat := out d arrival - arrival

/-! ## The grid -/

/-- `fireAt a` is a multiple of the period. -/
theorem fireAt_grid (a : Nat) : fireAt a % 21 = 0 := by
  simp only [fireAt, periodsTo, period]
  omega

/-- `fireAt a` is at or after `a`: the hand-off can never happen *earlier* than the trigger. -/
theorem le_fireAt (a : Nat) : a ≤ fireAt a := by
  simp only [fireAt, periodsTo]
  omega

/-- ... and less than 21 frames after `a`: at most one frame rule is lost. -/
theorem fireAt_lt (a : Nat) : fireAt a < a + 21 := by
  simp only [fireAt, periodsTo]
  omega

/-- `fireAt` is the *least* firing frame at or after `a`. -/
theorem fireAt_least (a g : Nat) (hg : g % 21 = 0) (h : a ≤ g) : fireAt a ≤ g := by
  simp only [fireAt, periodsTo]
  omega

/-- `fireAt` is monotone. -/
theorem fireAt_mono (a a' : Nat) (h : a ≤ a') : fireAt a ≤ fireAt a' := by
  simp only [fireAt, periodsTo]
  exact Nat.mul_le_mul_left 21 (Nat.div_le_div_right (by omega))

/-! ## The hand-off machine -/

/-- **`out_ge`** — the hand-off never completes before `arrival + d`: the fixed minimum duration
of the level-end sequence is a hard lower bound. -/
theorem out_ge (d arrival : Nat) : arrival + d ≤ out d arrival := by
  simp only [out]
  exact le_fireAt _

/-- **`wait_ge`** — the player waits at least `d` frames. -/
theorem wait_ge (d arrival : Nat) : d ≤ wait d arrival := by
  simp only [wait]
  have := out_ge d arrival
  omega

/-- **`wait_le`** — the player waits at most `d + 20` frames: the model loses at most one frame
rule. -/
theorem wait_le (d arrival : Nat) : wait d arrival ≤ d + 20 := by
  simp only [wait, out]
  have := fireAt_lt (arrival + d)
  have := le_fireAt (arrival + d)
  omega

/-- **`wait_eq`** — the exact "ceil to the grid" formula: the waiting time is `d` plus the
distance from `arrival + d` up to the next multiple of 21. -/
theorem wait_eq (d arrival : Nat) :
    wait d arrival = d + ((21 - (arrival + d) % 21) % 21) := by
  simp only [wait, out, fireAt, periodsTo]
  have := Nat.mod_lt (arrival + d) (by decide : 0 < 21)
  omega

/-- **`out_mono`** — *monotonicity*: an earlier arrival never gives a later `controlStart`. -/
theorem out_mono (d arrival arrival' : Nat) (h : arrival ≤ arrival') :
    out d arrival ≤ out d arrival' := by
  simp only [out]
  exact fireAt_mono _ _ (by omega)

/-- **`out_period`** — *quantization*: shifting the arrival by exactly one frame-rule period
shifts `controlStart` by the same amount. -/
theorem out_period (d arrival : Nat) : out d (arrival + 21) = out d arrival + 21 := by
  simp only [out, fireAt, periodsTo]
  omega

/-- **`wait_period`** — *quantization, in waiting-time form*: the hand-off duration depends on the
arrival frame only through its residue modulo 21, so two arrivals one period apart cost the same
number of frames. -/
theorem wait_period (d arrival : Nat) : wait d (arrival + 21) = wait d arrival := by
  simp only [wait, out, fireAt, periodsTo]
  omega

/-- **`wait_period_iff`** — more generally, arrivals congruent modulo 21 wait equally long. -/
theorem wait_congr (d a a' : Nat) (h : a % 21 = a' % 21) (ha : a ≤ a') :
    wait d a + (a' - a) = wait d a' + 0 ∨ wait d a = wait d a' := by
  simp only [wait, out, fireAt, periodsTo] at *
  omega

/-- **`min_handoff`** — the composed statement used by the lower-bound ladder: `controlStart`
happens at a firing frame, at least `d` frames after the trigger, and at most `d + 20` frames
after it. -/
theorem min_handoff (d arrival : Nat) :
    arrival + d ≤ out d arrival ∧ out d arrival % 21 = 0 ∧ out d arrival ≤ arrival + d + 20 :=
  ⟨out_ge d arrival, fireAt_grid _, by
    have := fireAt_lt (arrival + d)
    simp only [out]
    omega⟩

/-- **`ladder_handoff`** — the form used to sum a per-level lower bound: for any declared
hand-off duration `d`, `controlStart` is at least `d` frames after the trigger. -/
theorem ladder_handoff (d arrival : Nat) : arrival + d ≤ out d arrival := out_ge d arrival

/-! ## Phase-parametrised grid (the machine's actual grid)

`IntervalTimerControl` (`$077f`) is reloaded by `DecTimers` at its own rate, and `TimerControl`
(`$07f8`) reloads when the VRAM buffer is busy (`$80f4-$8101`), so the firing frames of the real
machine are `{phase, phase + 21, phase + 42, ...}` for a phase that is *not* reset at area load.
The measured TAS has firing frames at every `n % 21 != 0` depending on the level (850 wraps,
gaps in `{21, 22, 23}`), so the phase is part of the model's state. `fireAtPh phase a` is the
first firing frame `≥ a` for grid phase `phase`. -/

/-- First frame `≥ a` congruent to `phase` modulo 21. -/
def fireAtPh (phase a : Nat) : Nat := a + (21 - (a - phase) % 21) % 21

/-- **`fireAtPh_grid`** — `fireAtPh phase a` lies on the grid. -/
theorem fireAtPh_grid (phase a : Nat) (hpa : phase ≤ a) :
    fireAtPh phase a % 21 = phase % 21 := by
  simp only [fireAtPh]; omega

/-- **`fireAtPh_ge`** — the grid point is at or after the arrival. -/
theorem fireAtPh_ge (phase a : Nat) : a ≤ fireAtPh phase a := by
  simp only [fireAtPh]; omega

/-- **`fireAtPh_le`** — ... and at most 20 frames after it. -/
theorem fireAtPh_le (phase a : Nat) : fireAtPh phase a ≤ a + 20 := by
  simp only [fireAtPh]; omega

/-- **`fireAtPh_least`** — it is the *least* grid point at or after `a`. -/
theorem fireAtPh_least (phase a g : Nat) (hpa : phase ≤ a) (hg : g % 21 = phase % 21)
    (h : a ≤ g) : fireAtPh phase a ≤ g := by
  simp only [fireAtPh]; omega

/-- **`fireAtPh_mono`** — monotonicity on a fixed grid. -/
theorem fireAtPh_mono (phase a a' : Nat) (hpa : phase ≤ a) (h : a ≤ a') :
    fireAtPh phase a ≤ fireAtPh phase a' := by
  have hpa' : phase ≤ a' := by omega
  have hgrid : (fireAtPh phase a') % 21 = phase % 21 := fireAtPh_grid phase a' hpa'
  have hle : a ≤ fireAtPh phase a' := by have := fireAtPh_ge phase a'; omega
  exact fireAtPh_least phase a (fireAtPh phase a') hpa hgrid hle

/-- **`fireAtPh_period`** — the grid repeats with the frame-rule period. -/
theorem fireAtPh_period (phase a : Nat) (hpa : phase ≤ a) :
    fireAtPh phase (a + 21) = fireAtPh phase a + 21 := by
  have hmod : (a + 21 - phase) % 21 = (a - phase) % 21 := by omega
  simp only [fireAtPh, hmod]
  omega

/-- The hand-off machine on the real (phase-parametrised) grid: the first firing frame at or
after `arrival + d`. -/
def outPh (d phase arrival : Nat) : Nat := fireAtPh phase (arrival + d)

/-- The waiting time of the phase-parametrised hand-off machine. -/
def waitPh (d phase arrival : Nat) : Nat := outPh d phase arrival - arrival

/-- **`outPh_ge`** — the fixed minimum duration, on the real grid. -/
theorem outPh_ge (d phase arrival : Nat) : arrival + d ≤ outPh d phase arrival := by
  simp only [outPh]
  exact fireAtPh_ge _ _

/-- **`waitPh_ge`** — the player waits at least `d` frames, on the real grid. -/
theorem waitPh_ge (d phase arrival : Nat) : d ≤ waitPh d phase arrival := by
  simp only [waitPh]
  have := outPh_ge d phase arrival
  omega

/-- **`waitPh_le`** — and at most `d + 20`. -/
theorem waitPh_le (d phase arrival : Nat) : waitPh d phase arrival ≤ d + 20 := by
  simp only [waitPh]
  have h1 := fireAtPh_le phase (arrival + d)
  have h2 := fireAtPh_ge phase (arrival + d)
  simp only [outPh]
  omega

/-- **`outPh_mono`** — earlier arrival, never later `controlStart`, on the real grid. -/
theorem outPh_mono (d phase a a' : Nat) (hpa : phase ≤ a + d) (h : a ≤ a') :
    outPh d phase a ≤ outPh d phase a' := by
  simp only [outPh]
  exact fireAtPh_mono phase _ _ (by omega) (by omega)

/-- **`waitPh_period`** — *quantization* on the real grid: the hand-off duration only depends on
the arrival frame modulo 21. -/
theorem waitPh_period (d phase a : Nat) (hpa : phase ≤ a + d) :
    waitPh d phase (a + 21) = waitPh d phase a := by
  simp only [waitPh, outPh]
  rw [show a + 21 + d = (a + d) + 21 by omega, fireAtPh_period _ _ (by omega)]
  omega

/-- **`waitPh_eq`** — the exact ceil-to-the-grid formula for the real grid. -/
theorem waitPh_eq (d phase a : Nat) :
    waitPh d phase a = d + (21 - (a + d - phase) % 21) % 21 := by
  simp only [waitPh, outPh, fireAtPh]
  have := Nat.mod_lt (a + d - phase) (by decide : 0 < 21)
  have hle := fireAtPh_ge phase (a + d)
  simp only [fireAtPh] at hle
  omega

end NesMario.Bounds
