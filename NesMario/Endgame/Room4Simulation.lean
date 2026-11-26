import NesMario.Endgame.Room4
import NesMario.Nes
import NesMario.Smb

/-! Room-4 speed dominance, over the actual frame transition. The comparison run need not
reproduce the controller or the four motion bytes. A facing mismatch buys at most one extra
152 in the low-speed ramp. Accounting for that credit gives a *single* `Run` that suffices
for every prefix. `FrameBounds` is the remaining ROM obligation, not an axiom. -/
namespace NesMario.Room4Simulation

open L4DP WaterRoom

/-- Frame 0 is the supplied entry snapshot. Inputs are full controller bytes. -/
def machine (entry : Nes) (pad : Nat → UInt8) : Nat → Nes
  | 0 => entry
  | t + 1 => NesMario.step (pad t) (machine entry pad t)

/-- Positive part of a signed 8.8 byte pair. -/
def forward (s f : Nat) : Nat := if s < 128 then 256*s + f else 0

/-- The bytes of the velocity pair, not the position fraction $0400. -/
def velocity (m : Nes) : Nat := forward (Smb.r8 m.ram 0x57) (Smb.r8 m.ram 0x705)

/-- Arithmetic part of `gain` and `cap` for the byte-level transcription of `$b5cc`.
The caller must establish the water clamps, starting speed band and selected adder. The
controller/collision mask is unrestricted. Subtracting cannot increase forward speed. -/
theorem water_friction {s f mask lo hi left right : Nat}
    (hs : s ≤ 24 ∨ 232 ≤ s ∧ s < 256) (hf : f < 256) (hl : lo < 256) (hh : hi ≤ 1)
    (hleft : 232 ≤ left ∧ left < 256) (hright : 1 ≤ right ∧ right ≤ 24) :
    let r := Bounds.imposeFriction s f mask lo hi left right
    forward r.1 r.2.1 ≤ forward s f + 256*hi + lo ∧ forward r.1 r.2.1 / 256 ≤ 24 := by
  have sub : let r := Bounds.rghtFrict s f lo hi left
             forward r.1 r.2.1 ≤ forward s f ∧ forward r.1 r.2.1 / 256 ≤ 24 := by
    by_cases hb : f < lo <;> simp only [Bounds.rghtFrict, Bounds.rghtSpeed, forward, hb,
      ite_true, ite_false] <;> (repeat' split) <;> omega
  have add : let r := Bounds.leftFrict s f lo hi right
             forward r.1 r.2.1 ≤ forward s f + 256*hi + lo ∧ forward r.1 r.2.1 / 256 ≤ 24 := by
    simp only [Bounds.leftFrict, Bounds.leftSpeed, forward]
    (repeat' split) <;> omega
  simp only [Bounds.imposeFriction]
  split <;> split
  · exact ⟨by omega, sub.2⟩
  · exact add
  · rename_i hz
    have : s = 0 := by simpa using hz
    subst s; simp [forward]; omega
  · split
    · exact ⟨by omega, sub.2⟩
    · exact add

def credit (m : Nes) : Nat := if Smb.r8 m.ram 0x33 = Smb.r8 m.ram 0x45 then 0 else 152

/-- Sum of positive post-frame integer speeds. Discarding leftward terms only raises it.
This is not a ledger theorem: a RAM byte at frame end may differ from the speed at the move. -/
def score (m : Nat → Nes) : Nat → Nat
  | 0 => 0
  | t + 1 => score m t + velocity (m (t+1)) / 256

/-- Local obligations on a real prefix. After frame 29 only the integer cap is needed.
An aligned start allows a single adder, a mismatched start a double; restarting from rest
can always consume a double. Below the skid gate an ending mismatch must not both persist
and build speed beyond the startup allowance. A zero integer speed can carry 255 fraction
units into a double adder (255+304=559); a flat reset bound of 304 is false. We need the
tighter 304/456 ceilings only on moves 1/2, and no skid constraint after move 17. -/
structure FrameBounds (m : Nat → Nes) (n : Nat) : Prop where
  rest : velocity (m 0) = 0
  cap : ∀ t < n, velocity (m (t+1)) / 256 ≤ 24
  gain : ∀ t < n, t < 29 → velocity (m (t+1)) ≤ max 304 (velocity (m t) + credit (m t) + 152)
  skid : ∀ t < n, t < 17 → velocity (m t) < 2816 → credit (m (t+1)) ≠ 0 →
    velocity (m (t+1)) ≤ max (min 559 (152*(t+2))) (velocity (m t))

private theorem credit_le (m : Nes) : credit m ≤ 152 := by unfold credit; split <;> decide

/-- Credit is spendable, not an extra adder on every frame. Up to frame 17, starting a
frame below 11 forces the next potential back under the single-adder slope. -/
private theorem low {m n} (b : FrameBounds m n) {t : Nat} (hn : t ≤ n) (ht : t ≤ 17) :
    velocity (m t) + credit (m t) ≤ 152*(t+2) := by
  induction t with
  | zero => have := credit_le (m 0); rw [b.rest]; omega
  | succ t ih =>
    have hp := ih (by omega) (by omega)
    have hg := b.gain t (by omega) (by omega)
    have hc := credit_le (m (t+1))
    by_cases hz : credit (m (t+1)) = 0
    · omega
    · have := b.skid t (by omega) (by omega) (by omega) hz
      omega

/-- Integer pace of the comparison run at the end of frame `k`. -/
private def pace (k : Nat) : Nat :=
  if k = 0 then 0 else if k = 1 then 1 else if k ≤ 18 then 152*(k+2)/256
  else min 24 ((3040 + 304*(k-18))/256)

private theorem high {m n} (b : FrameBounds m n) {t : Nat} (hn : t ≤ n) (ht : t ≤ 29)
    (h18 : 18 ≤ t) : velocity (m t) ≤ 3040 + 304*(t-18) := by
  induction t with
  | zero => omega
  | succ t ih =>
    have hg := b.gain t (by omega) (by omega)
    have hc := credit_le (m t)
    by_cases he : t = 17
    · have := low b (t := t) (by omega) (by omega); omega
    · have := ih (by omega) (by omega) (by omega); omega

private theorem speed_le {m n} (b : FrameBounds m n) {t : Nat} (hn : t < n) :
    velocity (m (t+1)) / 256 ≤ pace (t+1) := by
  have hc := b.cap t hn
  unfold pace
  by_cases h : t = 0
  · subst t; have := b.gain 0 hn (by decide); have := credit_le (m 0); rw [b.rest] at *; change _ ≤ 1; omega
  by_cases hl : t < 18
  · have := low b (t := t) (by omega) (by omega)
    have := b.gain t hn (by omega)
    simp [show t ≠ 0 by omega, show t+1 ≤ 18 by omega]; omega
  simp only [Nat.succ_ne_zero, Nat.add_eq_right, h, show ¬ t+1 ≤ 18 by omega, ite_false]
  by_cases hh : t < 29
  · have := high b (t := t+1) (by omega) (by omega) (by omega); omega
  · omega

/-- One fixed abstract pad schedule: both, right through move 17, then both until capped. -/
private def digit (t : Nat) : Fin 4 :=
  if t = 0 then 3 else if t < 17 then 1 else if t < 29 then 3 else 0

def runner : Nat → St
  | 0 => ⟨0,0,0,1⟩
  | t+1 => (L4DP.step (runner t) (digit t).val).1

set_option maxRecDepth 10000 in
private theorem at_cap {t : Nat} (ht : 29 ≤ t) : runner t = runner 29 := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 28
    · subst t; rfl
    · rw [runner, ih (by omega)]
      have h0 : digit t = 0 := by simp [digit, show t ≠ 0 by omega, show ¬ t < 17 by omega,
                                         show ¬ t < 29 by omega]
      rw [h0]; decide

set_option maxRecDepth 10000 in
private theorem runner_pace (t : Nat) : (L4DP.step (runner t) (digit t).val).2 = pace (t+1) := by
  by_cases h : t < 29
  · have small : ∀ i : Fin 29, (L4DP.step (runner i.val) (digit i.val).val).2 = pace (i.val+1) :=
      by decide
    exact small ⟨t,h⟩
  · rw [at_cap (by omega : 29 ≤ t)]
    have hd : digit t = 0 := by simp [digit, show t ≠ 0 by omega, show ¬ t < 17 by omega, h]
    rw [hd]; have hv : (L4DP.step (runner 29) 0).2 = 24 := by decide
    change (L4DP.step (runner 29) 0).2 = _
    rw [hv]; simp [pace, show t ≠ 0 by omega, show ¬ t+1 ≤ 18 by omega]; omega

/-- Machine ⇒ Run, conditional only on scalar frame bounds, not on a Run or a state map.
The witness works simultaneously at every prefix and for every controller byte. -/
theorem machine_to_run (entry : Nes) (pad : Nat → UInt8) (n : Nat)
    (bounds : FrameBounds (machine entry pad) n) :
    ∃ v, Run n (runner n) v ∧ score (machine entry pad) n ≤ v := by
  suffices ∀ t ≤ n, ∃ v, Run t (runner t) v ∧ score (machine entry pad) t ≤ v from this n (by omega)
  intro t ht
  induction t with
  | zero => exact ⟨0, Run.start, Nat.le_refl _⟩
  | succ t ih =>
    obtain ⟨v, hr, hs⟩ := ih (by omega)
    refine ⟨_, Run.next hr (digit t), ?_⟩
    rw [runner_pace, score]; exact Nat.add_le_add hs (speed_le bounds (by omega))

/-- The pipe-contact corollary no longer takes an abstract `Run` as input. The ledger
relates position to the *machine* score, so collisions/lost displacement are allowed. -/
theorem frames_to_pipe_of_bounds (entry : Nes) (pad : Nat → UInt8) {n pos i row : Nat}
    (bounds : FrameBounds (machine entry pad) n)
    (ledger : pos ≤ 14336 + 16 * score (machine entry pad) n) (hi : SideIndex i)
    (hit : ((pos / 256 + Bounds.xA i) / 16, row) ∈ pipeBottoms) : 696 ≤ n := by
  obtain ⟨v, hr, hv⟩ := machine_to_run entry pad n bounds
  have hx : pos ≤ 14336 + 16*v := by omega
  exact frames_to_pipe hr hx hi hit

end NesMario.Room4Simulation
