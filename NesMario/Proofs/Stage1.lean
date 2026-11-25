import NesMario.Proofs.Cong
import NesMario.Proofs.StepCong
import NesMario.Proofs.StepCongPpu

/-!
# Stage 1: `abs`-sufficiency of the frame abstraction

`GameState` (77 fields, `NesMario/Frame.lean`) carries every machine field that `step` can read.
`abs` forgets only seven non-abstract boundary fields:

* `prg`, `chr` — the ROM (an equality hypothesis of every run);
* `cyc`, `fault` — written but never read (`Nes.clean`/`Junky`, `NesMario/Proofs/StepCong.lean`);
* `pad1` — the previous frame's pad byte, overwritten by `step` before any read;
* `frozen` — the fault latch, set only together with `fault`;
* `frameReady` — the one-shot latch `step` consumes (false at frame boundaries).

Stage 1 is the statement that the abstraction is *sufficient*: two states at a frame boundary that
agree on `abs` and on the ROM evolve to states that agree on `abs`.  Such states always differ on
`cyc` (and possibly `fault`), so the bridge between them is `Nes.setJunk c d` — overwrite exactly
those two fields — together with `Junky (step pad)`: "the step reads neither `cyc` nor `fault`".

* `abs_setJunk` — `abs` cannot see the two junk fields;
* `concretize_abs_eq_iff` — `concretize rom (abs n) = .ok n` iff `n` agrees with the ROM's initial
  state on exactly the seven forgotten fields (so adding the 20 PPU pipeline fields to `GameState`
  reduced the round-trip hypothesis to these seven, five of which are `false`/ROM constants at a
  frame boundary);
* `concretize_abs_setJunk` — the round trip `n ↦ concretize rom (abs n)` is exactly
  `n.setJunk base.cyc base.fault`, provided the boundary fields `prg`, `chr`, `pad1`, `frozen`,
  `frameReady` agree with the ROM's;
* `step_respects_concretize` — **the sharp form of stage 1**: with `Junky (step pad)` it makes no
  difference whether the step starts from a state or from the concrete realiser of its abstraction;
* `frameBoundary` / `frameBoundary_ofINes` — the predicate stage 2 (`NesMario/Proofs/Reach.lean`)
  must preserve, and the fact that the ROM's own initial state satisfies it.

The residual hypothesis is `CongF (step pad)` (`NesMario/Proofs/Cong.lean:125`), *not*
`Junky (step pad)`: `Junky` also requires the step not to *write* the junk fields, which is false for
`apuTick` (`cyc := n.cyc + 1`) and `setFault` (`fault := n.fault <|> some msg`) — see
`notes/45-abs-commutation-proof.md` §8.6.  `CongF f := ∀ n, clean (f n) = clean (f (clean n))` erases
the junk fields on both sides and is satisfied by both writers; `CongF_ofJunky` recovers the `Junky`
form where it applies (every other primitive).  `StepCong` reduces `Junky` to the single-`if`
primitives of the CPU, APU and PPU pipeline (proved there), and the PPU dot body follows cell by
cell in `NesMario/Proofs/StepCongPpu.lean` (`ppuDotBodyJunkFree`: all eight `PpuDotBodyJunkFree`
fields, the last PPU residue of stage 1).  See `notes/61-l5-stage1-close.md` and
`notes/62-ppu-dot-body-junkfree.md`.
-/
namespace NesMario

/-! ## 1. The junk fields are invisible to `abs` -/

/-- `abs` does not look at `cyc`/`fault`. -/
theorem abs_setJunk (n : Nes) (c : Nat) (d : Option String) : abs (n.setJunk c d) = abs n := by
  simp [abs, Nes.setJunk]

/-! ## 2. Exactly what the round trip forgets -/

/-- `concretize rom (abs n)` recovers `n` iff `n` agrees with the ROM's initial state on the seven
fields `abs` does not carry (and on the ROM itself). -/
theorem concretize_abs_eq_iff (rom : ByteArray) (base n : Nes) (hb : Nes.ofINes rom = .ok base) :
    concretize rom (abs n) = .ok n ↔
    n.prg = base.prg ∧ n.chr = base.chr ∧ n.cyc = base.cyc ∧ n.pad1 = base.pad1 ∧
    n.frozen = base.frozen ∧ n.fault = base.fault ∧ n.frameReady = base.frameReady := by
  constructor
  · intro hn
    unfold concretize at hn
    rw [hb] at hn
    simp only [Except.ok.injEq] at hn
    rw [← hn]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    unfold concretize
    rw [hb]
    simp only [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, abs]

/-- The concrete realiser of `abs n` is `n` with the ROM's junk values. -/
theorem concretize_abs_setJunk (rom : ByteArray) (base n : Nes)
    (hb : Nes.ofINes rom = .ok base)
    (hprg : n.prg = base.prg) (hchr : n.chr = base.chr)
    (hpad1 : n.pad1 = base.pad1) (hfrozen : n.frozen = base.frozen)
    (hfr : n.frameReady = base.frameReady) :
    concretize rom (abs n) = .ok (n.setJunk base.cyc base.fault) := by
  have hm : abs (n.setJunk base.cyc base.fault) = abs n := abs_setJunk n base.cyc base.fault
  rw [← hm, concretize_abs_eq_iff rom base (n.setJunk base.cyc base.fault) hb]
  exact ⟨hprg, hchr, rfl, hpad1, hfrozen, rfl, hfr⟩

/-! ## 3. The ROM's own junk values, and `clean` -/

/-- `Nes.ofINes` returns a record literal with only `prg`/`chr` set, so its junk fields are the
defaults: `cyc = 0`, `fault = none`. -/
theorem ofINes_junk (rom : ByteArray) (base : Nes) (h : Nes.ofINes rom = .ok base) :
    base.cyc = 0 ∧ base.fault = none := by
  unfold Nes.ofINes at h
  simp only [Except.bind, Except.pure, Pure.pure, Bind.bind] at h
  repeat' (split at h)
  all_goals try dsimp only at h
  all_goals try simp_all
  all_goals try (subst h; exact ⟨rfl, rfl⟩)

/-- `abs` cannot see the two junk fields, in `Nes.clean` form. -/
theorem abs_clean (k : Nes) : abs (Nes.clean k) = abs k := by
  simpa using abs_setJunk k 0 none

/-- `Junky` implies `CongF`: for a step that does not *write* the junk fields, not reading them is
enough.  (`CongF` is the weaker hypothesis; `apuTick`/`setFault` satisfy it but not `Junky`.) -/
theorem CongF_ofJunky {f : Nes → Nes} (h : Junky f) : CongF f := by
  intro n
  rw [← Nes.setJunk_zero n, h n 0 none, Nes.setJunk_zero]

/-- The concrete realiser of `abs n` is `Nes.clean n`. -/
theorem concretize_abs_clean (rom : ByteArray) (base n : Nes)
    (hb : Nes.ofINes rom = .ok base)
    (hprg : n.prg = base.prg) (hchr : n.chr = base.chr)
    (hpad1 : n.pad1 = base.pad1) (hfrozen : n.frozen = base.frozen)
    (hfr : n.frameReady = base.frameReady) :
    concretize rom (abs n) = .ok (Nes.clean n) := by
  rw [concretize_abs_setJunk rom base n hb hprg hchr hpad1 hfrozen hfr]
  rw [ofINes_junk rom base hb |>.1, ofINes_junk rom base hb |>.2, Nes.setJunk_zero]

/-! ## 4. Stage 1 in the sharp form -/

/-- **Stage 1 (step form).**  If the step erases the junk fields (weak `CongF` congruence), then
running it from `Nes.clean n` and from `n` has the same abstraction. -/
theorem step_clean_abs (pad : UInt8) (h : CongF (step pad)) (n : Nes) :
    abs (step pad (Nes.clean n)) = abs (step pad n) := by
  have h1 : Nes.clean (step pad (Nes.clean n)) = Nes.clean (step pad n) := (h n).symm
  calc abs (step pad (Nes.clean n))
      = abs (Nes.clean (step pad (Nes.clean n))) := (abs_clean _).symm
    _ = abs (Nes.clean (step pad n)) := by rw [h1]
    _ = abs (step pad n) := abs_clean _

/-- **Stage 1.**  At a frame boundary, the abstract frame map applied to `abs n` *is* the
abstraction of the machine step from `n`.  The only hypothesis beyond the boundary fields is
`CongF (step pad)`: the step does not depend on `cyc`/`fault`. -/
theorem next_eq_abs_step (rom : ByteArray) (base n : Nes) (pad : UInt8)
    (hb : Nes.ofINes rom = .ok base)
    (hprg : n.prg = base.prg) (hchr : n.chr = base.chr)
    (hpad1 : n.pad1 = base.pad1) (hfrozen : n.frozen = base.frozen)
    (hfr : n.frameReady = base.frameReady) (hcong : CongF (step pad)) :
    GameState.next rom pad (abs n) = .ok (abs (step pad n)) := by
  have hc := concretize_abs_clean rom base n hb hprg hchr hpad1 hfrozen hfr
  unfold GameState.next
  rw [hc]
  show Except.ok (abs (step pad (Nes.clean n))) = Except.ok (abs (step pad n))
  rw [step_clean_abs pad hcong n]

/-! ## 5. The frame-boundary predicate (stage 2's obligation) -/

/-- At a frame boundary the fields `abs` does not carry are at the values `Nes.ofINes` gives them:
the ROM, `pad1 = 0`, `frozen = false`, `frameReady = false` (those are the structure defaults of
`Nes`, `NesMario/Machine.lean:47,65,76`).  (`cyc`/`fault` are free.) -/
def frameBoundary (rom : ByteArray) (n : Nes) : Prop :=
  ∃ base, Nes.ofINes rom = .ok base ∧ n.prg = base.prg ∧ n.chr = base.chr ∧
    n.pad1 = base.pad1 ∧ n.frozen = base.frozen ∧ n.frameReady = base.frameReady

/-- The ROM's own initial state is a frame boundary. -/
theorem frameBoundary_ofINes {rom : ByteArray} {base : Nes} (h : Nes.ofINes rom = .ok base) :
    frameBoundary rom base :=
  ⟨base, h, rfl, rfl, rfl, rfl, rfl⟩

end NesMario
