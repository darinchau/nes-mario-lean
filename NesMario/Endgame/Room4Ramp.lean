import NesMario.Endgame.Room4WaterStep

/-!
# Room 4: the 30-frame ramp constant `341`, machine-checked

`NesMario/Endgame/Room4.lean` uses `16301 = 341 + 665*24` (695 frames) and
`16325 = 341 + 666*24` (696 frames): a 30-frame ramp worth `Σ $57 = 341` followed by the
pure `$57 ≤ 24` cap.  That `341` came from a fixed-point DP in Python
(`tools/endgame/l4.py --bound`, `notes/70`, `notes/85`), i.e. from *measurement*.

This file replaces the number with a bound over the **controller-independent** model of
`NesMario/Endgame/Room4WaterStep.lean`: `Motion` collects the five bytes the room-4
horizontal update really reads (`$57:$0705`, `$0700`, `$33`, `$45`, `$0703`) and `Input`
is an arbitrary pad byte, collision mask, ground/swim choice, L/R suppression, post-move
arrest and idle flag.  The transition is literally `Room4WaterStep.update`; nothing is
relaxed, and every input is played, including the ones a human controller cannot produce.

## What is proved

* `canon_spec` — the input alphabet reduces losslessly to nine bits (two pad bits, the
  "any of the low seven bits" flag, the two-bit collision *mask* `lr &&& collision`, and the
  four non-idle flags): `update a (canon u) = update a u` for every non-idle input.
  `canon_mem`/`mem_inputs_of` put `canon u` in the `256`-element alphabet `inputs`, and
  `exists_mem_inputs` adds the idle case: an idle input is a zero-`$57`, state-preserving
  self-loop, which `succs` carries as an explicit stay edge (`update_of_idle`).
* `stepT_dom` (kernel-only) and `layer_dom` — the table `layer n` dominates every
  `Ramp n a s` trajectory: for each reachable `(state, Σ $57)` pair there is a table entry
  with the same state and at least as large a sum.  By induction on the trajectory, so the
  numeric work is confined to the table's own evaluation.
* `ramp_le_rampBound` — `s ≤ rampBound n` for every `Ramp n a s`: the bound is the table's
  largest sum, and nothing else.  Kernel-checked.
* `rampBound_30 : rampBound 30 = 341` — the single `native_decide` (`Lean.ofReduceBool`).
* `ramp_30` — therefore `Σ $57 ≤ 341` over the first 30 frames, for every input sequence.
* `ramp_341_attained` — `341` is *attained* by the explicit 30-frame sequence `witness`, so
  the constant cannot be lowered.  Kernel `decide` on a concrete list of pads (`runTrail`).

## Axiom status

`#print axioms` (recorded in `notes/101-room4-ramp.md`):

* `ramp_341_attained`, `stepT_dom` — `[propext, Classical.choice, Quot.sound]`.
* `rampBound_30` — the above plus `rampBound_30._native.native_decide.ax_1_1`.
* `canon_spec`, `canon_pad_lt`, `canon_coll_lt`, `canon_mem`, `exists_mem_inputs` — the
  above plus `*.bv_decide.ax_1_*` (the bit-blaster's certificate axioms).
* `ramp_30`, `ramp_le_rampBound`, `layer_dom` — both families, inherited.

No `sorry` and no `axiom` declaration; `by decide` is not usable here (`nat` reduction of the
table blows the recursion depth), which is why the table is evaluated by `native_decide`.
-/

namespace NesMario.Room4Ramp

open NesMario.Room4WaterStep

/-! ## The integer speed and the ramp sum -/

/-- `$57` as the level charges it: the high byte of the 16-bit pair when the pair is
non-negative, and `0` when it is negative (`v` cuts negatives off, so this is an upper bound
on the level's advance). -/
def vint (a : Motion) : Nat := (v a).toNat / 256

/-- The `$57` a frame is charged for: `$57` *after* the update. -/
def cost (a : Motion) (u : Input) : Nat := vint (update a u)

/-- Trajectories of the modeled room, carrying the accumulated `Σ $57`. -/
inductive Ramp : Nat → Motion → Nat → Prop where
  | start : Ramp 0 entry 0
  | next : Ramp n a s → (u : Input) → Ramp (n + 1) (update a u) (s + cost a u)

theorem ramp_toPrefix {n a s} (h : Ramp n a s) : Prefix n a := by
  induction h with
  | start => exact .start
  | next _ u ih => exact .next ih u

theorem prefix_toRamp {n a} (h : Prefix n a) : ∃ s, Ramp n a s := by
  induction h with
  | start => exact ⟨0, .start⟩
  | next _ u ih => obtain ⟨s, hs⟩ := ih; exact ⟨_, hs.next u⟩

instance : DecidableEq Motion := fun a b =>
  if h : a.sf = b.sf ∧ a.abs = b.abs ∧ a.face = b.face ∧ a.dir = b.dir ∧ a.running = b.running
  then isTrue (by obtain ⟨h1, h2, h3, h4, h5⟩ := h; cases a; cases b; simp_all)
  else isFalse (by intro he; apply h; subst he; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- Bytewise equality of states, as a single `Bool` (cheap to evaluate). -/
instance : BEq Motion :=
  ⟨fun a b => a.sf == b.sf && a.abs == b.abs && a.face == b.face && a.dir == b.dir
    && a.running == b.running⟩

@[simp] theorem beq_iff (a b : Motion) : (a == b) = true ↔ a = b := by
  cases a; cases b; simp [BEq.beq, and_assoc]

/-! ## The input alphabet

`update` reads `pad` only through `pad &&& 3` and `pad &&& 127 != 0`, and `collision` only
through `lr &&& collision`.  The nine bits below therefore determine the whole frame. -/

/-- The canonical form of an input: two pad bits, the "any of the low seven bits" flag in
bit 2, the collision *mask* `lr &&& collision`, and the four flags. -/
def canon (u : Input) : Input :=
  ⟨(u.pad &&& 3) ||| (if (u.pad &&& 127) != 0 then (4 : B) else 0),
   (u.pad &&& 3) &&& u.collision, u.ground, u.suppress, u.arrest, false⟩

/-- **The input quotient is lossless.**  Any input can be replaced by its canonical form
without changing the frame. -/
theorem canon_spec (a : Motion) (u : Input) (h : u.idle = false) :
    update a (canon u) = update a u := by
  obtain ⟨sf, ab, face, dir, run⟩ := a
  obtain ⟨pad, coll, ground, suppress, arrest, idle⟩ := u
  simp only [canon] at h ⊢
  subst h
  have h1 : (((pad &&& 3) ||| (if (pad &&& 127) != 0 then (4 : B) else 0)) &&& 3) = pad &&& 3 := by
    bv_decide
  have h2 : ((((pad &&& 3) ||| (if (pad &&& 127) != 0 then (4 : B) else 0)) &&& 127) != 0)
      = (pad &&& 127 != 0) := by bv_decide
  have h3 : ((if suppress then (0 : B) else pad &&& 3) &&& ((pad &&& 3) &&& coll))
      = ((if suppress then (0 : B) else pad &&& 3) &&& coll) := by
    cases suppress <;> bv_decide
  simp only [update, h1, h2, h3]

theorem canon_pad_lt (u : Input) : (canon u).pad.toNat < 8 := by
  have h : (canon u).pad.ult 8 = true := by
    obtain ⟨pad, coll, ground, suppress, arrest, idle⟩ := u
    simp only [canon]
    cases idle <;> bv_decide
  exact BitVec.ult_iff_toNat_lt.mp h

theorem canon_coll_lt (u : Input) : (canon u).collision.toNat < 4 := by
  have h : (canon u).collision.ult 4 = true := by
    obtain ⟨pad, coll, ground, suppress, arrest, idle⟩ := u
    simp only [canon]
    cases idle <;> bv_decide
  exact BitVec.ult_iff_toNat_lt.mp h

/-- A boolean as a two-element index. -/
def fin2 (b : Bool) : Fin 2 := ⟨if b then 1 else 0, by cases b <;> decide⟩

/-- The `512`-element alphabet of canonical inputs: two pad bits, the "any of the low seven
bits" flag, the collision mask, and the four flags. -/
def inputs : List Input :=
  (List.finRange 8).flatMap fun p =>
  (List.finRange 4).flatMap fun m =>
  (List.finRange 2).flatMap fun s =>
  (List.finRange 2).flatMap fun g =>
  (List.finRange 2).map fun r =>
    ⟨BitVec.ofNat 8 p.val, BitVec.ofNat 8 m.val, g.val = 1, s.val = 1, r.val = 1, false⟩

/-- An input whose pad and collision bytes are already canonical is in the alphabet. -/
theorem mem_inputs_of {pad coll : B} {ground suppress arrest : Bool}
    (hp : pad.toNat < 8) (hc : coll.toNat < 4) :
    (⟨pad, coll, ground, suppress, arrest, false⟩ : Input) ∈ inputs := by
  refine List.mem_flatMap.mpr ⟨⟨pad.toNat, hp⟩, List.mem_finRange _, ?_⟩
  refine List.mem_flatMap.mpr ⟨⟨coll.toNat, hc⟩, List.mem_finRange _, ?_⟩
  refine List.mem_flatMap.mpr ⟨fin2 suppress, List.mem_finRange _, ?_⟩
  refine List.mem_flatMap.mpr ⟨fin2 ground, List.mem_finRange _, ?_⟩
  refine List.mem_map.mpr ⟨fin2 arrest, List.mem_finRange _, ?_⟩
  have hpad : BitVec.ofNat 8 pad.toNat = pad := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcoll : BitVec.ofNat 8 coll.toNat = coll := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [hpad, hcoll, fin2]
  cases ground <;> cases suppress <;> cases arrest <;> simp

/-- Every input has its canonical form in the alphabet. -/
theorem canon_mem (u : Input) : canon u ∈ inputs :=
  mem_inputs_of (pad := (canon u).pad) (coll := (canon u).collision) (canon_pad_lt u) (canon_coll_lt u)

/-- Every input is realised, frame for frame, by a member of `inputs`. -/
theorem exists_mem_inputs (a : Motion) (u : Input) :
    (u.idle = true ∧ cost a u = vint a) ∨
      ∃ k ∈ inputs, update a k = update a u ∧ cost a k = cost a u := by
  by_cases hi : u.idle = true
  · refine Or.inl ⟨hi, ?_⟩
    have hu : update a u = a := by simp [update, hi]
    unfold cost
    rw [hu]
  · refine Or.inr ⟨canon u, canon_mem u, canon_spec a u (by simpa using hi), ?_⟩
    rw [cost, cost, canon_spec a u (by simpa using hi)]

/-! ## The table

A table is a `List (Motion × Nat)`: the accumulated `Σ $57` for states, with a
denotationally simple "keep the best per state" insertion.  Efficiency is irrelevant here --
the table only has to be *correct*, and its evaluation runs once under `native_decide`. -/

/-- One table entry: a state, and the accumulated `Σ $57` seen for it. -/
abbrev St := Motion × Nat

/-- `S` dominates `e` when it beats `e` on `e`'s own state. -/
def Dom (S : List St) (e : St) : Prop := ∃ q ∈ S, q.1 = e.1 ∧ e.2 ≤ q.2

theorem dom_trans {A B : List St} {x : St} (hx : Dom B x) (hAB : ∀ y ∈ B, Dom A y) : Dom A x := by
  obtain ⟨q, hq, hqx, hle⟩ := hx
  obtain ⟨r, hr, hrq, hle'⟩ := hAB q hq
  exact ⟨r, hr, hrq.trans hqx, Nat.le_trans hle hle'⟩

/-- Insert one entry, keeping one entry per state with the best sum. -/
def addEntry (S : List St) (e : St) : List St :=
  if S.any (fun q => (q.1 == e.1) && decide (e.2 ≤ q.2)) then S
  else e :: S.filter (fun q => !(q.1 == e.1))

/-- Inserting an entry dominates the entry and the whole old table. -/
theorem dom_addEntry (S : List St) (e : St) : ∀ x ∈ e :: S, Dom (addEntry S e) x := by
  intro x hx
  unfold addEntry
  by_cases h : S.any (fun q => (q.1 == e.1) && decide (e.2 ≤ q.2)) = true
  · rw [if_pos h]
    rcases List.mem_cons.mp hx with hxe | hxS
    · subst hxe
      obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, beq_iff] at hq'
      exact ⟨q, hq, hq'.1, of_decide_eq_true hq'.2⟩
    · exact ⟨x, hxS, rfl, Nat.le_refl _⟩
  · rw [if_neg h]
    rcases List.mem_cons.mp hx with hxe | hxS
    · subst hxe
      exact ⟨x, by simp, rfl, Nat.le_refl _⟩
    · by_cases he : x.1 = e.1
      · have hnot : ¬∃ q ∈ S, q.1 = e.1 ∧ e.2 ≤ q.2 := by
          rintro ⟨q, hq, hqe, hle⟩
          exact h (List.any_eq_true.mpr ⟨q, hq, by simp [hqe, hle]⟩)
        have hlt : x.2 < e.2 := by
          rcases Nat.lt_or_ge x.2 e.2 with h' | h'
          · exact h'
          · exact absurd ⟨x, hxS, he, h'⟩ hnot
        exact ⟨e, by simp, he.symm, Nat.le_of_lt hlt⟩
      · refine ⟨x, List.mem_cons_of_mem e ?_, rfl, Nat.le_refl _⟩
        refine List.mem_filter.mpr ⟨hxS, ?_⟩
        cases hb : (x.fst == e.fst) <;> simp_all [beq_iff]

/-- Insert a whole list, from the right. -/
def insAll (S T : List St) : List St := T.foldr (fun e acc => addEntry acc e) S

/-- `insAll` dominates every entry of both its arguments. -/
theorem dom_insAll (S T : List St) : ∀ x ∈ T ++ S, Dom (insAll S T) x := by
  induction T with
  | nil =>
      intro x hx
      simp only [List.nil_append] at hx
      exact ⟨x, hx, rfl, Nat.le_refl _⟩
  | cons e T ih =>
      intro x hx
      simp only [insAll, List.foldr_cons, List.cons_append] at hx ⊢
      rcases List.mem_cons.mp hx with hxe | hx'
      · subst hxe
        exact dom_addEntry _ x _ (by simp)
      · exact dom_trans (ih x hx') (fun y hy => dom_addEntry _ e y (List.mem_cons_of_mem e hy))

/-- The successors of one entry: one per canonical input, plus the self-loop of an idle
frame (an idle input leaves the state alone and charges `vint p.1`). -/
def succs (p : St) : List St :=
  inputs.map (fun u => (update p.1 u, p.2 + cost p.1 u)) ++ [(p.1, p.2 + vint p.1)]

/-- One table step. -/
def stepT (S : List St) : List St := S.foldr (fun p acc => insAll acc (succs p)) []

/-- One step dominates all one-step extensions of the table. -/
theorem stepT_dom (S : List St) : ∀ x ∈ S.flatMap succs, Dom (stepT S) x := by
  induction S with
  | nil => intro x hx; simp at hx
  | cons p S ih =>
      intro x hx
      simp only [stepT, List.foldr_cons, List.flatMap_cons] at hx ⊢
      rcases List.mem_append.mp hx with hx | hx
      · exact dom_insAll _ _ x (List.mem_append_left _ hx)
      · exact dom_trans (ih x hx) (fun y hy => dom_insAll _ _ y (List.mem_append_right _ hy))

/-- The table at frame `n`. -/
def layer : Nat → List St
  | 0 => [(entry, 0)]
  | n + 1 => stepT (layer n)

/-- An idle input leaves the state alone. -/
theorem update_of_idle {u : Input} (h : u.idle = true) (x : Motion) : update x u = x := by
  simp [update, h]

/-- **The table dominates every trajectory.** -/
theorem layer_dom {n a s} (h : Ramp n a s) : ∃ q ∈ layer n, q.1 = a ∧ s ≤ q.2 := by
  induction h with
  | start => exact ⟨(entry, 0), by simp [layer], rfl, Nat.le_refl 0⟩
  | next h u ih =>
      rename_i n0 a0 s0
      obtain ⟨q, hq, hq1, hq2⟩ := ih
      rcases exists_mem_inputs q.1 u with ⟨hidle, hc⟩ | ⟨k, hk, hku, hkc⟩
      · -- an idle frame: the self-loop successor
        have hmem : (q.1, q.2 + vint q.1) ∈ (layer n0).flatMap succs :=
          List.mem_flatMap.mpr ⟨q, hq, List.mem_append_right _ (by simp)⟩
        obtain ⟨q', hq', hq'1, hq'2⟩ := stepT_dom (layer n0) _ hmem
        refine ⟨q', hq', ?_, ?_⟩
        · rw [hq'1, hq1]
          exact (update_of_idle hidle _).symm
        · have hc' : cost a0 u = vint a0 := by rw [← hq1]; exact hc
          refine Nat.le_trans ?_ ((by rw [← hq1]; exact hq'2 : q.snd + vint a0 ≤ q'.snd))
          rw [hc']
          exact Nat.add_le_add_right hq2 _
      · -- a canonical input
        have hmem : (update q.1 k, q.2 + cost q.1 k) ∈ (layer _).flatMap succs :=
          List.mem_flatMap.mpr ⟨q, hq, List.mem_append_left _ (List.mem_map.mpr ⟨k, hk, rfl⟩)⟩
        obtain ⟨q', hq', hq'1, hq'2⟩ := stepT_dom (layer _) _ hmem
        refine ⟨q', hq', ?_, ?_⟩
        · rw [hq'1, hku, hq1]
        · rw [hkc, hq1] at hq'2
          exact Nat.le_trans (Nat.add_le_add_right hq2 _) hq'2

/-- The largest sum in a table. -/
def layerMax (S : List St) : Nat := S.foldl (fun m q => max m q.2) 0

theorem le_foldl_max (L : List St) (m : Nat) :
    m ≤ L.foldl (fun m q => max m q.2) m ∧ ∀ q ∈ L, q.2 ≤ L.foldl (fun m q => max m q.2) m := by
  induction L generalizing m with
  | nil => exact ⟨Nat.le_refl m, by simp⟩
  | cons q rest ih =>
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max m q.2)
      refine ⟨Nat.le_trans (Nat.le_max_left ..) h1, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Nat.le_trans (Nat.le_max_right ..) h1
      · exact h2 y hy'

theorem le_layerMax (S : List St) : ∀ q ∈ S, q.2 ≤ layerMax S := (le_foldl_max S 0).2

/-- The best `Σ $57` after `n` frames: the table's largest entry. -/
def rampBound (n : Nat) : Nat := layerMax (layer n)

/-- **The ramp bound at every horizon** (kernel-checked, no `native_decide`). -/
theorem ramp_le_rampBound {n a s} (h : Ramp n a s) : s ≤ rampBound n := by
  obtain ⟨q, hq, _, hle⟩ := layer_dom h
  exact Nat.le_trans hle (le_layerMax _ q hq)

/-- The table's maximum at horizon `30`, i.e. the constant `Room4` assumes. -/
theorem rampBound_30 : rampBound 30 = 341 := by native_decide

/-- **`Σ $57 ≤ 341` over the first thirty frames, for every input sequence.** -/
theorem ramp_30 {a : Motion} {s : Nat} (h : Ramp 30 a s) : s ≤ 341 := by
  have := ramp_le_rampBound h
  rw [rampBound_30] at this
  exact this

/-! ## Attainment

`341` is not slack: the sequence below (pad, collision mask, ground, suppress, arrest, idle)
achieves it, so no smaller constant works.  Verified by the kernel. -/

/-- The attaining 30-frame input sequence, from `tools/endgame/room4_ramp.py`. -/
def witness : List Input :=
  [⟨3, 1, false, false, false, false⟩, ⟨1, 1, false, false, false, false⟩,
   ⟨1, 1, false, false, false, false⟩, ⟨1, 1, false, false, false, false⟩,
   ⟨1, 1, false, false, false, false⟩, ⟨1, 1, false, false, false, false⟩,
   ⟨1, 1, false, false, false, false⟩, ⟨1, 1, false, false, false, false⟩,
   ⟨1, 1, false, false, false, false⟩, ⟨1, 1, false, false, false, false⟩,
   ⟨1, 1, false, false, false, false⟩, ⟨1, 1, false, false, false, false⟩,
   ⟨1, 1, false, false, false, false⟩, ⟨1, 1, false, false, false, false⟩,
   ⟨1, 1, false, false, false, false⟩, ⟨1, 1, false, false, false, false⟩,
   ⟨1, 1, false, false, false, false⟩, ⟨3, 1, false, false, false, false⟩,
   ⟨3, 1, false, false, false, false⟩, ⟨3, 1, false, false, false, false⟩,
   ⟨3, 1, false, false, false, false⟩, ⟨3, 1, false, false, false, false⟩,
   ⟨3, 1, false, false, false, false⟩, ⟨3, 1, false, false, false, false⟩,
   ⟨3, 1, false, false, false, false⟩, ⟨3, 1, false, false, false, false⟩,
   ⟨1, 1, false, false, false, false⟩, ⟨3, 1, false, false, false, false⟩,
   ⟨1, 1, false, false, false, false⟩, ⟨0, 0, false, false, false, false⟩]

/-- Fold a pad sequence through the modeled room. -/
def runTrail (us : List Input) (p : St) : St :=
  us.foldl (fun q u => (update q.1 u, q.2 + cost q.1 u)) p

theorem ramp_runTrail (us : List Input) (p : St) (n : Nat) (h : Ramp n p.1 p.2) :
    Ramp (n + us.length) (runTrail us p).1 (runTrail us p).2 := by
  induction us generalizing p n with
  | nil => simpa [runTrail] using h
  | cons u us ih =>
      simp only [runTrail, List.foldl_cons, List.length_cons]
      have h' := ih (p := (update p.1 u, p.2 + cost p.1 u)) (n := n + 1) (h.next u)
      simpa [runTrail, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'

/-- The witness reaches `s = 341` in exactly thirty frames. -/
theorem ramp_341_attained :
    Ramp 30 (runTrail witness (entry, 0)).1 341 := by
  have h := ramp_runTrail witness (entry, 0) 0 .start
  have hlen : witness.length = 30 := by decide
  have hsum : (runTrail witness (entry, 0)).2 = 341 := by decide
  rw [hlen, Nat.zero_add] at h
  rw [hsum] at h
  exact h

/-- Twin of `ramp_341_attained` with the sum spelled out as the witness trajectory's. -/
theorem ramp_341_attained' : ∃ a s, Ramp 30 a s ∧ s = 341 ∧ s ≤ 341 :=
  ⟨_, _, ramp_341_attained, rfl, ramp_30 ramp_341_attained⟩


/-! ## `341` is the least valid ramp constant

`NesMario/Endgame/Room4.lean` builds its tightness arithmetic (`l4_695_short_of_threshold`) on
`341 + 24*(n-30)`; the constant enters there through `WaterRoom.ramp_bound`, whose DP alphabet
is the four pad directions.  This file re-derives the same `341` over the finer
`Room4WaterStep.update` alphabet (256 canonical inputs) *and* attains it, so no sharper ramp
analysis can improve that arithmetic. -/

/-- **No constant below `341` bounds the room's thirty-frame ramp.** -/
theorem ramp_constant_least (B : Nat) (hB : ∀ a s, Ramp 30 a s → s ≤ B) : 341 ≤ B :=
  hB _ 341 ramp_341_attained

end NesMario.Room4Ramp
