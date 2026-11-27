import NesMario.Bounds.Blocks
import NesMario.Endgame.L4DP

/-! Lower bound to contact with the decoded 8-4 water pipe. The machine-to-model
simulation and provenance of live block-buffer cells are separate obligations. -/
namespace NesMario.WaterRoom
open L4DP Bounds

/-- `$96a5 -> $986f`: small object 9 writes `$6b` at its row and `$6c` one row below. -/
def pipeBottoms : List (Nat × Nat) :=
  ((decodeArea 2).filter (fun o ↦ o.kind == 0 && o.id == 9)).map (fun o ↦ (o.x / 16, o.row + 1))

set_option maxRecDepth 16000 in
theorem water_pipe_layout : pipeBottoms = [(68, 6)] := by decide

/-- `$dd66/$dd87` visit offsets 3,4 and then 5,6 of the selected seven-byte set. -/
def SideIndex (i : Nat) : Prop := ∃ base ∈ [0, 7, 14], ∃ off ∈ [3, 4, 5, 6], i = base + off

theorem side_reach {i : Nat} (h : SideIndex i) : xA i ≤ 13 := by
  obtain ⟨b, hb, k, hk, rfl⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb hk
  rcases hb with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl <;> decide

/-- If the sampled world cell belongs to the decoded water-pipe bottom, even the longest
right-facing probe requires Mario's integer X to be at least 1075. No Y assumption. -/
theorem contact_min {x24 i row : Nat} (hi : SideIndex i)
    (hit : ((x24 / 256 + xA i) / 16, row) ∈ pipeBottoms) : 275200 ≤ x24 := by
  rw [water_pipe_layout, List.mem_singleton] at hit
  have hc := congrArg Prod.fst hit
  change (x24 / 256 + xA i) / 16 = 68 at hc
  have := side_reach hi
  omega

/-- World columns that share a physical column repeat every 32 columns. The current
write slot may already contain the incoming column, so exclude both ends. -/
theorem stable_slot_unique {c k cursor : Nat} (hc : c < cursor ∧ cursor < c + 32)
    (hk : k < cursor ∧ cursor < k + 32) (hs : c % 32 = k % 32) : c = k := by omega

/-- The address formula of the scrolling two-bank buffer, for comparison to the ROM probe. -/
def slot (c row : Nat) : Nat := 0x500 + 0xD0 * (c / 16 % 2) + c % 16 + row * 16

theorem probe_address (px y i : Nat) :
    cellAddr (px % 256) (px / 256) i + rowOff y i =
      slot ((px + xA i) / 16) (rowOff y i / 16) := by
  unfold cellAddr bufBase bufSel colInBuffer slot
  have hr := rowOff_mod16 y i
  have h : px / 256 + (px % 256 + xA i) / 256 = (px + xA i) / 256 := by omega
  rw [h]
  omega

/-! Dynamic-programming coverage. Track the first lookup, so replacement is sound even
without assuming the accumulator has unique keys. -/
private abbrev Scores := List (St × Nat)
private def key (x : St) (p : St × Nat) : Bool := decide (p.1 = x)
private def Covers (xs : Scores) (x : St) (v : Nat) : Prop :=
  ∃ w, v ≤ w ∧ xs.find? (key x) = some (x, w)

private theorem lookup_replace (xs : Scores) (x : St) (e : St × Nat) :
    (xs.map (fun q ↦ if q.1 = e.1 then e else q)).find? (key x) =
      (xs.find? (key x)).map (fun q ↦ if q.1 = e.1 then e else q) := by
  rw [List.find?_map]
  congr 2
  funext q
  by_cases h : q.1 = e.1 <;> simp [key, h]

private theorem merge_covers {xs : Scores} {x : St} {v : Nat} (e : St × Nat)
    (h : Covers xs x v ∨ (e.1 = x ∧ v ≤ e.2)) : Covers (merge xs e) x v := by
  unfold merge
  change Covers (match xs.find? (key e.1) with
    | some p => if p.2 < e.2 then xs.map (fun q ↦ if q.1 = e.1 then e else q) else xs
    | none => xs ++ [e]) x v
  rcases e with ⟨y, t⟩
  by_cases he : y = x
  · subst y
    cases hf : xs.find? (key x) with
    | none =>
      rcases h with ⟨w, _, hw⟩ | ⟨_, hv⟩
      · simp_all
      · exact ⟨t, hv, by simp [hf, key]⟩
    | some p =>
      have hp := List.find?_some hf
      obtain ⟨u, w⟩ := p
      simp [key] at hp
      subst u
      have hv : v ≤ w ∨ v ≤ t := by
        rcases h with ⟨z, hv, hz⟩ | ⟨_, hv⟩
        · simp_all
        · exact Or.inr hv
      by_cases hlt : w < t
      · exact ⟨t, by omega, by
          simp only [ite_eq_left hlt]
          rw [lookup_replace xs x (x,t), hf]
          simp⟩
      · exact ⟨w, by omega, by simpa [hlt] using hf⟩
  · obtain ⟨w, hv, hw⟩ : Covers xs x v := h.resolve_right (fun h ↦ he h.1)
    refine ⟨w, hv, ?_⟩
    cases hf : xs.find? (key (y,t).1) with
    | none => simp [hw]
    | some p =>
      by_cases hlt : p.2 < t
      · simp only [ite_eq_left hlt]
        rw [lookup_replace xs x (y,t), hw]
        simp [Ne.symm he]
      · simpa [hlt] using hw

private theorem fold_covers (es acc : Scores) (x : St) (v : Nat)
    (h : Covers acc x v ∨ ∃ w, (x, w) ∈ es ∧ v ≤ w) : Covers (es.foldl merge acc) x v := by
  induction es generalizing acc with
  | nil => simpa using h
  | cons e es ih =>
    apply ih
    rcases h with h | ⟨w, hw, hv⟩
    · exact Or.inl (merge_covers e (.inl h))
    · rcases List.mem_cons.mp hw with rfl | h'
      · exact Or.inl (merge_covers _ (.inr ⟨rfl, hv⟩))
      · exact Or.inr ⟨w, h', hv⟩

/-- All executions of the water abstraction, not just the movie's button sequence. -/
inductive Run : Nat → St → Nat → Prop where
  | start : Run 0 ⟨0, 0, 0, 1⟩ 0
  | next {n x v} (r : Run n x v) (d : Fin 4) :
      Run (n+1) (step x d.val).1 (v + (step x d.val).2)

private theorem covered {n x v} (r : Run n x v) : Covers (dp n) x v := by
  induction r with
  | start => exact ⟨0, Nat.le_refl _, rfl⟩
  | @next n x v r d ih =>
    obtain ⟨w, hw, hf⟩ := ih
    have hd : ∀ k : Fin 4, k.val ∈ pads := by decide
    apply fold_covers
    exact Or.inr ⟨_, List.mem_flatMap.mpr ⟨(x,w), List.mem_of_find?_eq_some hf,
      List.mem_map.mpr ⟨d.val, hd d, rfl⟩⟩, Nat.add_le_add_right hw _⟩

private theorem fold_max (xs : Scores) (a : Nat) :
    a ≤ xs.foldl (fun m p ↦ max m p.2) a ∧
      ∀ p ∈ xs, p.2 ≤ xs.foldl (fun m q ↦ max m q.2) a := by
  induction xs generalizing a with
  | nil => simp
  | cons e es ih =>
    obtain ⟨ha, hall⟩ := ih (max a e.2)
    refine ⟨Nat.le_trans (Nat.le_max_left ..) ha, fun p hp ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Nat.le_trans (Nat.le_max_right ..) ha
    · exact hall p hp

theorem ramp_bound {x v} (r : Run 30 x v) : v ≤ 341 := by
  obtain ⟨w, hw, hf⟩ := covered r
  rw [← l4_dp_max]
  exact Nat.le_trans hw ((fold_max (dp 30) 0).2 (x,w) (List.mem_of_find?_eq_some hf))

private theorem step_cap (x : St) (d : Nat) : (step x d).2 ≤ 24 := by
  have clamp (v : Nat) : (if v > 24 then 24 else v) ≤ 24 := by split <;> omega
  exact clamp _

private theorem envelope {n x v} (r : Run n x v) :
    v ≤ 24*n ∧ (30 ≤ n → v ≤ 341 + 24*(n-30)) := by
  induction r with
  | start => simp
  | @next n x v r d ih =>
    have := step_cap x d.val
    refine ⟨by omega, fun hn ↦ ?_⟩
    by_cases h : n + 1 = 30
    · have rr := Run.next r d
      rw [h] at rr
      have := ramp_bound rr
      omega
    · have := ih.2 (by omega)
      omega

/-- Public form of the speed envelope: the per-frame cap, and the 341-unit ramp followed by
the cap. Exposed so that entry-position variants (see `Room4EntryState`) can reuse it. -/
theorem speed_envelope {n x v} (r : Run n x v) :
    v ≤ 24*n ∧ (30 ≤ n → v ≤ 341 + 24*(n-30)) :=
  envelope r

/-- A necessary time for contact, not a statement about all machine-level room exits.
The dominance premise is an upper bound; it does not require exact equality of travel. -/
theorem frames_to_pipe {n x v pos i row} (r : Run n x v) (hx : pos ≤ 14336 + 16*v)
    (hi : SideIndex i) (hit : ((pos / 256 + xA i) / 16, row) ∈ pipeBottoms) : 696 ≤ n := by
  have := contact_min hi hit
  obtain ⟨ha, hb⟩ := envelope r
  by_cases h : 30 ≤ n
  · have := hb h
    omega
  · omega

/-- Live-RAM version. The terrain hypothesis is a property of a window of the scrolling
buffer, independent of Mario and of his chosen probe. It is not asserted for stale slots. -/
theorem frames_to_live_bottom {n x v pos i y cursor} (r : Run n x v)
    (hx : pos ≤ 14336 + 16*v) (hi : SideIndex i) (ram : Nat → Nat)
    (terrain : ∀ c row, c < cursor → cursor < c + 32 → row < 13 →
      isPipeBottom (ram (slot c row)) = true → (c, row) ∈ pipeBottoms)
    (resident : let c := (pos / 256 + xA i) / 16; c < cursor ∧ cursor < c + 32)
    (rowOK : rowOff y i / 16 < 13)
    (hit : isPipeBottom (metatile ram (pos / 256 % 256) (pos / 256 / 256) y i) = true) :
    696 ≤ n := by
  unfold metatile at hit
  rw [probe_address] at hit
  exact frames_to_pipe r hx hi (terrain _ _ resident.1 resident.2 rowOK hit)

end NesMario.WaterRoom
