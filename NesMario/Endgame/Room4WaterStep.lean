import NesMario.Endgame.Room4Simulation
import Std.Tactic.BVDecide

/-! Controller-independent bounds for the normal ground/swim horizontal update in room 4.
The instruction transcription is *not* a proof of coverage of whole `NesMario.step` frames.
The parameters deliberately allow arbitrary collision masks, ground/swim choices, and arrests. -/
namespace NesMario.Room4WaterStep

abbrev B := BitVec 8
abbrev W := BitVec 16

structure Motion where
  sf : W       -- $57:$0705
  abs : B      -- $0700; may be stale after a wall sets just $57 to zero
  face : B     -- $33
  dir : B      -- $45
  running : B  -- $0703

structure Input where
  pad : B
  collision : B
  ground : Bool  -- on-ground rather than swimming handler
  suppress : Bool -- force effective L/R to zero (admitted even when not crouching)
  arrest : Bool  -- post-move horizontal collision
  idle : Bool    -- no update, e.g. pause

def hi (w : W) : B := w.extractLsb' 8 8
def frac (w : W) : B := w.extractLsb' 0 8
def abs8 (b : B) := if b.msb then -b else b
def v (a : Motion) : W := if a.sf.msb then 0 else a.sf
def c (a : Motion) : W := if a.face = a.dir then 0 else 152

def entry : Motion := ⟨0, 0, 1, 0, 0⟩

/-- `$b51c..$b58b`, `$b58f..$b623`, `$b35a` / `$b393`, `$b141`, then an optional
`$b02c` / `$df6d` arrest. The two table selections here are specialized to AreaType=0,
normal play (not entrance); the invariant excludes the fast-table entries. -/
def update (a : Motion) (u : Input) : Motion := Id.run do
  if u.idle then return a
  let single : W := if a.running != 0 || a.abs ≥ 33 then 208 else 152
  let adder := if a.face = a.dir then single else single + single
  let raw := u.pad &&& 3
  let lr := if u.suppress then 0 else raw
  let skid := u.pad &&& 127 != 0 && raw != a.dir && a.abs < 11
  let old := if skid then 0 else a.sf
  let f := if lr != 0 then lr else a.face
  let d := if skid then a.face else a.dir
  let mask := lr &&& u.collision
  let impose := u.ground || lr != 0
  let right : Bool := mask &&& 1 != 0 || (mask == 0 && old.msb)
  let moved := if !impose || (mask == 0 && hi old == 0) then old else
    let w := bif right then old + adder else old - adder
    let cap : B := if u.ground then 16 else 24
    let s := bif right then (if (hi w - cap).msb then hi w else cap)
             else (if (hi w + cap).msb then -cap else hi w)
    s ++ frac w
  let speed := hi moved
  let abs := if impose then abs8 speed else a.abs
  let dir := if speed == 0 then d else if speed.msb then 2 else 1
  let running := if a.abs ≥ 28 then a.abs else
    if u.pad &&& 127 != 0 && raw == a.dir then 0 else a.running
  return ⟨if u.arrest then (0 : B) ++ frac moved else moved, abs, f, dir, running⟩

/-- `$0700` may lag when the speed byte is zero. No equality to a stale byte is needed there. -/
def Inv (a : Motion) : Prop := a.abs ≤ 24 ∧ abs8 (hi a.sf) ≤ 24 ∧ a.running = 0 ∧
  (hi a.sf ≠ 0 → a.abs = abs8 (hi a.sf) ∧ a.dir = (if a.sf.msb then 2 else 1))

private theorem closed (a : Motion) (u : Input) (h : Inv a) : Inv (update a u) := by
  rcases a with ⟨_, _, _, _, _⟩; rcases u with ⟨_, _, _, _, _, _⟩
  rename_i idle; cases idle <;> simp [update, Inv, abs8, hi, frac] at * <;> bv_decide

private theorem gainSkid (a : Motion) (u : Input) (h : Inv a) :
    let b := update a u
    v b ≤ max 304 (v a + c a + 152) ∧ (v a < 2816 → c b ≠ 0 → v b ≤ max 559 (v a)) := by
  rcases a with ⟨_, _, _, _, _⟩; rcases u with ⟨_, _, _, _, _, _⟩
  rename_i idle; cases idle <;> simp [update, Inv, v, c, hi, frac, abs8, max] at * <;> bv_decide

private theorem second (u z : Input) :
    let b := update (update entry u) z
    c b ≠ 0 → v b ≤ 456 := by
  rcases u with ⟨_, _, _, _, _, i⟩; rcases z with ⟨_, _, _, _, _, j⟩
  cases i <;> cases j <;> simp [update, entry, v, c, hi, frac, abs8] <;> bv_decide

/-- The field bounds as natural numbers, without modular wrap. -/
private theorem localBounds {a : Motion} (u : Input) (ha : Inv a) :
    let b := update a u
    (v b).toNat / 256 ≤ 24 ∧ (v b).toNat ≤ max 304 ((v a).toNat + (c a).toNat + 152) ∧
    ((v a).toNat < 2816 → (c b).toNat ≠ 0 → (v b).toNat ≤ max 559 (v a).toNat) := by
  let b := update a u
  have hb := closed a u ha
  have cap (x : Motion) (hx : Inv x) : v x ≤ 6399 := by
    rcases x with ⟨_, _, _, _, _⟩; simp [Inv, v, abs8, hi] at *; bv_decide
  have g := gainSkid a u ha
  have vb := cap b hb
  have va := cap a ha
  have ca : c a ≤ 152 := by unfold c; split <;> decide
  change (v b).toNat ≤ 6399 at vb
  change (v a).toNat ≤ 6399 at va
  change (c a).toNat ≤ 152 at ca
  have transMax (w l r : W) : w ≤ max l r ↔ w.toNat ≤ max l.toNat r.toNat := by
    change w.toNat ≤ (if l ≤ r then r else l).toNat ↔ _
    split
    · rename_i h; rw [Nat.max_eq_right (show l.toNat ≤ r.toNat from h)]
    · rename_i h; rw [Nat.max_eq_left (Nat.le_of_not_ge (show ¬ l.toNat ≤ r.toNat from h))]
  obtain ⟨hg, hs⟩ := g
  rw [transMax] at hg
  simp only [BitVec.toNat_add] at hg
  change (v _).toNat ≤ max 304 ((((v a).toNat + (c a).toNat) % 65536 + 152) % 65536) at hg
  refine ⟨by change (v b).toNat / 256 ≤ 24; omega, by omega, ?_⟩
  intro low diff
  have h := hs (show v a < 2816 from low) (by intro e; apply diff; rw [e]; rfl)
  exact (transMax ..).mp h

/-- Frames reachable from the entry tuple by any of the modeled paths. -/
inductive Prefix : Nat → Motion → Prop where
  | start : Prefix 0 entry
  | next {n a} : Prefix n a → (u : Input) → Prefix (n+1) (update a u)

private theorem invariant {n a} (p : Prefix n a) : Inv a := by
  induction p with
  | start => unfold Inv entry; decide
  | next _ u ih => exact closed _ u ih

/-- All four numerical obligations on the modeled room paths, including the smaller ceilings
on moves one and two. The controller and nuisance fields of `Input` are universally quantified. -/
theorem prefix_bounds {t a} (p : Prefix t a) (u : Input) :
    let b := update a u
    (v b).toNat / 256 ≤ 24 ∧ (v b).toNat ≤ max 304 ((v a).toNat + (c a).toNat + 152) ∧
    ((v a).toNat < 2816 → (c b).toNat ≠ 0 →
      (v b).toNat ≤ max (min 559 (152*(t+2))) (v a).toNat) := by
  obtain ⟨hc,hg,hs⟩ := localBounds u (invariant p)
  refine ⟨hc,hg,?_⟩; intro low diff
  have h := hs low diff
  cases p with
  | start => change (v _).toNat ≤ max 304 (0 + 152 + 152) at hg; exact hg
  | next prev z =>
    cases prev with
    | start => have q := second z u (by intro e; apply diff; rw [e]; rfl)
               change (v _).toNat ≤ 456 at q; omega
    | next => omega

private def byteAt (m : Nes) (k : Nat) : B := BitVec.ofNat 8 (Smb.r8 m.ram k)

def project (m : Nes) : Motion :=
  ⟨byteAt m 0x57 ++ byteAt m 0x705, byteAt m 0x700, byteAt m 0x33, byteAt m 0x45,
   byteAt m 0x703⟩

private theorem byteVal (m : Nes) (k : Nat) : (byteAt m k).toNat = Smb.r8 m.ram k := by
  unfold byteAt Smb.r8; split <;> simp

private theorem valPair (s f : B) :
    (if (s ++ f).msb then (0 : W) else s ++ f).toNat =
      Room4Simulation.forward s.toNat f.toNat := by
  unfold Room4Simulation.forward
  by_cases h : s < 128
  · have hm : (s ++ f).msb = false := by bv_decide
    simpa [hm, show s.toNat < 128 from h, BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm]
      using (Nat.shiftLeft_add_eq_or_of_lt (i := 8) f.isLt s.toNat).symm
  · have hm : (s ++ f).msb = true := by bv_decide
    simp [hm, show ¬ s.toNat < 128 from h]

private theorem project_v (m : Nes) : (v (project m)).toNat = Room4Simulation.velocity m := by
  unfold v project; rw [valPair, byteVal, byteVal]; rfl

private theorem project_c (m : Nes) : (c (project m)).toNat = Room4Simulation.credit m := by
  simp only [c, project, Room4Simulation.credit, ← byteVal m 0x33, ← byteVal m 0x45,
    BitVec.toNat_inj]; split <;> simp_all

/-- The remaining frame-level ROM obligation is path coverage on the room prefix, not a
numerical speed assumption. The witness may use filtered pad bits ($06fc). -/
theorem bounds_of_paths {m : Nat → Nes} {n : Nat} (start : project (m 0) = entry)
    (paths : ∀ t < n, ∃ u, project (m (t+1)) = update (project (m t)) u) :
    Room4Simulation.FrameBounds m n := by
  have reach (t : Nat) (ht : t ≤ n) : Prefix t (project (m t)) := by
    induction t with
    | zero => rw [start]; exact .start
    | succ t ih => obtain ⟨u, hu⟩ := paths t (by omega); rw [hu]; exact .next (ih (by omega)) u
  have each (t : Nat) (ht : t < n) :
      Room4Simulation.velocity (m (t+1)) / 256 ≤ 24 ∧
      Room4Simulation.velocity (m (t+1)) ≤ max 304
        (Room4Simulation.velocity (m t) + Room4Simulation.credit (m t) + 152) ∧
      (Room4Simulation.velocity (m t) < 2816 → Room4Simulation.credit (m (t+1)) ≠ 0 →
        Room4Simulation.velocity (m (t+1)) ≤ max (min 559 (152*(t+2)))
          (Room4Simulation.velocity (m t))) := by
    obtain ⟨u,hu⟩ := paths t ht
    have h := prefix_bounds (reach t (by omega)) u
    dsimp only at h; rw [← hu, project_v, project_v, project_c, project_c] at h
    exact h
  exact ⟨by rw [← project_v, start]; rfl, fun t ht ↦ (each t ht).1,
    fun t ht _ ↦ (each t ht).2.1, fun t ht _ ↦ (each t ht).2.2⟩

end NesMario.Room4WaterStep
