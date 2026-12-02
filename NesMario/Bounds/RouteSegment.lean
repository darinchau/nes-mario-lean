import NesMario.Bounds.RouteDomain
import NesMario.Bounds.RouteHeight

/-!
# Reset-aware route walks

A normal forward step is not the only route event in a successful run.  A death or
level restart can reset the level and area while retaining the world.  This file adds
that event explicitly and keeps forward path reasoning on clean segments.
-/

namespace NesMario.Bounds

open NesMario

/-- The level/area reset target, retaining the current world. -/
def resetTarget (before : RouteKey) : RouteKey := ⟨before.world, 0, 0⟩

/-- A Boolean test for a nontrivial reset to any valid level-zero/area-zero key. -/
def isReset (before after : RouteKey) : Bool :=
  !(before == after) && after.level == 0 && after.area == 0 && routeKeys.contains after

/-- The semantic counterpart of `isReset`.  The world may change on a menu/game-over
restart; validity of the destination is part of the event. -/
def RouteReset (before after : RouteKey) : Prop :=
  before ≠ after ∧ after.level = 0 ∧ after.area = 0 ∧ after.Valid

/-- A frame may follow the forward graph or perform an explicit reset. -/
def RouteStepOrReset (before after : RouteKey) : Prop :=
  RouteStep before after ∨ RouteReset before after

/-- A finite raw trace with forward and reset events. -/
def routeWalk : List RouteKey → Prop
  | [] => True
  | [_] => True
  | before :: after :: rest =>
      RouteStepOrReset before after ∧ routeWalk (after :: rest)

/-- A computable predicate saying that a raw trace contains no nontrivial reset. -/
def noReset : List RouteKey → Bool
  | [] => true
  | [_] => true
  | before :: after :: rest => !isReset before after && noReset (after :: rest)

set_option maxRecDepth 100000 in
theorem routeReset_iff {before after : RouteKey} :
    RouteReset before after ↔ isReset before after = true := by
  simp only [RouteReset, isReset, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    List.contains_iff_mem, mem_routeKeys_iff_valid, and_assoc]
  constructor
  · rintro ⟨hne, hlevel, harea, hvalid⟩
    have hb : (before == after) = false := by
      cases hb : before == after with
      | false => rfl
      | true => exact (hne (beq_iff_eq.mp hb)).elim
    exact ⟨hb, hlevel, harea, hvalid⟩
  · rintro ⟨hb, hlevel, harea, hvalid⟩
    refine ⟨?_, hlevel, harea, hvalid⟩
    intro heq
    have hb' : (before == after) = true := beq_iff_eq.mpr heq
    rw [hb'] at hb
    contradiction

set_option maxRecDepth 100000 in
theorem worldSize_pos {world : Nat} (hworld : world < 8) : 0 < worldSize world := by
  have hc : world = 0 ∨ world = 1 ∨ world = 2 ∨ world = 3 ∨ world = 4 ∨
      world = 5 ∨ world = 6 ∨ world = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Resetting level and area preserves validity when the source world is valid. -/
theorem routeReset_valid {before after : RouteKey}
    (_hbefore : before.Valid) (hreset : RouteReset before after) : after.Valid := by
  exact hreset.2.2.2

/-- The extended relation preserves valid route keys. -/
theorem routeStepOrReset_valid {before after : RouteKey}
    (hbefore : before.Valid) (hstep : RouteStepOrReset before after) : after.Valid := by
  rcases hstep with hstep | hreset
  · exact routeStep_valid hbefore hstep
  · exact routeReset_valid hbefore hreset

/-- In a no-reset walk, every event is an ordinary forward step. -/
theorem routeStepPath_of_walk_noReset : ∀ keys : List RouteKey,
    routeWalk keys → noReset keys = true → routeStepPath keys
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | before :: after :: rest, hwalk, hno => by
    have hno' : isReset before after = false ∧ noReset (after :: rest) = true := by
      simpa only [noReset, Bool.and_eq_true, Bool.not_eq_true'] using hno
    have hstep : RouteStep before after := by
      rcases hwalk.1 with hstep | hreset
      · exact hstep
      · have htrue : isReset before after = true := routeReset_iff.mp hreset
        rw [hno'.1] at htrue
        contradiction
    exact ⟨hstep, routeStepPath_of_walk_noReset (after :: rest) hwalk.2 hno'.2⟩

/-- Prepend one forward step to a compressed clean path. -/
theorem compressKeys_cons_of_step {before after : RouteKey} {rest : List RouteKey}
    (hstep : RouteStep before after)
    (hp : routePath (compressKeys (after :: rest)) = true) :
    routePath (compressKeys (before :: after :: rest)) = true := by
  by_cases heq : before = after
  · subst after
    simpa [compressKeys] using hp
  · have hhead := compressKeys_head? after rest
    cases hcomp : compressKeys (after :: rest) with
    | nil =>
      rw [hcomp] at hhead
      simp at hhead
    | cons key keys =>
      have hkey : key = after := by
        rw [hcomp] at hhead
        injection hhead
      subst key
      have hp' : routePath (after :: keys) = true := by
        simpa [hcomp] using hp
      have hany : (routeEdges before).any (fun e => e.dest == after) = true := by
        rcases hstep with heq' | ⟨e, he, hdest⟩
        · exact (heq heq').elim
        · apply List.any_eq_true.mpr
          exact ⟨e, he, by simp [hdest]⟩
      simp only [compressKeys, heq, ↓reduceIte, hcomp, routePath, hany, hp', Bool.true_and]

/-- The RAM image of a normal level/death reset: retain the world and clear level/area. -/
def levelResetRam (ram : Smb.Ram) : Smb.Ram :=
  ((ram.set! 0x75f (UInt8.ofNat (Smb.worldNumber ram))).set! 0x760 0).set! 0x75c 0

/-- The level-reset writes project exactly to `resetTarget`. -/
theorem ramRouteKey_levelReset (ram : Smb.Ram) (hsize : ram.size = 0x800)
    (hvalid : (ramRouteKey ram).Valid) :
    ramRouteKey (levelResetRam ram) = resetTarget (ramRouteKey ram) := by
  unfold levelResetRam
  rw [ramRouteKey_world_reset_set ram hsize (UInt8.ofNat (Smb.worldNumber ram))]
  simp only [resetTarget, ramRouteKey]
  have hw : Smb.worldNumber ram < 8 := hvalid.1
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

/-- A nontrivial level-reset write is an explicit reset event. -/
theorem routeReset_levelReset (ram : Smb.Ram) (hsize : ram.size = 0x800)
    (hvalid : (ramRouteKey ram).Valid)
    (hne : ramRouteKey ram ≠ resetTarget (ramRouteKey ram)) :
    RouteReset (ramRouteKey ram) (ramRouteKey (levelResetRam ram)) := by
  have hkey := ramRouteKey_levelReset ram hsize hvalid
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    apply hne
    exact heq.trans hkey
  · rw [hkey]
    rfl
  · rw [hkey]
    rfl
  · rw [hkey]
    exact ⟨hvalid.1, by simp [resetTarget], worldSize_pos hvalid.1⟩

/-- A level-reset write is either a no-op forward step or an explicit reset. -/
theorem routeStepOrReset_levelReset (ram : Smb.Ram) (hsize : ram.size = 0x800)
    (hvalid : (ramRouteKey ram).Valid) :
    RouteStepOrReset (ramRouteKey ram) (ramRouteKey (levelResetRam ram)) := by
  by_cases hne : ramRouteKey ram = resetTarget (ramRouteKey ram)
  · left
    left
    exact hne.trans (ramRouteKey_levelReset ram hsize hvalid).symm
  · exact Or.inr (routeReset_levelReset ram hsize hvalid hne)

/-- The clean-suffix condition needed by the forward-path argument. -/
theorem routePath_compress_of_walk_noReset (keys : List RouteKey)
    (hwalk : routeWalk keys) (hno : noReset keys = true) :
    routePath (compressKeys keys) = true :=
  compressKeys_routePath keys (routeStepPath_of_walk_noReset keys hwalk hno)

/-- A reset-aware machine law; unlike `MachineRouteStepLaw`, this permits level resets. -/
def MachineRouteWalkLaw (entry : Nes) : Prop :=
  ∀ pads : List UInt8, ∀ pad : UInt8,
    RouteStepOrReset (machineRouteKey (Endgame.run NesMario.step entry pads))
      (machineRouteKey (NesMario.step pad (Endgame.run NesMario.step entry pads)))

/-- A prefix-indexed reset-aware law gives a walk on every raw machine key trace. -/
theorem routeWalk_machineKeyTrace (entry : Nes) (pads : List UInt8)
    (hlaw : MachineRouteWalkLaw entry) : routeWalk (machineKeyTrace entry pads) := by
  induction pads generalizing entry with
  | nil => trivial
  | cons pad pads ih =>
    cases pads with
    | nil =>
      simp only [machineKeyTrace, machineRams_cons, machineRams_nil, List.map_cons,
        List.map_nil, routeWalk]
      exact ⟨hlaw [] pad, trivial⟩
    | cons next rest =>
      simp only [machineKeyTrace, machineRams_cons, List.map_cons, routeWalk]
      exact ⟨hlaw [] pad, ih (NesMario.step pad entry) (by
        intro qs pad'
        exact hlaw (pad :: qs) pad')⟩

/-- Validity induction for the reset-aware machine law. -/
theorem machineRouteValid_of_walkLaw (entry : Nes)
    (h0 : (machineRouteKey entry).Valid) (hlaw : MachineRouteWalkLaw entry) :
    MachineRouteValid entry := by
  intro pads
  induction pads generalizing entry with
  | nil =>
    intro key hk
    have hk' : key = machineRouteKey entry := by
      simpa [machineKeyTrace, machineRams, machineRouteKey] using hk
    simpa [hk'] using h0
  | cons pad pads ih =>
    intro key hk
    have hstep : RouteStepOrReset (machineRouteKey entry)
        (machineRouteKey (NesMario.step pad entry)) := hlaw [] pad
    have hnext : (machineRouteKey (NesMario.step pad entry)).Valid :=
      routeStepOrReset_valid h0 hstep
    have hlawnext : MachineRouteWalkLaw (NesMario.step pad entry) := by
      intro qs pad'
      exact hlaw (pad :: qs) pad'
    simp only [machineKeyTrace, machineRams, List.map_cons, List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact h0
    · exact ih (NesMario.step pad entry) hnext hlawnext key hk

/-- Split a raw trace immediately before every reset.  Segment endpoints are retained;
the reset transition itself is represented by the boundary between adjacent segments. -/
def splitResets : List RouteKey → List (List RouteKey)
  | [] => []
  | [key] => [[key]]
  | before :: after :: rest =>
      let tail := splitResets (after :: rest)
      if isReset before after then [before] :: tail
      else
        match tail with
        | [] => [[before]]
        | segment :: segments => (before :: segment) :: segments

/-- Splitting a nonempty trace produces at least one segment. -/
theorem splitResets_nonempty : ∀ keys : List RouteKey, keys ≠ [] → splitResets keys ≠ []
  | [], h => (h rfl).elim
  | [_], _ => by simp [splitResets]
  | before :: after :: rest, _ => by
    by_cases hr : isReset before after = true
    · simp [splitResets, hr]
    · cases hs : splitResets (after :: rest) with
      | nil => simp [splitResets, hr, hs]
      | cons segment segments => simp [splitResets, hr, hs]

/-- The first segment starts at the first key of a nonempty trace. -/
theorem splitResets_head : ∀ keys : List RouteKey, keys ≠ [] →
    ∃ segment segments, splitResets keys = segment :: segments ∧
      segment.head? = keys.head?
  | [], h => (h rfl).elim
  | [key], _ => ⟨[key], [], rfl, rfl⟩
  | before :: after :: rest, _ => by
    by_cases hr : isReset before after = true
    · refine ⟨[before], splitResets (after :: rest), ?_, rfl⟩
      simp [splitResets, hr]
    · have hf : isReset before after = false := by
        cases h : isReset before after <;> simp_all
      cases hs : splitResets (after :: rest) with
      | nil => exact (splitResets_nonempty (after :: rest) (by simp) hs).elim
      | cons segment segments =>
        refine ⟨before :: segment, segments, ?_, rfl⟩
        simp [splitResets, hf, hs]

/-- Splitting preserves every raw frame key and its order. -/
theorem flatten_splitResets : ∀ keys : List RouteKey, (splitResets keys).flatten = keys
  | [] => rfl
  | [_] => rfl
  | before :: after :: rest => by
    by_cases hr : isReset before after = true
    · simp [splitResets, hr, flatten_splitResets (after :: rest)]
    · have hf : isReset before after = false := by
        cases h : isReset before after <;> simp_all
      cases hs : splitResets (after :: rest) with
      | nil => exact (splitResets_nonempty (after :: rest) (by simp) hs).elim
      | cons segment segments =>
        simp only [splitResets, hf, Bool.false_eq_true, ↓reduceIte, hs, List.flatten_cons]
        have htail := flatten_splitResets (after :: rest)
        rw [hs] at htail
        simp only [List.flatten_cons] at htail
        exact congrArg (List.cons before) htail

/-- Segment lengths sum to the raw trace length; no frame is discarded. -/
theorem sum_lengths_splitResets (keys : List RouteKey) :
    ((splitResets keys).map List.length).sum = keys.length := by
  rw [← List.length_flatten, flatten_splitResets]

/-- Every segment emitted by `splitResets` is a compressed forward route path. -/
theorem splitResets_paths : ∀ keys : List RouteKey, routeWalk keys →
    ∀ segment ∈ splitResets keys, routePath (compressKeys segment) = true
  | [], _ => by
    intro segment h
    simp [splitResets] at h
  | [key], _ => by
    intro segment h
    have hs : segment = [key] := by simpa [splitResets] using h
    subst segment
    rfl
  | before :: after :: rest, hwalk => by
    by_cases hr : isReset before after = true
    · intro segment hseg
      have hmem : segment = [before] ∨ segment ∈ splitResets (after :: rest) := by
        simpa [splitResets, hr] using hseg
      rcases hmem with rfl | hmem
      · rfl
      · exact splitResets_paths (after :: rest) hwalk.2 segment hmem
    · have hf : isReset before after = false := by
        cases h : isReset before after <;> simp_all
      have hstep : RouteStep before after := by
        rcases hwalk.1 with hs | hrst
        · exact hs
        · have ht := routeReset_iff.mp hrst
          rw [hf] at ht
          contradiction
      have htail := splitResets_paths (after :: rest) hwalk.2
      cases hs : splitResets (after :: rest) with
      | nil => exact (splitResets_nonempty (after :: rest) (by simp) hs).elim
      | cons segment segments =>
        intro target htarget
        simp only [splitResets, hf, hs, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at htarget
        change target = before :: segment ∨ target ∈ segments at htarget
        cases htarget with
        | inl hfirst =>
          cases hfirst
          obtain ⟨seg, segs, hsplit, hhead⟩ :=
            splitResets_head (after :: rest) (by simp)
          rw [hs] at hsplit
          injection hsplit with hseg hsegs
          cases hseg
          cases hsegs
          change segment.head? = some after at hhead
          cases segment with
          | nil => simp at hhead
          | cons next tail =>
            have hnext : next = after := by simpa using hhead
            subst next
            apply compressKeys_cons_of_step hstep
            apply htail
            rw [hs]
            exact List.mem_cons_self
        | inr htarget =>
          apply htail
          rw [hs]
          exact List.mem_cons_of_mem _ htarget

/-- Every emitted segment satisfies the no-reset restriction locally, even when the
whole run contains deaths or level restarts. -/
theorem splitResets_noReset : ∀ keys : List RouteKey,
    ∀ segment ∈ splitResets keys, noReset segment = true
  | [] => by
    intro segment h
    simp [splitResets] at h
  | [key] => by
    intro segment h
    have hs : segment = [key] := by simpa [splitResets] using h
    subst segment
    rfl
  | before :: after :: rest => by
    by_cases hr : isReset before after = true
    · intro segment hseg
      have hmem : segment = [before] ∨ segment ∈ splitResets (after :: rest) := by
        simpa [splitResets, hr] using hseg
      rcases hmem with rfl | hmem
      · rfl
      · exact splitResets_noReset (after :: rest) segment hmem
    · have hf : isReset before after = false := by
        cases h : isReset before after <;> simp_all
      have htail := splitResets_noReset (after :: rest)
      cases hs : splitResets (after :: rest) with
      | nil => exact (splitResets_nonempty (after :: rest) (by simp) hs).elim
      | cons segment segments =>
        intro target htarget
        simp only [splitResets, hf, hs, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at htarget
        cases htarget with
        | inl hfirst =>
          cases hfirst
          obtain ⟨seg, segs, hsplit, hhead⟩ :=
            splitResets_head (after :: rest) (by simp)
          rw [hs] at hsplit
          injection hsplit with hseg hsegs
          cases hseg
          cases hsegs
          change segment.head? = some after at hhead
          cases segment with
          | nil => simp at hhead
          | cons next tail =>
            have hnext : next = after := by simpa using hhead
            subst next
            simp only [noReset, hf, Bool.not_false, Bool.true_and]
            apply htail
            rw [hs]
            exact List.mem_cons_self
        | inr htarget =>
          apply htail
          rw [hs]
          exact List.mem_cons_of_mem _ htarget

/-- Every emitted segment is nonempty. -/
theorem splitResets_all_nonempty : ∀ keys : List RouteKey,
    ∀ segment ∈ splitResets keys, segment ≠ []
  | [] => by intro segment h; simp [splitResets] at h
  | [key] => by
    intro segment h
    have hs : segment = [key] := by simpa [splitResets] using h
    subst segment
    simp
  | before :: after :: rest => by
    by_cases hr : isReset before after = true
    · intro segment hseg
      have hmem : segment = [before] ∨ segment ∈ splitResets (after :: rest) := by
        simpa [splitResets, hr] using hseg
      rcases hmem with rfl | hmem
      · simp
      · exact splitResets_all_nonempty (after :: rest) segment hmem
    · have hf : isReset before after = false := by
        cases h : isReset before after <;> simp_all
      have htail := splitResets_all_nonempty (after :: rest)
      cases hs : splitResets (after :: rest) with
      | nil => exact (splitResets_nonempty (after :: rest) (by simp) hs).elim
      | cons segment segments =>
        intro target htarget
        simp only [splitResets, hf, hs, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at htarget
        cases htarget with
        | inl hfirst => cases hfirst; simp
        | inr htarget =>
          apply htail
          rw [hs]
          exact List.mem_cons_of_mem _ htarget

/-- Flattening nonempty segments transfers their final endpoint. -/
theorem getLast?_flatten {α : Type} (segments : List (List α))
    (hne : segments ≠ []) (hall : ∀ seg ∈ segments, seg ≠ []) :
    ∃ seg, segments.getLast? = some seg ∧ segments.flatten.getLast? = seg.getLast? := by
  cases hs : segments.getLast? with
  | none =>
    have he := List.getLast?_eq_none_iff.mp hs
    contradiction
  | some seg =>
    obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hs
    have hseg : seg ≠ [] := by
      apply hall
      rw [hpre]
      simp
    refine ⟨seg, rfl, ?_⟩
    rw [hpre, List.flatten_append, List.getLast?_append]
    cases seg with
    | nil => contradiction
    | cons a rest => simp [List.getLast?]

/-- The final reset segment ends at the final key of the original trace. -/
theorem splitResets_last (keys : List RouteKey) (hne : keys ≠ []) :
    ∃ seg, (splitResets keys).getLast? = some seg ∧ seg.getLast? = keys.getLast? := by
  have hsplit : splitResets keys ≠ [] := splitResets_nonempty keys hne
  obtain ⟨seg, hlast, hflat⟩ := getLast?_flatten (splitResets keys) hsplit
    (splitResets_all_nonempty keys)
  refine ⟨seg, hlast, ?_⟩
  rw [← hflat, flatten_splitResets]

/-- Package the final clean segment and its forward-path proof. -/
theorem splitResets_last_path {keys : List RouteKey} (hne : keys ≠ [])
    (hwalk : routeWalk keys) :
    ∃ seg, (splitResets keys).getLast? = some seg ∧ seg.getLast? = keys.getLast? ∧
      noReset seg = true ∧ routePath (compressKeys seg) = true := by
  obtain ⟨seg, hlast, hend⟩ := splitResets_last keys hne
  have hmem : seg ∈ splitResets keys := by
    obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hlast
    rw [hpre]
    simp
  exact ⟨seg, hlast, hend, splitResets_noReset keys seg hmem,
    splitResets_paths keys hwalk seg hmem⟩

/-- A member's length is bounded by the sum of all segment lengths. -/
theorem length_le_sum_lengths {α : Type} {seg : List α} {segments : List (List α)}
    (hmem : seg ∈ segments) : seg.length ≤ (segments.map List.length).sum := by
  induction segments with
  | nil => simp at hmem
  | cons first rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with heq | hmem
    · cases heq
      omega
    · exact Nat.le_trans (ih hmem) (Nat.le_add_left _ _)

/-- Any final-segment frame bound also bounds the complete input prefix. -/
theorem machine_last_segment_lower {entry : Nes} {pads : List UInt8}
    {seg : List RouteKey} {bound : Nat}
    (hlast : (splitResets (machineKeyTrace entry pads)).getLast? = some seg)
    (hbound : bound ≤ seg.length - 1) : bound ≤ pads.length := by
  have hmem : seg ∈ splitResets (machineKeyTrace entry pads) := by
    obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hlast
    rw [hpre]
    simp
  have hle : seg.length ≤ (machineKeyTrace entry pads).length := by
    calc
      seg.length ≤ ((splitResets (machineKeyTrace entry pads)).map List.length).sum :=
        length_le_sum_lengths hmem
      _ = (machineKeyTrace entry pads).length := sum_lengths_splitResets _
  have hlength : (machineKeyTrace entry pads).length = pads.length + 1 := by
    simp only [machineKeyTrace, List.length_map, machineRams_length]
  omega

/-- Exact-machine final-segment path coverage under the reset-aware step law. -/
theorem machine_last_segment_path (entry : Nes) (pads : List UInt8)
    (hlaw : MachineRouteWalkLaw entry) :
    ∃ seg, (splitResets (machineKeyTrace entry pads)).getLast? = some seg ∧
      seg.getLast? = (machineKeyTrace entry pads).getLast? ∧
      noReset seg = true ∧ routePath (compressKeys seg) = true := by
  apply splitResets_last_path
  · simp only [machineKeyTrace, ne_eq, List.map_eq_nil_iff]
    intro hnil
    have hlen := machineRams_length entry pads
    rw [hnil] at hlen
    simp at hlen
  · exact routeWalk_machineKeyTrace entry pads hlaw

/-- The raw machine key trace ends at the exact final machine state. -/
theorem machineKeyTrace_last (entry : Nes) (pads : List UInt8) :
    (machineKeyTrace entry pads).getLast? =
      some (machineRouteKey (Endgame.run NesMario.step entry pads)) := by
  induction pads generalizing entry with
  | nil => rfl
  | cons pad pads ih =>
    have htail : machineKeyTrace (NesMario.step pad entry) pads ≠ [] := by
      simp only [machineKeyTrace, ne_eq, List.map_eq_nil_iff]
      intro hnil
      have hlen := machineRams_length (NesMario.step pad entry) pads
      rw [hnil] at hlen
      simp at hlen
    change (machineRouteKey entry :: machineKeyTrace (NesMario.step pad entry) pads).getLast? = _
    rw [getLast?_cons_of_nonempty _ _ htail]
    exact ih (NesMario.step pad entry)

/-- Validity of every key in a compressed segment follows from raw machine validity. -/
theorem compressKeys_segment_valid (entry : Nes) (pads : List UInt8)
    (hvalid : MachineRouteValid entry) {seg : List RouteKey}
    (hseg : seg ∈ splitResets (machineKeyTrace entry pads)) :
    ∀ key ∈ compressKeys seg, key.Valid := by
  intro key hk
  apply hvalid pads key
  have hkseg : key ∈ seg := mem_compressKeys hk
  have hkflat : key ∈ (splitResets (machineKeyTrace entry pads)).flatten :=
    List.mem_flatten_of_mem hseg hkseg
  simpa only [flatten_splitResets] using hkflat

/-- Under the reset-aware law and a valid entry, every finishing run's final clean
segment belongs to the 36-key finite census.  Simplicity and length are both proved. -/
theorem machine_last_segment_mem_routePaths (entry : Nes) (pads : List UInt8)
    (h0 : (machineRouteKey entry).Valid) (hlaw : MachineRouteWalkLaw entry)
    (hfinish : machineRouteKey (Endgame.run NesMario.step entry pads) = ⟨7, 3, 3⟩) :
    ∃ seg start, (splitResets (machineKeyTrace entry pads)).getLast? = some seg ∧
      compressKeys seg ∈ routePathsFrom start := by
  obtain ⟨seg, hlast, hend, hno, hp⟩ := machine_last_segment_path entry pads hlaw
  have hmem : seg ∈ splitResets (machineKeyTrace entry pads) := by
    obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hlast
    rw [hpre]
    simp
  have hsegne := splitResets_all_nonempty (machineKeyTrace entry pads) seg hmem
  cases seg with
  | nil => contradiction
  | cons first rest =>
    refine ⟨first :: rest, first, hlast, ?_⟩
    have hsimple : simplePath (compressKeys (first :: rest)) = true :=
      simplePath_of_routePath _ hp (compressKeys_segment_valid entry pads
        (machineRouteValid_of_walkLaw entry h0 hlaw) hmem)
    have hgoal : (compressKeys (first :: rest)).getLast? = some ⟨7, 3, 3⟩ := by
      rw [compressKeys_last?, hend, machineKeyTrace_last, hfinish]
    apply mem_routePathsFrom_of_path hp hsimple (compressKeys_head? first rest) hgoal
    have hvalid := compressKeys_segment_valid entry pads
      (machineRouteValid_of_walkLaw entry h0 hlaw) hmem
    have hne : compressKeys (first :: rest) ≠ [] := by
      intro hnil
      have hh := compressKeys_head? first rest
      rw [hnil] at hh
      simp at hh
    exact routePath_length_le_36_of_nonempty hne hvalid hp hgoal

/-- Adjacent clean segments must be joined by an explicit reset. -/
def resetBoundaries : List (List RouteKey) → Prop
  | [] => True
  | [_] => True
  | left :: right :: rest =>
      ∃ before after, left.getLast? = some before ∧ right.head? = some after ∧
        RouteReset before after ∧ resetBoundaries (right :: rest)

/-- Every boundary produced by `splitResets` is a reset to a valid zero-level/zero-area key. -/
theorem splitResets_resetBoundaries : ∀ keys : List RouteKey,
    resetBoundaries (splitResets keys)
  | [] => trivial
  | [_] => trivial
  | before :: after :: rest => by
    have hi := splitResets_resetBoundaries (after :: rest)
    by_cases hr : isReset before after = true
    · cases hs : splitResets (after :: rest) with
      | nil => exact (splitResets_nonempty (after :: rest) (by simp) hs).elim
      | cons segment segments =>
        obtain ⟨seg, segs, hsplit, hhead⟩ := splitResets_head (after :: rest) (by simp)
        rw [hs] at hsplit
        injection hsplit with hseg hsegs
        cases hseg
        cases hsegs
        change segment.head? = some after at hhead
        simp only [splitResets, hr, ↓reduceIte, hs]
        change resetBoundaries ([before] :: segment :: segments)
        refine ⟨before, after, rfl, hhead, routeReset_iff.mpr hr, ?_⟩
        rw [hs] at hi
        exact hi
    · have hf : isReset before after = false := by
        cases h : isReset before after <;> simp_all
      cases hs : splitResets (after :: rest) with
      | nil => exact (splitResets_nonempty (after :: rest) (by simp) hs).elim
      | cons segment segments =>
        simp only [splitResets, hf, Bool.false_eq_true, ↓reduceIte, hs]
        change resetBoundaries ((before :: segment) :: segments)
        cases segments with
        | nil => trivial
        | cons right more =>
          rw [hs] at hi
          change ∃ left last, segment.getLast? = some left ∧ right.head? = some last ∧
            RouteReset left last ∧ resetBoundaries (right :: more) at hi
          obtain ⟨left, last, hleft, hright, hreset, htail⟩ := hi
          have hsegne : segment ≠ [] := by
            apply splitResets_all_nonempty (after :: rest)
            rw [hs]
            exact List.mem_cons_self
          refine ⟨left, last, ?_, hright, hreset, htail⟩
          rw [getLast?_cons_of_nonempty _ _ hsegne]
          exact hleft

end NesMario.Bounds
