import NesMario.Bounds.Coverage
import NesMario.Bounds.Level

/-!
# ROM-derived route graph and machine projection

This is the finite *candidate* graph behind `tools/route/census.py`.  A key is the
zero-based triple `(WorldNumber, LevelNumber, AreaNumber)`; it is deliberately not a
claim that every arbitrary machine run is represented by this graph.  The missing
coverage theorem must also establish valid table indices, area-pointer invariants,
transition legality, and exclusion of arbitrary indirect dispatch.

The graph data are computed from `Bounds.Level`, whose bytes and decoder are checked
against the ROM.  No route list is copied by hand.  The graph is useful for splitting
route cases and testing a proposed reference route before writing lower-bound proofs.
-/

namespace NesMario.Bounds

/-- Zero-based SMB area identity: world, dash/level, and internal area index. -/
structure RouteKey where
  world : Nat
  level : Nat
  area : Nat
  deriving Repr, BEq, DecidableEq, ReflBEq, LawfulBEq, Inhabited

/-- The kind of a candidate route transition. -/
inductive TransitionKind where
  | flagpole
  | pipe
  | world
  | warpLeft
  | warpMiddle
  | warpRight
  deriving Repr, BEq, DecidableEq, ReflBEq, LawfulBEq, Inhabited

structure RouteEdge where
  dest : RouteKey
  kind : TransitionKind
  deriving Repr, BEq, DecidableEq, ReflBEq, LawfulBEq, Inhabited

/-- `$9cb4`: eight world offsets into the 36-entry area-offset table. -/
def worldSize (world : Nat) : Nat :=
  if world = 7 then 36 - worldAddrOffsets.getD 7 0
  else worldAddrOffsets.getD (world + 1) 0 - worldAddrOffsets.getD world 0

/-- All table-valid keys, including keys not on the HappyLee route. -/
def routeKeys : List RouteKey :=
  (List.range 8).flatMap fun world =>
    (List.range 4).flatMap fun level =>
      (List.range (worldSize world)).map fun area => ⟨world, level, area⟩

/-- A key is valid exactly when all three ROM table indices are in range.  This is
an invariant to be established for machine states, not an assumption that arbitrary
RAM already satisfies it. -/
def RouteKey.Valid (key : RouteKey) : Prop :=
  key.world < 8 ∧ key.level < 4 ∧ key.area < worldSize key.world

/-- The finite key list is precisely the valid-key invariant. -/
theorem mem_routeKeys_iff_valid (key : RouteKey) : key ∈ routeKeys ↔ key.Valid := by
  simp only [routeKeys, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨w, hw, l, hl, a, ha, hkey⟩
    cases hkey
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨hw, hl, ha⟩
    refine ⟨key.world, ?_, key.level, ?_, key.area, ?_, rfl⟩
    · omega
    · omega
    · exact ha

set_option maxRecDepth 100000 in
/-- The census has one key for each of the 36 area slots and four level counters. -/
theorem routeKeys_length : routeKeys.length = 144 := by decide

set_option maxRecDepth 100000 in
/-- No valid area triple occurs twice in the census. -/
theorem routeKeys_nodup : routeKeys.Nodup := by decide

/-- The ROM area pointer selected by `FindAreaPointer` ($9c13). -/
def keyPointer (key : RouteKey) : Nat := findAreaPointer key.world key.area

/-- The ROM's twelve warp-zone bytes at `$87f2`.  `$24` is a blank placeholder, not a
world number; invalid choices are filtered out of the candidate graph. -/
def warpZoneNumbers : List Nat :=
  [4, 3, 2, 0, 0x24, 5, 0x24, 0, 8, 7, 6, 0]

/-- `ScrollLockObject_Warp` ($96f2): the control byte for the current warp display.
World 1 uses the 4-3-2 table; a ground area in a later world uses 8-7-6, and other
area types use the middle table. -/
def warpControl (key : RouteKey) (ptr : Nat) : Nat :=
  if key.world = 0 then 4 else if areaType ptr = 1 then 6 else 5

/-- One displayed warp choice, with `choice = 0,1,2` for left/middle/right. -/
def warpDestination (key : RouteKey) (ptr choice : Nat) : Option RouteKey :=
  let base := (warpControl key ptr % 4) * 4
  let world := warpZoneNumbers.getD (base + choice) 0
  if 1 ≤ world ∧ world ≤ 8 then some ⟨world - 1, 0, 0⟩ else none

/-- `ScrollLockObject_Warp` is row `$0d`, object id 5 in `DecodeAreaData`. -/
def hasWarpObject (ptr : Nat) : Bool :=
  (decodeArea ptr).any fun o => o.kind = 4 && o.id = 5

/-- Base and row-`$0e`-overridden area pointers which can contain the warp object.
The override is essential for 4-2: its base pointer is `$41`, while the warp room is
`$2f`.  This is a conservative data-level candidate list, not a proof that a player
can reach every listed pipe. -/
def warpPointers (key : RouteKey) : List Nat :=
  let ptr := keyPointer key
  let initial := if hasWarpObject ptr then [ptr] else []
  (row0eOverrides ptr).foldl (fun acc t =>
    if t.1 = key.world && hasWarpObject t.2.1 &&
        !(acc.any fun p => decide (p = t.2.1)) then
      acc ++ [t.2.1]
    else acc) initial

def warpKind : Nat → TransitionKind
  | 0 => .warpLeft
  | 1 => .warpMiddle
  | _ => .warpRight

/-- Candidate warp edges from one area pointer. -/
def warpEdgesFrom (key : RouteKey) (ptr : Nat) : List RouteEdge :=
  (List.range 3).filterMap fun choice =>
    (warpDestination key ptr choice).map fun dest => ⟨dest, warpKind choice⟩

/-- Candidate successors of a key.  Ordinary flagpole completion advances both level and
area; a pipe can advance only area; completing a castle advances the world and resets
both counters.  These rules are the progression hypotheses to be checked against the
machine, not assumptions hidden in a theorem. -/
def routeEdges (key : RouteKey) : List RouteEdge :=
  let size := worldSize key.world
  let normal :=
    if key.level < 3 && key.area + 1 < size then
      [⟨⟨key.world, key.level + 1, key.area + 1⟩, .flagpole⟩]
    else []
  let pipe :=
    if key.area + 1 < size then
      [⟨⟨key.world, key.level, key.area + 1⟩, .pipe⟩]
    else []
  let nextWorld :=
    if key.level = 3 && key.world < 7 then
      [⟨⟨key.world + 1, 0, 0⟩, .world⟩]
    else []
  normal ++ pipe ++ nextWorld ++ (warpPointers key).flatMap (warpEdgesFrom key)

/-- Optional source lookup: invalid or absent sources have no route entry, rather than
    a default key that could be mistaken for world 1, level 1, area 0. -/
def routeMap (key : RouteKey) : Option (List RouteEdge) :=
  if key.world < 8 ∧ key.level < 4 ∧ key.area < worldSize key.world then
    some (routeEdges key)
  else none

/-- Look up one exact transition without manufacturing a default destination. -/
def routeTransition (before after : RouteKey) : Option TransitionKind :=
  match routeMap before with
  | none => none
  | some edges => (edges.find? (fun e => e.dest == after)).map (fun e => e.kind)

set_option maxRecDepth 100000 in
/-- Regression: the warp destination 5-1 is not a normal successor of 1-2. -/
theorem routeTransition_1_2_to_5_1_none :
    routeTransition ⟨0, 1, 1⟩ ⟨4, 0, 0⟩ = none := by decide

/-- Invalid source keys have no route entry at all. -/
theorem routeMap_invalid_none (key : RouteKey) (h : ¬ key.Valid) :
    routeMap key = none := by
  unfold routeMap
  split
  · rename_i hvalid
    exact (h ⟨hvalid.1, hvalid.2.1, hvalid.2.2⟩).elim
  · rfl

/-- Boolean form of edge closure, used to keep the finite proof kernel-evaluable. -/
def routeEdgesClosed : Bool :=
  routeKeys.all fun key => (routeEdges key).all fun e => routeKeys.contains e.dest

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Every edge in the candidate graph has a valid destination. -/
theorem routeEdgesClosed_true : routeEdgesClosed = true := by decide

/-- Edge closure in the valid-key invariant, without exposing the Boolean implementation. -/
theorem routeEdges_closed {key : RouteKey} (hk : key ∈ routeKeys)
    {e : RouteEdge} (he : e ∈ routeEdges key) : e.dest.Valid := by
  apply (mem_routeKeys_iff_valid e.dest).mp
  apply List.contains_iff_mem.mp
  apply (List.all_eq_true.mp ((List.all_eq_true.mp routeEdgesClosed_true) key hk)) e he

/-- A rank which strictly increases along every valid ROM-derived edge. -/
def routeRank (key : RouteKey) : Nat := key.world * 20 + key.level * 5 + key.area

def routeEdgesRank : Bool :=
  routeKeys.all fun key => (routeEdges key).all fun e =>
    decide (routeRank key < routeRank e.dest)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem routeEdgesRank_true : routeEdgesRank = true := by decide

/-- Every edge from a valid key strictly increases `routeRank`. -/
theorem routeEdges_rank {key : RouteKey} (hvalid : key.Valid)
    {e : RouteEdge} (he : e ∈ routeEdges key) : routeRank key < routeRank e.dest := by
  have hkey := (List.all_eq_true.mp routeEdgesRank_true) key
    ((mem_routeKeys_iff_valid key).mpr hvalid)
  exact of_decide_eq_true ((List.all_eq_true.mp hkey) e he)

/-- A list of strictly increasing ranks. -/
def strictRanks : List Nat → Prop
  | [] => True
  | [_] => True
  | before :: after :: rest => before < after ∧ strictRanks (after :: rest)

/-- A list of keys is a candidate path when every adjacent pair is an explicit edge. -/
def routePath : List RouteKey → Bool
  | [] => true
  | [_] => true
  | key :: next :: rest =>
      (routeEdges key).any (fun e => e.dest == next) && routePath (next :: rest)

/-- The HappyLee area-key projection from notes/40, including the two warp choices. -/
def referencePath : List RouteKey :=
  [⟨0, 0, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, 2⟩, ⟨3, 0, 0⟩, ⟨3, 1, 1⟩,
   ⟨3, 1, 2⟩, ⟨7, 0, 0⟩, ⟨7, 1, 1⟩, ⟨7, 2, 2⟩, ⟨7, 3, 3⟩]

set_option maxRecDepth 100000 in
/-- Enumerate paths with at most `fuel` transitions.  Recursion is on the fuel, so the
function is kernel-evaluable; `simplePath` removes repeated-key walks afterwards. -/
def pathsFromFuel : Nat → RouteKey → List (List RouteKey)
  | 0, _ => []
  | fuel + 1, key =>
      if key = ⟨7, 3, 3⟩ then [[key]]
      else (routeEdges key).flatMap (fun e =>
        (pathsFromFuel fuel e.dest).map (fun tail => key :: tail))

/-- A computable no-repeated-key predicate. -/
def simplePath : List RouteKey → Bool
  | [] => true
  | key :: rest => !rest.contains key && simplePath rest

/-- Valid paths have strictly increasing ranks. -/
theorem routePath_strictRanks : ∀ path : List RouteKey, routePath path = true →
    (∀ key ∈ path, key.Valid) → strictRanks (path.map routeRank)
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | before :: after :: rest, hp, hvalid => by
    have hp' : (routeEdges before).any (fun e => e.dest == after) = true ∧
        routePath (after :: rest) = true := by
      simpa only [routePath, Bool.and_eq_true] using hp
    obtain ⟨e, he, hdest⟩ := List.any_eq_true.mp hp'.1
    have hd : e.dest = after := beq_iff_eq.mp hdest
    have hrank : routeRank before < routeRank after := by
      rw [← hd]
      exact routeEdges_rank (hvalid before List.mem_cons_self) he
    exact ⟨hrank, routePath_strictRanks (after :: rest) hp'.2
      (fun key hk => hvalid key (List.mem_cons_of_mem _ hk))⟩

/-- A member later in a strict-rank list has a strictly larger rank. -/
theorem strictRanks_lt_of_mem {x y : Nat} {rest : List Nat}
    (hs : strictRanks (x :: rest)) (hy : y ∈ rest) : x < y := by
  cases rest with
  | nil => simp at hy
  | cons z zs =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hs.1
    · exact Nat.lt_trans hs.1 (strictRanks_lt_of_mem hs.2 hy)

/-- Valid graph paths are automatically simple. -/
theorem simplePath_of_routePath : ∀ path : List RouteKey, routePath path = true →
    (∀ key ∈ path, key.Valid) → simplePath path = true
  | [], _, _ => rfl
  | key :: rest, hp, hvalid => by
    have hstrict := routePath_strictRanks (key :: rest) hp hvalid
    have hnot : key ∉ rest := by
      intro hk
      have hrankmem : routeRank key ∈ rest.map routeRank :=
        List.mem_map.mpr ⟨key, hk, rfl⟩
      have hlt := strictRanks_lt_of_mem hstrict hrankmem
      omega
    have hc : rest.contains key = false := by
      cases hc : rest.contains key with
      | false => rfl
      | true => exact (hnot (List.contains_iff_mem.mp hc)).elim
    simp only [simplePath, hc, Bool.not_false, Bool.true_and]
    have hp_tail : routePath rest = true := by
      cases rest with
      | nil => rfl
      | cons next tail => exact (Bool.and_eq_true _ _ ▸ hp).2
    exact simplePath_of_routePath rest hp_tail
      (fun k hk => hvalid k (List.mem_cons_of_mem _ hk))

/-- The finite candidate census with at most 35 transitions.  This is a data list,
not yet a proof that arbitrary machine runs belong to it. -/
def routePathsFrom (start : RouteKey) : List (List RouteKey) :=
  (pathsFromFuel 36 start).filter simplePath

def routePaths : List (List RouteKey) := routePathsFrom ⟨0, 0, 0⟩

/-- Extend a path witness by one explicit graph edge. -/
theorem mem_pathsFromFuel_cons {fuel : Nat} {key : RouteKey} {tail : List RouteKey}
    (e : RouteEdge) (he : e ∈ routeEdges key)
    (ht : tail ∈ pathsFromFuel fuel e.dest) (hgoal : key ≠ ⟨7, 3, 3⟩) :
    key :: tail ∈ pathsFromFuel (fuel + 1) key := by
  simp only [pathsFromFuel, hgoal, ↓reduceIte]
  exact List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨tail, ht, rfl⟩⟩

set_option maxRecDepth 100000 in
theorem routeEdges_goal_nil : routeEdges ⟨7, 3, 3⟩ = [] := by decide

/-- Every accepted path of bounded length ending at the goal occurs in the enumerator.
No repeated-key or universal-machine assumption is needed: the goal has no outgoing edges. -/
theorem mem_pathsFromFuel_of_path : ∀ (fuel : Nat) (key : RouteKey) (tail : List RouteKey),
    routePath (key :: tail) = true →
    (key :: tail).getLast? = some ⟨7, 3, 3⟩ → tail.length ≤ fuel →
    key :: tail ∈ pathsFromFuel (fuel + 1) key := by
  intro fuel
  induction fuel with
  | zero =>
    intro key tail hp hlast hlen
    cases tail with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst key
      simp [pathsFromFuel]
    | cons next rest => simp at hlen
  | succ fuel ih =>
    intro key tail hp hlast hlen
    cases tail with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst key
      simp [pathsFromFuel]
    | cons next rest =>
      have hp' : (routeEdges key).any (fun e => e.dest == next) = true ∧
          routePath (next :: rest) = true := by
        simpa only [routePath, Bool.and_eq_true] using hp
      by_cases hgoal : key = ⟨7, 3, 3⟩
      · subst key
        rw [routeEdges_goal_nil] at hp'
        simp at hp'
      · obtain ⟨e, he, hdest⟩ := List.any_eq_true.mp hp'.1
        have hdest' : e.dest = next := beq_iff_eq.mp hdest
        subst next
        have htail : e.dest :: rest ∈ pathsFromFuel (fuel + 1) e.dest := by
          apply ih e.dest rest hp'.2
          · exact hlast
          · simpa only [List.length_cons, Nat.add_le_add_iff_right] using hlen
        exact mem_pathsFromFuel_cons e he htail hgoal

set_option maxRecDepth 100000 in
/-- A bounded simple path with known endpoints is in the finite census from its start. -/
theorem mem_routePathsFrom_of_path {start : RouteKey} {path : List RouteKey}
    (hp : routePath path = true) (hs : simplePath path = true)
    (hstart : path.head? = some start) (hlast : path.getLast? = some ⟨7, 3, 3⟩)
    (hlen : path.length ≤ 36) : path ∈ routePathsFrom start := by
  cases path with
  | nil => simp at hstart
  | cons key tail =>
    simp only [List.head?_cons, Option.some.injEq] at hstart
    subst key
    apply List.mem_filter.mpr
    constructor
    · apply mem_pathsFromFuel_of_path 35 start tail hp hlast
      simp only [List.length_cons] at hlen
      omega
    · exact hs

set_option maxRecDepth 100000 in
/-- The reference path is accepted by the ROM-derived candidate graph.  This checks graph
consistency only; it is not a proof that the reference movie has this RAM projection. -/
theorem referencePath_isRoutePath : routePath referencePath = true := by decide

set_option maxRecDepth 100000 in
/-- The reference path occurs in the finite enumerated census.  The proof supplies
its nine edges rather than kernel-reducing the entire census. -/
theorem referencePath_mem_routePaths : referencePath ∈ routePaths := by
  apply List.mem_filter.mpr
  constructor
  · apply mem_pathsFromFuel_cons ⟨⟨0, 1, 1⟩, .flagpole⟩
      (List.contains_iff_mem.mp (by decide))
    apply mem_pathsFromFuel_cons ⟨⟨0, 1, 2⟩, .pipe⟩
      (List.contains_iff_mem.mp (by decide))
    apply mem_pathsFromFuel_cons ⟨⟨3, 0, 0⟩, .warpLeft⟩
      (List.contains_iff_mem.mp (by decide))
    apply mem_pathsFromFuel_cons ⟨⟨3, 1, 1⟩, .flagpole⟩
      (List.contains_iff_mem.mp (by decide))
    apply mem_pathsFromFuel_cons ⟨⟨3, 1, 2⟩, .pipe⟩
      (List.contains_iff_mem.mp (by decide))
    apply mem_pathsFromFuel_cons ⟨⟨7, 0, 0⟩, .warpLeft⟩
      (List.contains_iff_mem.mp (by decide))
    apply mem_pathsFromFuel_cons ⟨⟨7, 1, 1⟩, .flagpole⟩
      (List.contains_iff_mem.mp (by decide))
    apply mem_pathsFromFuel_cons ⟨⟨7, 2, 2⟩, .flagpole⟩
      (List.contains_iff_mem.mp (by decide))
    apply mem_pathsFromFuel_cons ⟨⟨7, 3, 3⟩, .flagpole⟩
      (List.contains_iff_mem.mp (by decide))
    simp [pathsFromFuel]
    all_goals decide
  · decide

/-! ## Exact-machine projection -/

/-- Project a 2 KiB RAM snapshot to its route key. -/
def ramRouteKey (ram : Smb.Ram) : RouteKey :=
  ⟨Smb.worldNumber ram, Smb.levelNumber ram, Smb.areaNumber ram⟩

/-- Project an exact machine state through its RAM. -/
def machineRouteKey (n : Nes) : RouteKey := ramRouteKey n.ram

/-- One projected key per frame-boundary RAM snapshot, including the entry snapshot. -/
def machineKeyTrace (entry : Nes) (pads : List UInt8) : List RouteKey :=
  (machineRams entry pads).map ramRouteKey

/-- Remove consecutive duplicate keys, retaining the first key of every constant segment. -/
def compressKeys : List RouteKey → List RouteKey
  | [] => []
  | [key] => [key]
  | key :: next :: rest =>
      if key = next then compressKeys (next :: rest)
      else key :: compressKeys (next :: rest)

/-- One projected frame relation: a key may stay fixed or follow one candidate edge. -/
def RouteStep (before after : RouteKey) : Prop :=
  before = after ∨ ∃ e ∈ routeEdges before, e.dest = after

/-- Every adjacent pair in a projected trace is a permitted frame relation. -/
def routeStepPath : List RouteKey → Prop
  | [] => True
  | [_] => True
  | before :: after :: rest => RouteStep before after ∧ routeStepPath (after :: rest)

/-- The first key value of a nonempty list survives consecutive-key compression. -/
theorem compressKeys_head? (key : RouteKey) (rest : List RouteKey) :
    (compressKeys (key :: rest)).head? = some key := by
  induction rest generalizing key with
  | nil => rfl
  | cons next rest ih =>
    by_cases h : key = next
    · subst next
      simpa [compressKeys] using ih key
    · simp [compressKeys, h]

theorem getLast?_cons_of_nonempty {α : Type} (a : α) (l : List α) (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => contradiction
  | cons b rest => rfl

/-- Compression also preserves the final key of a nonempty trace. -/
theorem compressKeys_last? (key : RouteKey) (rest : List RouteKey) :
    (compressKeys (key :: rest)).getLast? = (key :: rest).getLast? := by
  induction rest generalizing key with
  | nil => rfl
  | cons next rest ih =>
    by_cases heq : key = next
    · subst next
      rw [compressKeys, if_pos rfl]
      rw [ih key]
      exact (getLast?_cons_of_nonempty key (key :: rest) (by simp)).symm
    · rw [compressKeys, if_neg heq]
      have hne : compressKeys (next :: rest) ≠ [] := by
        intro hnil
        have hh := compressKeys_head? next rest
        rw [hnil] at hh
        simp at hh
      rw [getLast?_cons_of_nonempty _ _ hne, ih next]
      exact (getLast?_cons_of_nonempty key (next :: rest) (by simp)).symm

/-- Compressing consecutive duplicate keys turns a frame relation trace into a candidate
route path.  This is the generic bridge; the machine-specific `RouteStep` proof remains
an explicit obligation. -/
theorem compressKeys_routePath : ∀ keys : List RouteKey, routeStepPath keys →
    routePath (compressKeys keys) = true
  | [], _ => rfl
  | [_], _ => rfl
  | before :: after :: rest, h => by
    rcases h with ⟨hstep, htail⟩
    by_cases heq : before = after
    · subst after
      simpa [compressKeys] using compressKeys_routePath (before :: rest) htail
    · have htail' := compressKeys_routePath (after :: rest) htail
      have hhead := compressKeys_head? after rest
      cases hcomp : compressKeys (after :: rest) with
      | nil =>
        rw [hcomp] at hhead
        simp at hhead
      | cons key keys =>
        have hkey : key = after := by
          rw [hcomp] at hhead
          injection hhead
        subst key
        have htail'' : routePath (after :: keys) = true := by
          simpa [hcomp] using htail'
        have hany : (routeEdges before).any (fun e => e.dest == after) = true := by
          rcases hstep with heq' | ⟨e, he, hdest⟩
          · exact (heq heq').elim
          · apply List.any_eq_true.mpr
            exact ⟨e, he, by simp [hdest]⟩
        simp only [compressKeys, heq, ↓reduceIte, hcomp, routePath, hany, htail'',
          Bool.true_and]

/-- Compression selects existing keys; it never manufactures a new key. -/
theorem mem_compressKeys {key : RouteKey} : ∀ {keys : List RouteKey},
    key ∈ compressKeys keys → key ∈ keys
  | [], h => by
    change key ∈ ([] : List RouteKey) at h
    exact h
  | [before], h => by
    change key ∈ [before] at h
    exact h
  | before :: after :: rest, h => by
    by_cases heq : before = after
    · subst after
      have h' : key ∈ compressKeys (before :: rest) := by
        simpa [compressKeys] using h
      have h'' := mem_compressKeys h'
      rcases List.mem_cons.mp h'' with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)
    · have h' : key = before ∨ key ∈ compressKeys (after :: rest) := by
        simpa [compressKeys, heq] using h
      rcases h' with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_compressKeys h')

/-- Candidate route events of a finite exact-machine run.  No claim is made that this
list is nonempty, valid, or complete for an arbitrary run. -/
def machineRouteTrace (entry : Nes) (pads : List UInt8) : List RouteKey :=
  compressKeys (machineKeyTrace entry pads)

/-- Validity of every raw frame key is the machine-side index invariant. -/
def MachineRouteValid (entry : Nes) : Prop :=
  ∀ pads key, key ∈ machineKeyTrace entry pads → key.Valid

/-- An arbitrary machine state whose world byte is outside the eight-world domain cannot
satisfy the unqualified validity invariant.  Reachability assumptions are therefore essential. -/
theorem machineRouteValid_not_of_world (entry : Nes)
    (hworld : 8 ≤ Smb.worldNumber entry.ram) : ¬ MachineRouteValid entry := by
  intro hvalid
  have hk := hvalid [] (machineRouteKey entry) (by simp [machineKeyTrace, machineRams, machineRouteKey])
  have hlt : Smb.worldNumber entry.ram < 8 := by
    simpa [machineRouteKey, ramRouteKey] using hk.1
  exact (Nat.not_lt_of_ge hworld) hlt

/-- The machine-side validity invariant descends to the compressed route trace. -/
theorem mem_machineRouteTrace_valid (entry : Nes) (hvalid : MachineRouteValid entry)
    {pads : List UInt8} {key : RouteKey} (hk : key ∈ machineRouteTrace entry pads) : key.Valid :=
  hvalid pads key (mem_compressKeys hk)

/-- The game-specific one-frame obligation at one machine state. -/
def RouteStepLaw (n : Nes) : Prop :=
  ∀ pad : UInt8, RouteStep (machineRouteKey n) (machineRouteKey (NesMario.step pad n))

/-- The one-frame obligation at every prefix reachable from `entry`. -/
def MachineRouteStepLaw (entry : Nes) : Prop :=
  ∀ pads : List UInt8, RouteStepLaw (Endgame.run NesMario.step entry pads)

/-- A prefix-indexed step law gives the adjacent-pair relation on every machine key trace. -/
theorem routeStepPath_machineKeyTrace (entry : Nes) (pads : List UInt8)
    (hlaw : MachineRouteStepLaw entry) : routeStepPath (machineKeyTrace entry pads) := by
  induction pads generalizing entry with
  | nil => trivial
  | cons pad pads ih =>
    cases pads with
    | nil =>
      simp only [machineKeyTrace, machineRams_cons, machineRams_nil, List.map_cons,
        List.map_nil, routeStepPath]
      exact ⟨hlaw [] pad, trivial⟩
    | cons next rest =>
      simp only [machineKeyTrace, machineRams_cons, List.map_cons, routeStepPath]
      refine ⟨hlaw [] pad, ?_⟩
      apply ih
      intro ps
      change RouteStepLaw (Endgame.run NesMario.step entry (pad :: ps))
      exact hlaw (pad :: ps)

/-- Consequently, the compressed exact-machine projection is a graph path whenever the
machine step law has been proved.  This does not yet prove the law itself, endpoint
conditions, simplicity, or the finite path-length bound. -/
theorem machineRouteTrace_routePath (entry : Nes) (pads : List UInt8)
    (hlaw : MachineRouteStepLaw entry) : routePath (machineRouteTrace entry pads) = true :=
  compressKeys_routePath _ (routeStepPath_machineKeyTrace entry pads hlaw)

/-- A route trace satisfies the candidate graph's shape, including its endpoints. -/
def candidateTrace (entry : Nes) (pads : List UInt8) : Prop :=
  let keys := machineRouteTrace entry pads
  keys.head? = some ⟨0, 0, 0⟩ ∧ keys.getLast? = some ⟨7, 3, 3⟩ ∧ routePath keys = true

/-- This is the precise extra fact needed to use the candidate graph for global coverage:
every finishing run's compressed projection is a listed candidate path.  It is left as a
definition/obligation rather than asserted as an axiom. -/
def GraphTraceCoverage (entry : Nes) (paths : List (List RouteKey)) : Prop :=
  ∀ pads, machineFinished entry pads →
    machineRouteTrace entry pads ∈ paths ∧ candidateTrace entry pads

/-- A graph path can be turned into a machine route case once its duration lower bound is
proved.  Keeping this constructor separate prevents a census from masquerading as a
lower-bound theorem. -/
def pathRouteCase (entry : Nes) (path : List RouteKey) (bound : Nat)
    (lower : ∀ pads, machineRouteTrace entry pads = path →
      machineFinished entry pads → bound ≤ pads.length) : MachineRouteCase entry :=
  machineRouteCase entry (toString path.length)
    (fun pads => machineRouteTrace entry pads = path) bound lower

end NesMario.Bounds

#print axioms NesMario.Bounds.referencePath_isRoutePath
