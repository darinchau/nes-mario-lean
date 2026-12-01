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

/-- The finite candidate census with at most 35 transitions.  This is a data list,
not yet a proof that arbitrary machine runs belong to it. -/
def routePaths : List (List RouteKey) :=
  (pathsFromFuel 36 ⟨0, 0, 0⟩).filter simplePath

set_option maxRecDepth 100000 in
/-- The reference path is accepted by the ROM-derived candidate graph.  This checks graph
consistency only; it is not a proof that the reference movie has this RAM projection. -/
theorem referencePath_isRoutePath : routePath referencePath = true := by decide

/-- Extend a path witness by one explicit graph edge. -/
theorem mem_pathsFromFuel_cons {fuel : Nat} {key : RouteKey} {tail : List RouteKey}
    (e : RouteEdge) (he : e ∈ routeEdges key)
    (ht : tail ∈ pathsFromFuel fuel e.dest) (hgoal : key ≠ ⟨7, 3, 3⟩) :
    key :: tail ∈ pathsFromFuel (fuel + 1) key := by
  simp only [pathsFromFuel, hgoal, ↓reduceIte]
  exact List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨tail, ht, rfl⟩⟩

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

/-- Candidate route events of a finite exact-machine run.  No claim is made that this
list is nonempty, valid, or complete for an arbitrary run. -/
def machineRouteTrace (entry : Nes) (pads : List UInt8) : List RouteKey :=
  compressKeys (machineKeyTrace entry pads)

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
