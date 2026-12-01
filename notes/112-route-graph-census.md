# Route graph census and exact machine projection

## Scope

This round starts replacing the route-canonicity hypothesis with a finite route graph.
The graph is a **candidate census**, not yet a proof of coverage of arbitrary finishing
inputs.  The new definitions are in `NesMario/Bounds/RouteGraph.lean`; the independent
reference implementation is `tools/route/census.py`.

A `RouteKey` is `(WorldNumber, LevelNumber, AreaNumber)`, all zero-based.  The Lean graph
uses the existing ROM tables and area decoder in `NesMario/Bounds/Level.lean`; it does
not contain a second hand-copied route list.

## ROM mechanisms represented

- `worldSize` is derived from `$9cb4` (`WorldAddrOffsets`) and the 36-entry `$9cbc`
  table.  The sizes are `[5,5,4,5,4,4,5,4]`, hence 144 candidate keys with four level
  values per world.
- Ordinary flagpole completion advances `(level, area)` together.  A pipe can advance
  `area` while leaving `level` fixed.  Castle completion advances world and resets both
  counters.
- `ScrollLockObject_Warp` is row `$0d`, object id 5 in `DecodeAreaData`.
- `HandlePipeEntry` uses `WarpZoneControl` to select three entries in the table at
  `$87f2`: `04 03 02 00 24 05 24 00 08 07 06 00`.  `$24` is a placeholder and is
  excluded, not interpreted as world 36.
- World 1 uses the 4-3-2 table.  In later worlds, `AreaType = 1` selects 8-7-6;
  other types select the middle table.  The type-0 check in the disassembly is the
  `DEY` before the branch, so the actual ground test is `AreaType = 1`.
- `ParseRow0e` (`$c231`) overrides `AreaPointer` and `EntrancePage`.  In particular,
  4-2's base pointer `$41` has the override to warp-room pointer `$2f`.  The graph
  includes both base and matching overridden pointers.

`NesMario/Bounds/Level.lean` now embeds the exact enemy-data stream at `$a105` for
pointer `$41` (46 bytes through `$ff`).  Without this chunk, Lean correctly reported
that the reference path was absent: the old compiled data could not see the `$2f`
override.  `python tools/bounds_level.py romcheck` now checks 1553 bytes with zero
mismatching chunks.

## Census result

Command:

```text
python tools/route/census.py --max-paths 1000000
```

Result:

- 144 candidate keys.
- HappyLee reference path included: **True**.
- 4717 simple paths from `(0,0,0)` to `(7,3,3)`; enumeration was not truncated.
- Fewest transitions: 9.
- Edge uses across all returned paths: flagpole 86788, pipe 15532, warp-left 568,
  warp-middle 2476, warp-right 2840, world 22251.

The shortest-path list includes the HappyLee area-key projection:

```text
(0,0,0) → (0,1,1) → (0,1,2) → (3,0,0) → (3,1,1)
→ (3,1,2) → (7,0,0) → (7,1,1) → (7,2,2) → (7,3,3)
```

The two warp-left edges are 1-2 → 4-1 and 4-2 → 8-1.

## Lean results

The Python census initially mislabeled the 4-2 `$41` exit: filtering blank `$24`
pipe entries before `enumerate` shifted the middle choice to `warp-left`.  It now
returns `(choice, destination)` pairs before filtering.  Lean's `filterMap` already
preserved the choice indices.  An all-key export/diff now reports zero differing edge
lists between the two implementations.

`NesMario/Bounds/RouteGraph.lean` defines:

- `RouteKey`, `RouteEdge`, `TransitionKind`, `routeKeys`, and `routeEdges`;
- ROM-derived `warpControl`, `warpDestination`, `hasWarpObject`, `warpPointers`;
- computable `routePath : List RouteKey → Bool`;
- `pathsFromFuel` and `routePaths`, a kernel-evaluable enumerator with fuel 36
  (at most 35 transitions), plus `simplePath` filtering.  Its length is 4717 and its
  longest listed path has 36 keys, matching Python's depth-40 census;
- `referencePath` and `referencePath_isRoutePath : routePath referencePath = true`,
  checked by kernel `decide` (axiom report: `propext` only);
- `referencePath_mem_routePaths`, proved by nine explicit edge witnesses and
  `List.mem_filter`, rather than reducing the entire census in one `decide`;
- `ramRouteKey`, `machineRouteKey`, `machineKeyTrace`, `compressKeys`, and
  `machineRouteTrace`, projecting exact `Nes` RAM snapshots;
- `candidateTrace`, `GraphTraceCoverage`, and `pathRouteCase`, which connect a future
  path list to the existing `Bounds.Coverage` route-case interface.

The module is imported by both `NesMario.lean` and `NesMario/All.lean`.

## Explicit non-results / next obligations

1. The 4717 paths are not a machine-coverage theorem.  I still need a machine proof that
   valid finishing runs have bounded/valid world, level, and area indices and that their
   compressed RAM projection follows one of the graph edges.
2. Loops, repeated visits, arbitrary writes to RAM, alternate area destinations, and
   indirect `JumpEngine` dispatch are not excluded by this census.  They must be handled
   by invariants, additional graph states/edges, or explicit alternative cases.
3. The graph's pipe and warp edges are candidate transitions, not reachability claims.
   Lower bounds for each retained route case are still required.  The generic route
   floor remains `routeFloor cases`; 13322 remains the old conditional bound and is not
   a new global minimum over these 4717 candidates.
4. The reference-path Lean theorems check graph consistency and finite-list membership,
   not that the HappyLee movie produces exactly this RAM trace.  That trace equality is
   a separate replay/projection theorem.

`row0eOverrides` now uses `romByte?`, returning no overrides when enemy-stream bytes
are absent from the compiled ROM subset.  Previously absent bytes became zero through
`romByte`, manufacturing phantom overrides and warp edges for eight 4-x keys.  The
four embedded enemy streams are all complete through their `$ff` terminator; absent
streams are conservatively ignored rather than guessed.
5. A bounded Lean path enumerator and a finite list of `MachineRouteCase`s are the next
   composition step; per-path lower-bound proofs must not be replaced by a universal
   route-canonicity assumption.
