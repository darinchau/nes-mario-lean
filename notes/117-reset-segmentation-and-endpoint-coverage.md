# 117 — Reset segmentation and endpoint coverage

Status: current implementation of the user's choice (m02522): primarily reset segmentation
(a), with the no-reset restriction (b) proved locally for each segment.

## Reset-aware item 1/2 bridge

`NesMario/Bounds/RouteSegment.lean` defines `RouteReset` as a nontrivial transition to any
valid key whose level and area are zero.  The world may change, covering both ordinary death
and menu/game-over restart shapes.  `isReset` is the corresponding kernel-computable Boolean.

`RouteStepOrReset` is the union of the forward graph step and this reset event.
`routeStepOrReset_valid` proves destination validity.  `MachineRouteWalkLaw` is the exact
prefix-indexed one-frame obligation with reset events permitted.

Proved consequences:

- `routeWalk_machineKeyTrace`: a machine walk law gives every adjacent raw-key relation.
- `machineRouteValid_of_walkLaw`: valid entry plus the walk law proves the complete raw-key
  validity invariant, including resets.
- `routeStepPath_of_walk_noReset` and `routePath_compress_of_walk_noReset`: restriction (b)
  reduces a walk segment to the already-proved forward path bridge.
- `ramRouteKey_levelReset`, `routeReset_levelReset`, and
  `routeStepOrReset_levelReset`: the three-byte normal level-reset RAM pattern projects to
  `resetTarget`; a no-op reset is classified as equality.

These do not assert that all exact SMB frames already satisfy `MachineRouteWalkLaw`.

## Reset splitter

`splitResets` splits immediately before each reset, retaining every key without duplicating
frame boundaries.  Proved invariants:

- `splitResets_nonempty`, `splitResets_head`, and `splitResets_all_nonempty`;
- `flatten_splitResets`: concatenating segments reproduces the raw trace exactly;
- `sum_lengths_splitResets`: segment lengths sum to the raw trace length;
- `splitResets_noReset`: every emitted segment satisfies restriction (b);
- `splitResets_paths`: under `routeWalk`, every segment's consecutive-key compression is a
  forward `routePath`;
- `splitResets_last` and `splitResets_last_path`: the final segment preserves the raw final
  endpoint and has a forward path proof.

`machine_last_segment_path` specializes these facts to an exact finite controller-input run.

## Finite endpoint coverage (item 3)

`NesMario/Bounds/RouteGraph.lean` now proves:

- `routeEdges_goal_nil`: the goal key has no outgoing graph edge;
- `mem_pathsFromFuel_of_path`: every accepted path with a fuel-compatible length and final
  goal key is produced by the enumerator (induction on fuel);
- `mem_routePathsFrom_of_path`: every simple path with known start, goal endpoint, and at
  most 36 keys belongs to `routePathsFrom start`;
- `compressKeys_last?`: compression preserves the final key as well as the first.

`machineKeyTrace_last` identifies the raw trace endpoint with the exact final run state.
`machine_last_segment_mem_routePaths` therefore puts the compressed final segment in a finite
census once its simplicity and length ≤36 are supplied.  These two conditions remain explicit;
they are not inferred merely from the census.

## Final-suffix lower-bound composition

`machine_last_segment_lower` proves that any bound `B ≤ seg.length - 1` on the final segment
also gives `B ≤ pads.length`.  It uses `sum_lengths_splitResets` and the exact machine trace
length, so earlier/reset prefixes cannot make a run faster than its final clean suffix.

The remaining work is game-specific rather than another reset-design choice:

1. prove `MachineRouteWalkLaw` from exact CPU dispatch and route-RAM writes, including an
   explicit exceptional-control/ACE case where necessary;
2. prove simplicity and the 36-key bound for each final compressed suffix (or refine the
   enumerator to match the actual reachable relation);
3. prove the nontrivial per-path duration lower bounds needed for 17,671, then feed them
   through the final-suffix and `Coverage.lean` composition.

## Verification

Full `lake build`: 264 jobs successful.  Axiom audits for enumerator completeness,
reset-aware validity, splitter correctness, final endpoint coverage, and final-suffix lower
bounds contain only ordinary `propext`, `Classical.choice`, and/or `Quot.sound`; no `sorryAx`
or `native_decide`.
