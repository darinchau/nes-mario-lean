# 113 — Route validity and the machine step-law bridge

Status: current implementation checkpoint after `af1189a`; generic graph/trace lemmas are
proved, while the SMB-specific machine coverage theorem remains open.

## What is proved in `NesMario/Bounds/RouteGraph.lean`

### Valid keys and edge closure

`RouteKey.Valid key` means `key.world < 8`, `key.level < 4`, and
`key.area < worldSize key.world`.  The theorem
`mem_routeKeys_iff_valid` identifies this predicate with membership in `routeKeys`.
`routeKeys_length` proves 144 keys and `routeKeys_nodup` proves uniqueness.

`routeEdgesClosed_true` is a kernel `decide` check over the finite graph.  The wrapper
`routeEdges_closed` converts it to:

```lean
key ∈ routeKeys → e ∈ routeEdges key → e.dest.Valid
```

Thus the candidate graph cannot leave the valid table-index domain.  This is a static
statement about graph data, not a claim that arbitrary RAM is valid.

### Frame relation and compression

`RouteStep before after` is either equality or an explicit `routeEdges before` successor.
`routeStepPath` applies that relation to every adjacent pair of a raw frame-key trace.

`compressKeys_head?` shows that compression retains the first key value of a nonempty
list.  `compressKeys_routePath` then proves:

```lean
routeStepPath keys → routePath (compressKeys keys) = true
```

`mem_compressKeys` proves the separate selection property: every key in the compressed
list already occurred in the raw list.  Consequently
`mem_machineRouteTrace_valid` transports a `MachineRouteValid entry` proof from raw
machine keys to compressed route keys.

### Exact-machine interface

`RouteStepLaw n` quantifies the one-frame relation over every controller byte at state `n`.
`MachineRouteStepLaw entry` quantifies that law over every exact prefix state
`Endgame.run NesMario.step entry pads`.

`routeStepPath_machineKeyTrace` proves the raw adjacent-pair relation from this law, and
`machineRouteTrace_routePath` combines it with compression:

```lean
MachineRouteStepLaw entry →
  routePath (machineRouteTrace entry pads) = true
```

This is the intended bridge between the cycle-accurate machine and the finite route graph.
The law itself is deliberately a proposition, not an axiom or a theorem asserted from the
reference movie.

## Remaining SMB-specific obligations

1. Prove `MachineRouteValid` on the chosen reachable entry domain.  In particular, establish
   valid world/level/area writes or exclude malformed states explicitly.
2. Prove `MachineRouteStepLaw`, or refine it with explicit death/restart, ghost-pipe, and
   exceptional-control cases.  This requires the real `Nes.step`/dispatch proof, not just ROM
   table inspection.  Arbitrary indirect dispatch and non-ACE assumptions remain separate.
3. Prove entry/axe endpoint conditions and handle repeated-key walks.  `routePaths` filters
   to simple paths, so deaths, resets, and other loops need either a segmentation argument or
   explicit additional cases; the new `RouteStep` theorem alone does not prove membership in
   `routePaths`.
4. Attach a duration lower bound to every covered path and compose those cases using
   `NesMario/Bounds/Coverage.lean`.

No change to the conditional 13,322-frame arithmetic is claimed here.

## Verification

Direct `lake env lean NesMario/Bounds/RouteGraph.lean` is green.  `#print axioms` on
`routeKeys_length`, `routeEdgesClosed_true`, `routeEdges_closed`,
`compressKeys_routePath`, `machineRouteTrace_routePath`, and
`mem_machineRouteTrace_valid` reports only ordinary `propext`, `Classical.choice`, and/or
`Quot.sound`; no `sorryAx` or `native_decide`.
