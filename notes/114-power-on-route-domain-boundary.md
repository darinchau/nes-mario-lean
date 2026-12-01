# 114 — Power-on route-domain boundary

Status: item 1 of the requested sequence reached a genuine decision boundary.  The
unqualified arbitrary-power-on invariant is false; items 2–3 should not be proved against
that false domain.

## Exact counterexample

`NesMario/Bounds/RouteGraph.lean` now proves:

```lean
machineRouteKey_rom_invalid (rom : Rom) :
  ¬ (machineRouteKey (Nes.rom rom)).Valid

machineRouteValid_rom_false (rom : Rom) :
  ¬ MachineRouteValid (Nes.rom rom)
```

`Nes.power` leaves the `ram` field at its default zero-filled 2 KiB array.  The route
projection reads `$761`, `$750`, and `$75f`, hence every power-on state has raw route key
`(world, level, area) = (0, 0, 0)` before conversion.  `ramRouteKey` converts the world
byte with `world - 1`, which wraps in `UInt8`, giving area index `8`.  Since
`worldSize 0 = 4`, the key is invalid.  The second theorem uses the initial RAM snapshot
in `machineKeyTrace entry []`.

This is independent of the PRG/CHR contents: it concerns default RAM, not a missing ROM
table.  Stage-1 frame congruence and its `concretePre` conditions do not establish any RAM
route-index validity; `concretePre` contains frame parity, FCEUX, CPU post-state,
non-frozen, and nonnegative-PC conditions only.

## Why this is a real boundary

The requested item 1 was to prove the reachable-state index invariant.  If `entry` means
arbitrary `Nes.rom rom`, the requested proposition is refutable, so no proof of items 1–3
under that exact quantification is possible.  The existing `MachineRouteValid` and
`MachineRouteStepLaw` remain useful as obligations for a specified post-boot/reachable
entry, but they must not be marketed as theorems for arbitrary power-on states.

The graph also intentionally contains only normal flagpole, pipe, warp, and world-entry
edges.  It has no death/restart event, and its simple-path enumerator removes repeated
keys.  Therefore a universal arbitrary-pad coverage theorem needs an explicit treatment
of pre-route boot, death/restart, invalid or ghost states, and exceptional control flow;
those are not consequences of the new generic compression theorem.

## Decision required

Choose the intended domain before continuing with item 2:

**(a) Post-boot route domain (recommended for the current optimality proof).**  Define a
precise `RouteEntryOk`/`RouteState` predicate with valid route indices, CPU/game-code
reachability, and any needed FCEUX/frame conditions.  Treat power-on boot as a separately
bounded prefix, then prove the step law only on that domain.  This keeps the route graph
small but requires changing the global coverage statement to include the boot prefix.

**(b) Full arbitrary-entry coverage.**  Add explicit pre-route, death/restart, invalid-state,
ghost-pipe, and exceptional-control cases to the route relation and coverage theorem, and
prove their bounds.  This is more general and substantially larger; it cannot be obtained
by merely adding a valid-index hypothesis to the current `MachineRouteStepLaw`.

The existing arbitrary-entry `GraphTraceCoverage` interface is therefore a specification
of the desired result, not an established theorem.  No global lower-bound arithmetic is
changed by this note.
