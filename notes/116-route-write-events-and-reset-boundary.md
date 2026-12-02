# 116 — Route write events and the reset decision boundary

Status: historical boundary after `3c83f78`; the user selected primarily reset segmentation
in m02522.  The generic implementation and item-3 composition are now in note 117 and
`NesMario/Bounds/RouteSegment.lean`; exact SMB machine coverage remains open.

## RAM-level event lemmas in `NesMario/Bounds/RouteDomain.lean`

`ramRouteKey_rawWrite_of_not_route` says a raw write leaves `ramRouteKey` unchanged for
every address other than the `$075c`, `$075f`, and `$0760` mirrors.

`routeStep_step_of_ram_eq` lifts RAM equality across one exact `Nes.step`, including the
fact that the frame operation writes only the controller mirror, and gives the unchanged
`RouteStep` case.

For the recognized game writes, the following exact key/effect theorems are proved:

- `ramRouteKey_nextArea_set` and `routeStep_nextArea_set`: `NextArea`'s level increment
  followed by area increment, producing `.flagpole` under its level/area guards.
- `ramRouteKey_nextWorld_set` and `routeStep_nextWorld_set`: clear area, clear level,
  increment world, producing `.world` under the castle/world guards.
- `ramRouteKey_pipe_set` and `routeStep_pipe_set`: non-warp pipe area advancement.
- `ramRouteKey_world_reset_set`: the three warp-branch writes produce
  `(newWorld.toNat, 0, 0)`.
- `routeStep_warp_set`: combines those writes with explicit `warpPointers` membership,
  `warpDestination` alignment, `choice < 3`, and destination reset fields to produce
  `.warpLeft`, `.warpMiddle`, or `.warpRight`.

These are byte-effect and graph-membership theorems, not assertions that every CPU path
reaches the corresponding write sequence.  The remaining item-2 work is to connect exact
`Nes.step` control flow, the area-pointer/warp-control invariants, and ordinary unchanged
frames to these lemmas.

## Genuine boundary: resets are not forward edges

`routeStep_level_reset_not_edge` proves both of these keys valid and proves there is no
`RouteStep` between them:

```text
⟨0, 2, 2⟩  --level/death reset-->  ⟨0, 0, 0⟩
```

The negation is checked by the finite Boolean destination test, not by an assertion that
all deaths have already been modeled.  The disassembly's death/reset paths explain why
this shape must be considered.  Consequently `MachineRouteStepLaw` cannot be used as a
universal forward-only law for all post-boot inputs unless no-reset states are separately
proved or resets receive their own relation/case.

This is a real coverage decision, not a Lean implementation inconvenience:

1. **Segment at resets (recommended).** Keep the forward graph for the clean suffix after
   the last death/restart, model reset events separately, and use nonnegativity of the
   discarded prefix.  This handles arbitrary successful inputs without adding backward
   edges to the simple-path census.
2. **Restrict to a no-death domain.** Prove that the optimal/lower-bound analysis can
   discard every run with a death, or supply a separate lower bound for those runs.
3. **Extend the graph with reset edges.** Add backward transitions and replace the current
   simple-path/path-length treatment with reset-aware walk coverage and costs.

Item 3 (endpoint, loop, and finite-path coverage) should not be presented as solved until
one of these reset semantics is selected and its machine connection is proved.

## Verification

Direct `lake env lean NesMario/Bounds/RouteDomain.lean` and
`lake build NesMario.Bounds.RouteDomain` are green.  No `sorryAx` or `native_decide` is
used by the new route-write or counterexample theorems; only the project's ordinary logical
axioms are expected.  Full-root verification is recorded in the commit check.
