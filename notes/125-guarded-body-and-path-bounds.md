# 125 — Guarded official body law and path duration composition

## Scope

This continues the selected fixed-ROM post-boot approach for items 1–3. It adds
exact instruction-body coverage and the finite path-to-duration composition, but
does not yet prove the concrete reachable PC/decode invariant or numeric bounds.

## Exact body fragments

- `NesMario/Proofs/RouteBranch.lean` proves `RouteInv.branch` and
  `execRouteLaw_of_routeBranch` for all eight ordinary conditional branches.
- `NesMario/Proofs/RouteExtra.lean` proves route safety for `PHA`, `PHP`, `PLA`,
  `PLP`, `JMP`, and `BRK`. Stack writes use `$0100`–`$01ff`, outside all three
  route-byte mirrors. `routeInv_exec_BRK` includes the exact vector reads and
  control-flow updates.
- `NesMario/Proofs/RouteBody.lean` defines `RouteBodySafe`, `OfficialMn`, and
  `execRouteLaw_of_routeBodySafe`. The dispatcher covers pure bodies, branches,
  JSR/RTS/RTI, stack/JMP/BRK, ordinary stores outside route bytes, and the six
  core RMW operations outside route bytes. Route-byte writes remain separate
  event lemmas rather than being treated as no-ops.
- `RouteBody.lean` also provides `decodeDomain_of_official` and
  `boot_machineRouteWalkLaw_of_official`. The latter has exactly the remaining
  game-specific inputs: fixed-ROM tick PC lower bound, official decode,
  non-route store/RMW effective addresses, and `MachineRouteAtomic`.
- Corrected a pre-existing projection typo in `RouteRmw.exec_rmw_route`: the
  target state is `.2`, not `.1`; added `routeStepOrReset_rmw_get` to handle the
  initial register read without whole-record unification.

## Path duration composition

`NesMario/Bounds/RoutePathBounds.lean` defines `pathRouteCases` and proves
`pathRouteCases_coverage` and `pathRouteCases_floor`. Given a lower bound for
every listed graph path and `GraphTraceCoverage`, every finishing input list is
bounded by the finite route floor. This is the item-3 composition theorem; the
actual numeric per-path lower bounds still require movement, timer, and endgame
physics.

## Remaining concrete work

1. Prove a fixed-ROM reachable control-flow invariant sufficient for
   `TickReachable`/`TickDecodeReachable`: ROM PCs, official opcodes, and the
   effective-address conditions for stores/RMWs. Include stack/indirect jumps,
   interrupts, and data-versus-code separation.
2. Prove `MachineRouteAtomic` or generalize the graph trace to handle multiple
   route events within one frame; long loops such as the title-screen reset
   remain segmentation obligations.
3. Supply actual per-path duration functions and discharge their lower-bound
   proofs, then combine with the existing global frame arithmetic.

No unconditional SMB optimality theorem or 17,671-frame lower bound is claimed.

## Verification

- Direct `RouteBranch.lean` and `RouteExtra.lean` checks passed.
- `lake build NesMario.Proofs.RouteBody` passed **87 jobs**.
- New root and `NesMario/All.lean` imports include the branch, extra, body, and
  path-bound modules. Full-project build is the remaining release check.
- New proofs use ordinary logical axioms; the previously documented concrete
  boot-key certificates retain their separate `native_decide` usage.
