# 115 — Post-boot route domain

Status: current item-1 infrastructure under the user's selected option (a) (m01924).
The arbitrary-state formulation remains intentionally excluded.

## Domain and exact-machine facts

`NesMario/Bounds/RouteDomain.lean` defines:

- `BootReachable rom entry`: there is a successful `NesMario.boot rom = .ok base` and a
  finite controller-input suffix taking `base` to `entry` through the exact
  `NesMario.step` model.
- `RouteEntryOk rom entry`: `BootReachable rom entry` plus validity of the entry route key.

This matches the intended post-boot domain.  It does not claim that arbitrary `Nes` records
or cartridge-swap ACE states are covered.  The hard-console power-on recipe is
`NesMario.power`; `NesMario.boot` additionally performs one zero-input step and reset.

Proved boot facts:

- `ofINes_ram`: successful iNES parsing has `zeros 0x800` CPU RAM.
- `dummies_ram`: dummy reads preserve CPU RAM.
- `power_ram`: successful `NesMario.power` therefore has zero-filled CPU RAM.
- `power_routeKey_valid`: the power-on route key is valid.
- `reset_ram` and `reset_routeKey`: reset preserves CPU RAM and the projected route key.

The `power_ram` proof maps the `Except` result through the RAM projection before reducing
`Except.pure`; this avoids normalizing the entire large `Nes` record.  The explicit
`NesMario` qualifications distinguish the exact model from the separate `Fast` model.

## Item-1 induction

`routeStep_valid` proves that a valid predecessor and a `RouteStep` edge/equality give a
valid successor.  `machineRouteValid_of_stepLaw` then proves:

```lean
(machineRouteKey entry).Valid → MachineRouteStepLaw entry → MachineRouteValid entry
```

The induction covers every finite input prefix and every raw frame key.  Consequently
`routeEntryOk_machineRouteValid` gives the same result for `RouteEntryOk` entries.

This is the strongest sound item-1 result before item 2: valid initial RAM and a route
step law are sufficient, but valid initial RAM alone cannot prove preservation under
arbitrary controller inputs.  The actual SMB `MachineRouteStepLaw` is still open and is
not asserted as an axiom.

## Remaining work

1. Prove the exact-machine one-frame route step law on the selected boot-reachable domain.
2. Add explicit endpoint, loop, death/restart, ghost-pipe, and exceptional-control cases
   where the simple candidate graph is insufficient.
3. Prove coverage of those cases and attach per-path lower bounds.

The global 17,671-frame objective and the existing conditional 13,322-frame arithmetic
are unchanged.

## Verification

Direct `lake env lean NesMario/Bounds/RouteDomain.lean` and
`lake build NesMario.Bounds.RouteDomain` are green.  The two remaining local warnings
are unused simp arguments retained because they are needed by elaboration/reduction in
the production proof.  No new axiom is introduced by these definitions or theorems.
