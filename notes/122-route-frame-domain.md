# Closed tick-domain and multi-tick route bridge

## Scope

This continues the selected post-boot fixed-ROM domain: hard console boot, finite
controller inputs, and last-input termination. Arbitrary RAM execution and cartridge-swap
ACE remain outside the domain.

## New generic machine results

`NesMario/Bounds/RouteFrame.lean` adds the missing sequencing layer between exact CPU ticks
and the existing frame-level route machinery:

- `RouteStepOrResetStar` is a zero-or-more route-event relation.
  `TickRouteInvariant.stepAux_star` lifts a closed tick-domain invariant through `stepAux`,
  including `frameReady`, `frozen`, and `setFault` branches. `TickRouteInvariant.step_star`
  lifts it to one frame, and `machineRouteValid_of_frameLaw` supplies route validity.
- `TickRouteInvariant` packages boot, pad, frame, fault, tick, and route-event constructors.
  `TickRouteInvariant.run_inv` proves preservation along a whole pad list.
- `TickReachable` and `TickDecodeReachable` are inductive, fixed-ROM relations for states
  reached by boot steps and intermediate CPU ticks. `tickDecodeDomain` supplies the existing
  `RouteDecodeDomain` field from the exact opcode decoder.
- `tick_cpuTick_routeStepOrReset`, `tickRouteInvariant`, `boot_machineRouteFrameLaw`,
  `boot_machineRouteValid_of_tickDomain`, and
  `boot_machineRouteWalkLaw_of_tickDomain` assemble the generic route bridge. The latter
  uses an explicit `MachineRouteAtomic` premise when the old one-edge-per-frame API is
  required.

`RouteCpu.lean` was rebuilt after the new `PrgM`/`RamSize` imports changed simplification.
Its exact INC/store equations are green; `push_ram_size` now delegates to the existing
`RamSizeM.push_ramSizeM` lemma instead of reducing the whole stack-write record.

## What is and is not discharged

The theorems above close the **generic** multi-tick and frame-to-walk composition. They do
not assert that arbitrary machine states follow the SMB route. The remaining concrete
premises are:

1. a fixed-ROM reachable PC/decode invariant satisfying the `hpc` field;
2. route-safe semantics for every instruction body and interrupt reachable in that
   invariant, satisfying `hbody`;
3. the one-event-per-frame condition `MachineRouteAtomic`, if the old walk API is used;
4. per-path duration bounds and final endpoint coverage for item 3.

The existing `BootRoute.lean` theorem remains only the first-tick base case. The new
`TickReachable` relation makes the later-frame induction explicit rather than silently
assuming it.

## Validation

Full `lake build` passed **303 jobs**. The new RouteFrame file compiles directly and the
RouteCpu dependency build passed 69 jobs. Axiom audits of the generic tick/frame and
walk-transport theorems report `propext`, `Classical.choice`, and `Quot.sound`; the concrete
boot-key certificate contributes its documented `native_decide` axiom. The boot modules retain
their fixed-ROM proofs; some concrete boot equality checks use `native_decide`, not `decide`.
No global 17,671-frame optimality theorem or actual SMB `MachineRouteWalkLaw` is claimed.
