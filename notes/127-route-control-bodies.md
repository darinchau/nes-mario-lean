# 127. Route-safe RTS, RTI, and JSR bodies

## What is proved

`NesMario/Proofs/RouteControl.lean` proves exact RAM preservation for `RTS` and
`RTI`, including stack reads and status restoration. It derives
`ExecRouteLaw` for both without a stack-destination hypothesis.

`JSR` is proved directly with `NesMario.exec_ramSize` and two applications of
`push_machineRouteKey`. Its two stack writes are outside `$075f`–`$0770`; the
proof also handles the initial operand bus read. The final dispatcher covers
`RTS`, `RTI`, and `JSR`.

This replaces an expensive `RouteInv`/`CpuRam` composition that elaboration could
not finish. The direct proof uses exact machine definitions and no new axioms.
`NesMario/All.lean` imports the module.

## Remaining boundary

The stack PC relation is still not proved: RTS/RTI/JSR route safety does not
connect their dynamic stack effects to the static CFG return/stack edges. Other
unofficial control opcodes, stores to route addresses, RMW instructions, actual
SMB reachable body coverage, and per-path duration bounds remain open.

The full `lake build` passed **330 jobs**. No global 17,671-frame lower bound or
actual SMB `MachineRouteWalkLaw` is claimed.
