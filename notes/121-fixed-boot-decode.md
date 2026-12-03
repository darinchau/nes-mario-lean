# Fixed-ROM boot decode and first route-safe CPU tick

## Scope

This continues the selected post-boot domain: hard console boot, finite controller
inputs, and termination on the last input. It does not cover arbitrary RAM execution,
cartridge-swap ACE, or a complete SMB route walk.

## Exact fixed-ROM boot facts

`NesMario/Proofs/Prg.lean` proves that opcode bodies, addressing, interrupts, CPU ticks,
and bounded `step` preserve `prg`. `NesMario/Proofs/BootSmb.lean` specializes this to
`NesMario/Rom.lean`:

- `smb_power_prg`, `smb_boot_prg`: the fixed PRG image survives power and boot;
- `smb_boot_pc`, `smb_boot_pc_value`: the boot PC is the reset vector, `$8000`;
- `smb_boot_pc_rom`: the boot PC is in ROM;
- `smb_boot_opcode`, `smb_boot_raw_opcode`, `smb_boot_opcode_value`: the first opcode
  is read from the fixed PRG and equals `$78` (`SEI`);
- `smb_boot_ram_size` and `smb_boot_routeKey_valid`: the concrete boot state has 2 KiB
  RAM and valid `(0,0,0)` route key, both kernel-evaluated with `decide`.

`NesMario/Proofs/BootRoute.lean` defines `BootDecode`, a singleton boot decode relation,
and `bootOnlyDomain`. `smb_boot_decodeReachable` and
`smb_boot_cpuTick_routeStepOrReset` are unconditional: the first exact CPU tick from the
fixed boot entry preserves `RouteStepOrReset`. This is a base case, not a proof for later
frames.

## Other verified changes

`NesMario/Proofs/Boot.lean` supplies generic reset/PC/PRG projections. Its stale record
layout and redundant tactic were repaired when the complete rebuild exposed them.
`RouteGraph.routeMap` and `routeTransition` now return no entry for invalid sources and
no fabricated transition for `1-2 -> 5-1`; the Python census checks the same regression.
The ROM generator check passes on the 40,976-byte image with SHA-256
`f61548fdf1670cffefcc4f0b7bdcdd9eaba0c226e3b74f8666071496988248de`.

Full `lake build` passed 280 jobs at this checkpoint. Later concrete boot certificates use
`native_decide` for the finite route-key equality; the generic PRG and route-transport proofs
continue to use ordinary logical axioms. No `sorryAx` is used.

## PRG preservation is compositional

`Proofs/PrgM.lean` now provides the shared one-machine invariant `PrgM` and proves it for the
full `addr : Mode → M Unit` dispatcher, all addressing helpers, `branch : ModeBranch → M Unit`,
`interruptTail`, and `interrupt`. The proof is adapted from the existing congruence structure but
contains no `sorry`; it uses `PrgM.getField`, `PrgM.bind`, and explicit branch/fault splits.
`Proofs/Prg.lean` imports this interface, so `addr_prg`, `interrupt_prg`, and `cpuTick_prg` no
longer rely on whole-dispatcher simplification. The earlier addressing timeout is resolved.

## Remaining obligations

The actual `MachineRouteWalkLaw` still requires a reachable program/decode invariant,
all reachable instruction-body route cases (including stores, branches, RMW, and
control flow), and frame-level sequencing. Item 3 still needs per-path duration bounds
and endpoint composition. The global 17,671-frame optimality theorem is not discharged.
