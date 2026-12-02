# 118 — Exact CPU fetch and the decode-domain correction

Status: current item-2 implementation after the reset/endpoint modules.  The generic CPU
transport is proved; the SMB-specific decode domain is still the remaining construction.

## Exact fetch facts

`NesMario/Proofs/Fetch.lean` proves PPU/CPU-bus projections for `pc`, `ta`, and PRG ROM,
then proves:

- `fetch_run_pc`: post-fetch `pc = old pc + 1`;
- `fetch_run_ta`: post-fetch `ta` is preserved (fetch does not set `ta`);
- `fetch_run_rom_value` and `fetch_run_rom`: the fetched byte is the fixed PRG byte when
  `pc ≥ $8000`;
- `fetch_run_rom_bridge`: the combined exact state/value result.

The `ta = pc` form is available only under the explicit precondition `n.ta = n.pc`.
This correction matters for addressing proofs and is not an optional convention.

## Why the old all-opcode premise was removed

`NesMario/Bounds/RouteCpu.lean` proves `not_execRouteLaw_STA`.  Take a machine with
2 KiB zero RAM, valid route key `(0,0,0)`, `ta = $075f` (WorldNumber), and `A = 8`.
The exact `STA` body writes 8 to WorldNumber.  The next key is `(8,0,0)`, which is invalid,
so it cannot satisfy `RouteStepOrReset`.  Therefore a universal
`∀ opc, ExecRouteLaw (opTable[opc]!).1` assumption is false even before considering CPU
control flow.  `exec_sta_ram` and the specialized world-write theorem expose the exact RAM
calculation used by this counterexample.

## Sound replacement

`RouteDecodeDomain` packages the remaining program-level facts:

- `state n` is the post-boot reachable-state predicate;
- `rel n opc` tracks the actual decoded opcode;
- `pcRom` says reachable instruction pointers are in PRG ROM;
- `initial` relates a reachable state to the byte read at its old PC;
- `fetch` and `addr` preserve both the reachable-state and decode predicates;
- `body` proves RAM-size preservation and `RouteStepOrReset` for that decoded body only.

The CPU theorem quantifies over `D.state n`, not over every state with valid route RAM.
This is necessary because arbitrary valid-RAM states can have a non-ROM PC or a hostile
`ta`; neither is evidence about a hard-boot game run.

`routeStepOrReset_bind_at` is the precise bind rule for the actual prefix value/state.
`cpuTick_routeStepOrReset D` uses this rule twice, then transports the body through the
optional NMI.  It no longer asks for an impossible all-opcode theorem.

## Concrete post-boot construction

`DecodeReachable rom` is an inductive relation with three constructors: a `BootReachable`
frame state paired with the byte at its old PC, an exact fetch transition, and an exact
addressing transition.  `decodeDomain` therefore proves opcode tracking through fetch and
addressing by construction; it does not infer an opcode from the incremented PC.

`boot_cpuTick_routeStepOrReset` specializes the generic CPU theorem to this relation.  Its
only remaining premises are the game-specific ROM-PC theorem and the decoded-body law.
No reference-movie assumption or all-opcode assumption is used.

## What remains for item 2

1. prove the ROM-PC theorem for the selected hard-boot frame states;
2. prove route-safe instruction bodies on `DecodeReachable` states, including writes,
   branches, calls, returns, NMI, and the reset/exceptional-control cases;
3. lift the resulting per-tick law to frame boundaries and the reset-aware machine walk law.

The generic reset splitter, valid-key invariant, finite endpoint coverage, and final-suffix
composition from notes 116–117 are already proved.  Per-path duration bounds for the global
17,671-frame objective remain separate.

## Verification

`lake build NesMario.Bounds.RouteCpu` is green with the explicit reachable-state predicate.
The counterexample and the decode-domain proof use no `sorry`, `native_decide`, or new axioms.
A full-library build is run before the checkpoint commit.
