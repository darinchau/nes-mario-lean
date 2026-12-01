# 110 — Route coverage and alternative lower bounds

## Why this module

The 13,322 figure is not an unconditional statement about every controller sequence.
`Bounds/Load.lean` proves the arithmetic assembly, while `Bounds/Assembled.lean` obtains
11,735 travel frames only after route decomposition, physics, coverage, and hand-off
hypotheses. In particular, `hK` says that the run has the assumed canonical route
composition; it is not a theorem that every finishing run follows HappyLee's route.

The user explicitly approved multiple route-specific lower bounds if `hK` is not universally
true. `NesMario/Bounds/Coverage.lean` is the first implementation of that design.

## What is now proved

`RouteCase α duration finished` contains:

- a named route predicate `holds`;
- a numeric `bound`;
- `lower : ∀ r, holds r → finished r → bound ≤ duration r`.

`RouteCoverage cases` means that every run satisfying `finished` belongs to at least one
listed case. It deliberately quantifies over finishing runs only; non-finishing runs do not
need artificial durations. `routeFloor` is the minimum of all branch bounds (zero for an
empty list). Theorems `routeFloor_le_duration`, `RouteCoverage.cons`, and
`RouteCoverage.append` compose branch-specific proofs without assuming canonicity.

There are two machine-facing interfaces:

1. `MachineRouteCase` uses finite P1 input lists, `NesMario.step`, and the strict world-8
   predicate `Endgame.isAxeEnd`. The theorem
   `axeEndOptimal_of_machineRouteCoverage` proves
   `Endgame.AxeEndOptimalFrom NesMario.step Nes.ram entry M` from coverage, a floor at least
   `M`, and `0 < M`. `tasObjective_of_machineRouteCoverage` specializes this to 17,671.
2. `machineRams` constructs the actual finite RAM trace (entry snapshot plus one snapshot per
   P1 input). `machineObjective` applies the existing checked `Smb.objective`, and
   `tasObjective_lower_of_machineObjectiveCoverage` proves:

   ```lean
   ∀ pads d, machineObjective entry pads = some d → 17671 ≤ d
   ```

   assuming `MachineObjectiveCoverage` and a floor of at least 17,671. This preserves the
   existing control-to-axe timing definition and its `Option` partiality. The companion
   `machineRams_length` theorem pins down the entry/post-step indexing.

All are ordinary Lean proofs. Direct `lake env lean NesMario/Bounds/Coverage.lean` is green;
the reported dependencies are `propext`, `Classical.choice`, and `Quot.sound`, with no
`SorryAx` or `native_decide` in this module.

## What is not proved

- No finite list of actual SMB route cases has been supplied yet, and no
  `MachineRouteCoverage` instance is claimed. The old 11,735 theorem can become one branch
  only after a machine trace is decomposed and its per-leg hypotheses are discharged.
- No boot-to-entry theorem is supplied. `entry` is explicit; `Nes.boot` and title/control
  prefix handling remain separate work.
- The input model here is one P1 byte per `Nes.step` frame. P2, sub-frame writes, and the
  unrestricted-input reduction are not silently included.
- The strict `isAxeEnd` interface checks world 8; `Smb.objective` retains its existing loose
  `isAxe` predicate. These interfaces are related but not asserted definitionally equal.
- Stage 2 frame-boundary preservation and the exact per-frame physics remain independent
  obligations. This module does not turn the 13,322 arithmetic assembly into a global
  machine theorem.

## Next research step

Populate the finite route graph from the ROM's area-change code (warp zones, pipes, normal
level progression), with no-ACE/control-flow legality as an explicit gate. Give each graph
class its own lower-bound case and prove coverage of every finishing trace. If the canonical
route is not universal, add its alternatives rather than strengthening `hK` falsely.

Verification command:

```bash
source scripts/lean4-env.sh && lake build NesMario.Bounds.Coverage
```
