# 109 — Stage 1 machine/frame congruence closed

Date: 2026-07-31 (working session; use the repository commit date as authoritative if these differ).

## Result

The machine-to-frame bridge's Stage 1 congruence obligation is now proved and wired into the
root development.  In particular, there is no longer a `CongF (step pad)` hypothesis on the
Stage 1 frame-map theorem or on the reachability wrappers.

The main new theorem is:

```lean
theorem step_cong (pad : UInt8) : CongF (step pad)
```

with the supporting chain

```text
PPU/bus clean-state primitives
  → all 77 exact CPU opcode bodies
  → cpuTick_cong
  → stepAux_cong (fuel induction)
  → step_cong
  → Stage1.next_eq_abs_step / Reach.next_correct_reachable
```

`CongF f` means `Nes.clean (f n) = Nes.clean (f (Nes.clean n))`; `Nes.clean` erases only the
CPU `cyc` and `fault` fields.  This is the intended weak congruence, not the false stronger claim
that `cyc` itself is unchanged by a CPU tick.

## Files and proof organization

- `NesMario/Proofs/StepCongCpu.lean`: `CongM`/`CongG` StateT combinators, bus reads/writes, DMA,
  APU/accessor cases, and the PPU register/VRAM clean-state lemmas.  The register proofs use the
  existing `Junky` automation where useful; the seven-way dispatch is split into explicit state
  functions rather than relying on a large whole-record simplifier.
- `NesMario/Proofs/StepCongExec.lean`: common raw-state accessor lemmas (`CongM.getRaw` and
  `getField`/`setField` cases), interrupt tail and stack/store helpers.
- `NesMario/Proofs/StepCongExecCases.lean`: all exact `NesMario.exec` opcode bodies, including
  arithmetic, flags, RMW, branches, jumps, stack operations, stores and interrupt instructions.
  The final theorem is `exec_cong`.
- `NesMario/Proofs/StepCongCpuTick.lean`: `interrupt_cong`, `cpuTick_cong`, the fuel-indexed
  `stepAux_cong`, and `step_cong`.

The CPU proofs deliberately use the exact model (`NesMario/Cpu.lean`), not the separate generated
CPU model.  `pureId`, `bindId`, and `mapId` are needed when reducing generated `StateT` helpers;
those lemmas come from the existing `Proofs/GenBus.lean` namespace.  The failed experiment that
mixed generated `Gen.readAbsX`/`fexec`/`Address` equations with exact `NesMario.exec` was removed.

## Fuel induction detail

The first attempted theorem asserted raw equality of `stepAux` from `n` and `Nes.clean n`; it was
false at the zero-fuel fault state and also had the wrong orientation after a CPU tick.  The final
statement is instead:

```lean
theorem stepAux_cong (pad : UInt8) (fuel : Nat) : ∀ n m : Nes,
    Nes.clean n = Nes.clean m →
      Nes.clean (stepAux pad fuel n) = Nes.clean (stepAux pad fuel m)
```

The induction handles out-of-fuel, `frameReady`, `frozen`, and recursive CPU-tick branches.  A
CPU tick may change `cyc`, so the invariant must be equality of cleaned states throughout the
induction.  `Nes.clean` preserves `frameReady` and `frozen`, which makes the branch conditions
align without expanding the complete NES record.

## Stage 1 API change

`NesMario/Proofs/Stage1.lean` now imports `StepCongCpuTick` and proves:

```lean
theorem step_clean_abs (pad : UInt8) (n : Nes) :
    abs (step pad (Nes.clean n)) = abs (step pad n)

theorem next_eq_abs_step (rom : ByteArray) (base n : Nes) (pad : UInt8)
    (hb : Nes.ofINes rom = .ok base)
    (hprg : n.prg = base.prg) (hchr : n.chr = base.chr)
    (hfrozen : n.frozen = base.frozen) (hfr : n.frameReady = base.frameReady) :
    GameState.next rom pad (abs n) = .ok (abs (step pad n))
```

`NesMario/Proofs/Reach.lean` correspondingly drops the `hcong` argument from
`next_correct_reachable` and `next_correct_of_boundary`.  This is a real proof discharge, not an
additional assumption renamed as a theorem.

## Verification

- `lake env lean NesMario/Proofs/StepCongCpuTick.lean` — pass (one pre-existing-style unused
  simp-argument warning in the final induction).
- `lake build NesMario` — pass, 170 jobs.
- `lake build` — pass, including `NesMario.All` and the other root targets.
- `#print axioms` for `step_cong`, `cpuTick_cong`, `next_eq_abs_step`, and
  `next_correct_reachable`: only the standard logical axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with no `sorryAx` and no `native_decide` introduced by this work.

## Follow-up: `pad1` is not a boundary invariant

While starting Stage 2, I found that the original `frameBoundary` required `n.pad1 = base.pad1`.
That is false after a nonzero controller byte: `Nes.step` starts with `{ n with pad1 := pad }`.
The field is already dead at entry because `step` overwrites it before any read.  The new
`concretize_abs_clean_romPad` lemma allows the ROM's `pad1` in the concretized state, and
`next_eq_abs_step` removes the `hpad1` premise by reducing the two step inputs after that
overwrite.  `frameBoundary` and the two `Reach` wrappers now omit `pad1`; the root build remains
green.  This is a correctness fix to the proposed Stage 2 invariant, not an extra assumption.

## What is still open

This closes the non-interference half of the bridge, not the entire optimality proof.  The next
bridge obligation is Stage 2: preservation of `frameBoundary` by `step` on the valid-ROM and
reachable execution domain, followed by the wall-clock/abstract-game-frame relationship and the
remaining route/physics assumptions.  A universal theorem for arbitrary ROMs would be false:
malformed code can fault/freeze, and a run that never raises `frameReady` can exhaust the
200,000-tick fuel.  The existing notes 82/83/107 are historical where they describe Stage 1 as
conditional; this note records the discharged API.

No controller input or reference movie was changed.  Scratch experiments under `scratch/` are
not part of the proof or the commit.
