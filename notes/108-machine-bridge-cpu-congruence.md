# 108 — Machine bridge: CPU congruence infrastructure and PPU registers

## Goal

The immediate machine-to-frame bridge dependency is `CongF (step pad)` in
`NesMario/Proofs/Reach.lean`.  The existing PPU proof cannot be lifted directly: its `Junky`
relation preserves `cyc` and `fault`, whereas every CPU bus access runs `apuTick` and increments
`cyc`.  The CPU proof therefore uses clean-state congruence (`CongF`, `CongG`, and the new state
monad relation `CongM`).

## Landed in `NesMario/Proofs/StepCongCpu.lean`

- `CongM`: equal returned values and equal `Nes.clean` states when replayed from `n` and
  `Nes.clean n`.
- `CongM.pure`, `.bind`, `.modify`, `.modifyGet`, and `.getProj` for compositional monadic proofs.
- `CongF.ofJunky` and `CongG.ofJunky`: erase junk afterwards, so existing PPU `Junky`/`JunkyG`
  results can be reused for the weaker CPU requirement.
- `CongF.id`, `CongF.comp` (from `Cong.lean`), `poll_cong`, `apuTick_cong`, `tick_cong`, and
  `ppu3pre_cong`.
- `vwrite_j` / `vwrite_cong`.
- Complete `regWrite_j` / `regWrite_cong` and `regRead_j` / `regRead_cong`.

The register-7 proofs use named, behavior-identical proof helpers (`regWrite7First`,
`regWrite7Second`, `regWrite7Body`, `regRead7First`, and `regRead7State`).  This avoids large
record simplification and uses `incX_j`, `incY_j`, and `vwrite_j` compositionally.  The standalone
`nmiLine_aux` proves the register-0 NMI-line Boolean identity without destructing an entire `Nes`
record.

`NesMario.lean` now imports the new module.  No emulator/model behavior was changed.

## Verification

- `lake env lean NesMario/Proofs/StepCongCpu.lean` passes with no output.
- The full `lake build` built `NesMario.Proofs.StepCongCpu`, the root `NesMario` library, and the
  executable successfully.  The complete target exceeded command timeouts (the second run reached
  233/243) while continuing older expensive modules; no error was reported in either log.

## Proof-engineering constraints discovered

- Do not use `simp_all [Nes.clean]` on the whole PPU register functions: it produces enormous record
  goals and can time out.
- The known dependent-`ite` issue is real here.  Split control flow first and use projection lemmas;
  mismatched `Decidable` instances otherwise produce type-incorrect simplification.
- For the named `regRead_j` declaration, `change`/`simpa` did not align the original register-7
  branch with its helper despite a standalone `rfl` equality.  A `calc` with a `rfl` identification,
  plus changing the outer `rdDelay` split hypothesis through `Nes.setJunk`, works.

## Bus and DMA increment (same working round)

Also landed and directly compiled:

- `readCpu_cong`, `writeCpu_cong`;
- `CongG.compValue`, `CongF.compValue`, and `CongG.comp` for dependent read/state/continuation
  composition;
- `rawRead_cong`, `rawWrite_cong`, `rawDummy_cong`;
- `dmaLoop_cong` by induction on the explicit 256-iteration fuel, and `dma_cong` through the
  proof-only alignment helpers `dmaPre0`, `dmaPre1`, and `dmaPre`.

The composition lemmas deliberately allow different but clean-equivalent state continuations
(`g` and `g'`); this handles both the value returned by a bus read and the following state update
without requiring the continuation to preserve the PPU dot state.

## Next dependencies

1. Lift `busRead`, `dummyRead`, `rd`, `wr`, `fetch`, and the addressing/execution monad.
2. Assemble `CongF cpuTick`, then `CongF (step pad)`; this immediately discharges the
   `hc : CongF (step pad)` premise in `Step1_step1v`.
3. Connect the resulting exact-machine relation to `frameBoundary` and stage 2.
