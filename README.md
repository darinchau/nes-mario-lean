# nes-mario-lean

Lean 4 formalization, cycle-exact NES emulator model, and lower-bound verification for the *Super Mario Bros.* (NES, US ROM) `4:54.032` (`17,671`-frame) any% speedrun record.

## Headline Result

Built on Lean `v4.36.0` (see [`NesMario/Bounds/HeadlineExactV3.lean`](NesMario/Bounds/HeadlineExactV3.lean) and [`notes/163-exact-17671-v3-and-ace-barrier-synthesis.md`](notes/163-exact-17671-v3-and-ace-barrier-synthesis.md)):

- **Exact `17,671 / 17,671` lower bound (0-frame gap)** across all 8 worlds (`1-1`: 1,750, `1-2`: 2,035, `4-1`: 2,063, `4-2`: 1,889, `8-1`: 3,046, `8-2`: 2,143, `8-3`: 2,101, `8-4`: 2,644), matching HappyLee's `4:54.032` TAS (`happylee_4m54_032_official.fm2`). Every alternative ROM-legal route is bounded at `≥ 21,712` frames (`+4,041` margin).
- **Machine-level `17,671`-or-ACE dichotomy** (`usRom_17671_or_ace_dichotomy`, `usRom_objective_17671_or_ace_dichotomy`): any finishing input sequence on the US ROM either takes at least `17,671` frames (with the CPU program counter locked inside valid ROM instructions) or violates the non-ACE boundary (`NonAceRunV3`).
- **US-ROM ACE & Game-End Glitch barrier** ([`NesMario/Proofs/UsRomAceBarrier.lean`](NesMario/Proofs/UsRomAceBarrier.lean)): full 32 KiB PRG scan certifies `$DE15` (`HandleAxeMetatile`) as the sole legal writer of `OperMode = 2` (no Game-End Glitch without ACE) and classifies all `18 × 128 = 2,304` `JumpEngine` dispatch slots (`247` intended).
- **Unconditional frame termination** ([`NesMario/Proofs/FrameHaltsBound.lean`](NesMario/Proofs/FrameHaltsBound.lean)): proves every frame terminates in `≤ 29,782` CPU ticks on the `262 × 341` PPU grid, on a cycle-exact NES model that replays all `17,868` frames of the HappyLee TAS RAM-identically to `cynes`.

## Caveats & Remaining Assumptions

- **Conditional proof, not yet fully unconditional end-to-end**: `nonAce_axeEndOptimal_v3_17671` and `nonAce_tasObjective_v3_17671` depend on explicit machine-to-room hypotheses (`NonAceAssumptionsV3`, `7` remaining per-tick residual guards in [`GlobalResidualV3.lean`](NesMario/Proofs/GlobalResidualV3.lean), route/1P/2P bridges, and room-level trajectory hypotheses in [`DecompStripCert.lean`](NesMario/Endgame/DecompStripCert.lean)).
- **Known invariant mismatch**: `ram[0x01] = 0x40` occurs on `68` frames of the HappyLee trace during `GameEngineSubroutine = 0x08` (see [`notes/161`](notes/161-frame-halts-bound-and-residual-v3.md) and [`notes/163`](notes/163-exact-17671-v3-and-ace-barrier-synthesis.md)), so `GlobalSafeInv`'s pointer high-byte guard still needs tightening/adjustment.
- **Axioms**: `0` `sorry`, `0` custom axioms, `0` `ofReduceBool`/`trustCompiler`; transitive proofs of the flagship theorems use Lean's standard axioms plus named `native_decide` (`428`) and `bv_decide` (`9`) computational witnesses.

## Repository Layout

- [`NesMario/`](NesMario/) — cycle-exact NES CPU/PPU model, lower bounds (`Bounds/`), room certificates (`Endgame/`), machine/invariant proofs (`Proofs/`), static ROM/CFG tables (`Static/`), and fast/generated emulators (`Fast/`, `Gen/`).
- [`notes/`](notes/) — numbered research and experiment log (start at [`notes/README.md`](notes/README.md) or [`notes/163-exact-17671-v3-and-ace-barrier-synthesis.md`](notes/163-exact-17671-v3-and-ace-barrier-synthesis.md)).
- [`tools/`](tools/) — Python/Lean verification harnesses, emulator differential testers, and search scripts.

## Supplying the ROM Locally

The copyrighted *Super Mario Bros.* ROM binary is not distributed in this repository. To run the emulator or Python verification scripts (`nesmario`, `tools/*`, `tools/smb_rom_gen.py`), place your own legally obtained US/World (`JU`, iNES) copy at the repository root as `super-mario.nes` (ignored by Git):

- **Size**: `40,976` bytes
- **SHA-256**: `f61548fdf1670cffefcc4f0b7bdcdd9eaba0c226e3b74f8666071496988248de`
- **MD5**: `811b027eaf99c2def7b933c5208636de`

## Build & Verify

Requires Lean 4 matching [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.36.0`).

```bash
# Typecheck the V3 capstone module
lake build NesMario.Bounds.HeadlineExactV3

# Typecheck the entire library and all modules (via allgate)
lake build
```
