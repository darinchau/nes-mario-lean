# Lean executable model of NES SMB (Phase 1, steps 1+2)

**Status: the whole HappyLee 4:54.032 movie (17,868 frames) replays with RAM identical to cynes
on every frame, lag frames included, with a 1:1 frame mapping (Lean `step` k == cynes `step` k).**

## Files
| file | content |
|---|---|
| `NesMario/Machine.lean` | flat `Nes` structure: CPU regs, 2K RAM, PRG/CHR, PPU (dot counters, scroll v/t/x/w, VRAM 2K, palette, OAM, bg/fg shifters, sprite-0 pipeline), APU parity latch + OAM DMA, controller shifters, `fault` |
| `NesMario/Ppu.lean` | dot-accurate port of cynes `PPU::tick`, register reads/writes, sprite evaluation/fetch, `blend` (sprite-0 hit only; no pixels) |
| `NesMario/Cpu.lean` | bus (`rawRead`/`rawWrite`: APU tick, 2 PPU dots, access, 1 dot, NMI poll), OAM DMA, all addressing modes with cynes' dummy reads, official 6502 instructions, NMI sequence |
| `NesMario/Nes.lean` | `power`, `reset`, `step pad` (run until dot (241,1)), `boot` = power; step 0; reset |
| `Main.lean` | `nesmario replay ROM PADS OUT` |
| `tools/difftest.py` | diffs Lean vs cynes RAM per frame (`OFFSET = 0`) |

Semantics reference: [31-cynes-timing-semantics.md](31-cynes-timing-semantics.md).

## Things that are *not* modelled; they raise `fault` (which freezes the machine)
Unofficial opcodes, CLI / PLP / RTI clearing I (IRQs), DMC enable, $4015 reads, PRG-RAM reads,
APU audio. SMB never triggers these on the TAS route. The ACE route would need unofficial opcodes
and open-bus execution, so those must be added before exploring it.

## Performance
Compiled `lake build` binary: 17,868 frames in 464 s (≈26 ms/frame, ≈532M CPU cycles).
That is ~1000× too slow for broad search, but fine as a reference. Speed-ups for search:
1. Fast mode: skip PPU dots except near vblank/sprite-0 (event-driven PPU), with the cycle-exact
   model kept as the spec and a Lean-proved or diff-tested equivalence.
2. Use cynes for brute-force search; use Lean for specs and proofs.

## Next (Phase 1 step 3+)
* Abstract "game-logic frame" layer: prove (or diff-test) that the RAM after `step` depends only
  on RAM + pad, for non-lag frames, i.e. derive a frame-level transition function `T : Ram → Pad → Ram`.
* Lag-frame predicate as a function of RAM.
* State predicates (player x/subpixel, level, timer) and the objective function.
