# 39 — Generated per-opcode straight-line model (`NesMario/Gen`)

Status: implemented, gated (G1/G2/G3 pass, **G4 fails at 5.17x**, stretch "within 2x of cynes"
passes). Owner: R2. Files: `NesMario/Gen/{Basic,Exec,Ops,Run,Micro}.lean`, `tools/gen_ops.py`,
`tools/Gen.lean` (exe `gentool`), `tools/fuzz_gen.py`, `tools/bench_gen.sh`.

## What this is

A second, *generated* implementation of the cynes-exact machine, built for speed:

* `NesMario/Gen/Basic.lean` — the hot state `St` (mirrors `Nes`, plus skip machinery), bus
  (`rdA`/`wrA`/`rdNoDma`/`wrNoDma`/`rdSlow`/`wrSlow`), PPU dot engine (`dotFull`, `adv1/2/3`,
  `cyc3`, `poll`), register access (`regRead`/`regWrite`, `mat`), OAM DMA (`dmaRun`).
* `NesMario/Gen/Exec.lean` — `Mn` enum + one `e_<MNEMONIC>` per operation (the `exec` bodies of
  `NesMario/Cpu.lean`, unchanged semantics).
* `NesMario/Gen/Ops.lean` — **generated** (2,752 lines): one `op_XX : St → St` per opcode byte with
  that opcode's exact bus-access sequence emitted straight-line, a 256-way `dispatch`, and
  `cpuTick` (fetch → dispatch → interrupt). Regenerate with `python tools/gen_ops.py`;
  `python tools/gen_ops.py --check` fails if the committed copy is stale.
* `NesMario/Gen/Run.lean` — `power`/`reset`/`step`/`dummyRead` (same recipe as `NesNario/Nes.lean`
  — i.e. `NesMario/Nes.lean`), `absG`/`concretizeG` (frame-boundary snapshots, T1 `GameState`).
* `NesMario/Gen/Micro.lean` — benchmark probes (not used by the model).

`step pad st` is a drop-in for `NesMario.step pad nes`, so every downstream tool works unchanged.

### Why a generator

The exact model interprets a `Array (Mn × Mode)` decode table inside a `StateM` monad: a dispatch
loop, monadic binds, and one generic `addr` routine per access. The generated model instead has,
per opcode, the *literal* sequence of bus accesses (cynes' `addr_*` order, including dummy reads,
dummy writes and page-crossing extra reads) inlined into one function, and the addressing modes
are the only shared code (`fch`, `rdA`, `wrA` plus the effective-address arithmetic).

## PPU shortcut (reused from T2, note 34) and its preconditions

`step` runs instructions until dot (241,1). Per dot the exact model does background fetch,
sprite evaluation, blending, scroll increments; the generated model only does it when it can
matter, and `fault`s (or falls back) otherwise:

1. **Line classification.** At a line start the sprite Y ranks are scanned once
   (`computeHzn`) to get `hznNext` = the next line on which the sprite eval walk does anything.
   A rendered visible line with `hznNext > dy` (no sprite *starts* on it) and ≤ 7 sprites in
   range (`spr8`, so the secondary-OAM scan cannot start and `overflow` cannot be raised) is
   *skipped*: its 341 dots are never simulated.
2. **Sprite 0.** A line is only skipped when sprite 0 is out of range on it *and* was out of range
   on the previous line (`pz`). Then `zeroShould`/`zeroLine` are `false` for the whole line, so
   `blend` cannot set `zeroHit` — the only observable effect of the skipped work. (Missing this
   was bug #1 of the port: the sprite-0 hit *is* observable through `$2002` bit 6.)
3. **`v` (scroll latch).** During a skipped span `v` is not advanced dot by dot; at the line end
   it is recomputed analytically (`vAt`, a replay of the PPU `v` machine over the line from the
   values at line start, including the dot-256 increment and the dot-257/dot-339 x-copies). Any
   register access that can observe `v` first materialises the span at the current dot (`mat`).
4. **`oamPtr`** advances during the eval walk even when nothing is in range. On `dy ≥ 240`, with
   rendering off, or at `dx ≤ 65` it is tracked exactly; in the one remaining case (a
   materialisation on a skip line with `dx > 65` and rendering on) the model sets `oamStale` and
   any later `$2004` access **faults** instead of guessing.
5. **Idle lines** (`240`, `242 … 260`) are skipped only while `wrDelay == 0 && rdDelay == 0`
   (`idleOK`): the `$2007` read/write delays are decremented by the dot sequence, so a pending
   delay forbids skipping. Lines `241` and `261` are never skipped (vblank/NMI edge, and the
   pre-render `nmiLine` falling edge).
6. **Fallback.** Every shortcut is guarded by an `if`; the `else` is the exact code path
   (`dotFull`), so no approximation can leak: outside its precondition the model behaves exactly
   like `NesMario/Nes.lean`. Unmodelled hardware (IRQ, DMC, `$4015` reads, JAM) freezes with
   `fault` exactly like the exact model.

### Fused fast path

`quiet s := s.skip && s.dx + 3 <= 339 && !s.nmiShould`. Under `quiet`, `poll` is the identity and
the three dots of a bus cycle are inert, so `cyc3`, `fch`, `rdA` and `wrA` are a *single* fused
state update (`apuLatch, cyc, dx=[+3], rm/openBus/ram, nmiEdge := nmiLine, nmiDelay := false,
nmiShould := !nmiEdge && nmiLine`). Everything else (PPU-register accesses, DMA, line ends, NMI
edges) goes to an `@[noinline]` slow path. This is the single biggest win: **1.8x → 5.2x**.

Correctness subtleties found on the way (all verified, see the gate numbers): the fused path must
still run `poll` (dropping it entirely broke NMI delivery at frame 5); the skip precondition must
include "sprite 0 not in range on the *previous* line"; and the `$2007` delay must block
vblank-line skipping.

## Generator usage

```bash
python tools/gen_ops.py             # rewrite NesMario/Gen/Ops.lean from NesMario/Cpu.lean's opTable
python tools/gen_ops.py --check     # assert the committed generated file is current
lake build gentool                  # build the exe
```

The generator only reads `opTable` (256 `(Mn, Mode)` pairs) from `NesMario/Cpu.lean`; the code
templates for the 24 addressing modes live in `tools/gen_ops.py` (`body()`), and the exec bodies
live in `NesMario/Gen/Exec.lean` (hand-written, so a fix there needs no regeneration). If the
PPU/CPU owners land fixes in `NesMario/{Machine,Ppu,Cpu,Nes}.lean`, the generated model does **not**
inherit them automatically: the corresponding edit has to be mirrored in `Gen/Basic.lean` (bus/PPU)
or `Gen/Exec.lean` (ALU/exec) and the gates below re-run. `gentool instr` (below) makes such a
divergence show up within one instruction.

## `gentool` subcommands

```bash
gentool replay ROM PADS OUT [CYCFILE]      # 2 KiB RAM per frame (+ u64 cumulative cycles)
gentool check  ROM PADS [N]                # in-process lockstep vs the exact model: RAM + cycles
gentool instr  ROM PADS N                  # instruction-level lockstep (all CPU/PPU latches)
gentool fuzz   ROM PADS START N            # one snapshot, N frames of lockstep
gentool fuzzmulti ROM TASPADS FUZZPADS STARTS N   # 30-case fuzz driver (see G3)
gentool exactcycles ROM PADS OUT           # cycle dumps from the exact model
gentool bench                              # primitive micro-benchmarks
```

## Gates

| Gate | Result | Command |
|---|---|---|
| G1 build, no `sorry` | **PASS** | `lake build gentool`; `grep -rn "sorry\|axiom" NesMario/Gen/*.lean tools/Gen.lean` (empty); `python tools/gen_ops.py --check` → `up to date` |
| G2 full TAS RAM vs cynes, OFFSET 0 | **PASS** | `gentool replay super-mario.nes .cache/pads.bin .cache/gen_ram.bin` then compare with `.cache/cynes_ram_17868.npy`: `frames=17868 mismatched=0` |
| G2 per-frame cycles vs exact model (17,868 frames) | **PASS** | `gentool check super-mario.nes .cache/pads.bin` → `OK: 17868 frames identical (RAM + cycles = 532143058) in 522037 ms` |
| G3 30 x 300 frames fuzz vs exact (RAM + cycles, every frame) | **PASS** | `gentool fuzzmulti super-mario.nes .cache/pads.bin .cache/fuzz_pads.bin "$(cat .cache/fuzz_starts.txt)" 300` → `30/30 cases identical` |
| G3 ≥5 runs vs cynes | **PASS** | `python tools/fuzz_gen.py 5` → `5/5 cynes comparisons identical` |
| G4 ≥10x vs exact model | **FAIL (5.17x)** | `tools/bench_gen.sh` / interleaved min-of-5 below |
| G4 stretch: within 2x of cynes | **PASS (1.17x)** | same |

G3 details: snapshots are taken at TAS frames `0,60,195,300,400,700,1000,1500,2000,2600,3200,4000,
4600,5200,5800,6400,7000,7600,8200,8800,9400,10000,10600,11200,12000,13000,14000,15000,16000,
16800` (all worlds), then 300 frames of mixed realistic/random input (`.cache/fuzz_pads.bin` from `python tools/gen_fuzz_pads.py`, holds of 1-30 frames of e.g. `$00,$01,$41,$81,$02,$03,$43,$83,$40,$80,$10,$11,$91,$C1` or uniform
random bytes; `.cache/fuzz_starts.txt`). The cynes runs replay the whole TAS prefix + the 300
random frames from power-on (no savestate) and compare all 2 KiB after every frame.

## Speed (G4) — interleaved min-of-5, 2200 TAS frames, same build (`lake build`, default profile)

| Model | min wall | ms/frame | ns/bus-cycle | vs exact | vs cynes |
|---|---|---|---|---|---|
| exact `NesMario.Nes.step` (`nesmario`) | 29,971 ms | 13.623 | 457.3 | 1.00x | 6.0x slower |
| T2 fast model (`fasttool`) | 13,077 ms | 5.944 | 199.5 | 2.29x | 2.6x slower |
| **generated (`gentool`)** | **5,800 ms** | **2.636** | **88.5** | **5.17x** | 1.17x slower |
| cynes (CPython binding, same pads) | 4,974 ms | 2.261 | 75.9 | 6.0x | 1.00x |

(Absolute times on this machine swing by 2x with load from the other agents; the interleaved
min-of-N protocol is the only stable comparison. Raw trial sets: exact
`[29971, 31734, 32070, 49130, 61528]`, t2fast `[13077, 13389, 13854, 21161, 23329]`, gen
`[5800, 6805, 6999, 7173, 11308]` ms.)

### Profile: why 10x was not reached

Per TAS frame (pads2200, counters in `St`): **9,639 instructions**, **29,780 bus cycles**,
262 scanlines of which **245.7 skipped**, 16.4 exact (14 sprite-start lines + lines 241/261),
18 materialisations, 11,197 `dotFull` calls (so the dots are *not* the bottleneck: ~4.5k dots on
exact lines + ~5.6k on materialised line tails ≈ 0.2 ms/frame). At 2.636 ms/frame and 9,639
instructions the model spends **~270 ns per instruction / ~88 ns per bus cycle** — an order of
magnitude above what the operations themselves cost:

| probe (`gentool bench`, ns/op) | result |
|---|---|
| one-field `{s with dx := …}` on the real 99-field `St`, chain of k updates with dead values | 2.5 (k=16) / 10.6 (k=1) |
| hand-written fused `{s with apuLatch, cyc}` (no branches) | 3.0 |
| branchless fused 3-dot advance (`adv3Pure`) | 21.6 |
| real `cyc3` (one `quiet` branch + slow-path call) | 70.3 |

Interpretation: `St` is a 99-field heap object (8 `ByteArray`s + `Option String`, so it is
boxed). When the compiler can prove the old value dead it reuses the constructor (2.5 ns), but as
soon as a *branch* keeps both states reachable (`if quiet then fused else slow s`) or a value is
loop-carried across an `if`-join, it must allocate and copy ~800 bytes with 9 pointer RC
adjustments — ~10-70 ns per state update, and there are 1-3 such updates per bus cycle.

So the remaining 5-10x is in the *state representation*, not in the code shape:

1. **Split the memories out of `St`** (`ram, oam, vram, pal, prg, chr, fgData, fgSh, fault` into a
   single `Mem` pointer field, or pass `Mem` as an extra argument): `St` then has zero pointer
   fields, so `lean_alloc_ctor` uses the scalar fast path and copies get ~3-5x cheaper.
2. **Remove the if-join from the hot path**: decide "skip until dot D / line end" once per line
   and let the hot path be straight-line (e.g. `dx += 3` unconditionally with a `dx > 339`
   normalization done by a separate, rarer call), so reset/reuse applies to every update.
3. Only then consider `@[extern]`-backed mutable C state (that is what cynes is, and it is 1.17x
   away from the current model — the remaining gap is exactly the boxing/copying).

Ablation evidence (2200 frames, rebuilt variant vs the shipped one, load-noisy single runs):
forcing `skip := false` on every line (i.e. simulating all 341 dots of all 262 lines, no PPU
shortcut at all) takes **35.5 s instead of 5.8 s = 6.1x** — the line-skipping machinery is
load-bearing, and without it the generated code is only ~1x the exact model + the fused bus
cycles. The bus-cycle fusion is the other half: the same generated code with the pre-R2 branching
`cyc3`/`rdA`/`fch` (and no `@[noinline]` cold path) measured 5.45 s vs 9.93 s for the exact model
in the same window = 1.8x, i.e. fusion alone bought 1.8x -> 5.2x.

## Bugs found while making the generated model exact (fixed here, worth knowing elsewhere)

1. Sprite-0: a skipped line must have sprite 0 out of range on it **and** on the previous line
   (`zeroShould` carries over), otherwise `$2002` bit 6 diverges.
2. A pending `$2007` write/read delay forbids skipping any line (`idleOK`): the delay is
   decremented by the dots.
3. `v` must be replayed *with the correct per-dot order* (`vAt`): increment at 256, x-copy at 257
   and at 339 (`if rend && 0xodd`), and the `dv` latch applied at the line end — an off-by-one in
   the ordering only shows up after a `$2006`/`$2005` pair, i.e. at every scroll split.
4. `oamPtr` is not worth guessing: any mid-line materialisation with rendering on and `dx > 65`
   makes the value unverifiable, so `$2004` then faults (`oamStale`) rather than silently
   diverging. In the whole 17,868-frame TAS and all fuzz runs this never triggers.
5. The fused bus cycle must contain the `poll` state update; skipping `poll` entirely broke NMI
   delivery (frame 5).

## Reproducing

```bash
source scripts/lean4-env.sh            # (only needed for the lean4 skill helpers)
lake build gentool nesmario fasttool
python tools/gen_ops.py --check
./.lake/build/bin/gentool.exe check super-mario.nes .cache/pads.bin          # G2 cycle identity
./.lake/build/bin/gentool.exe fuzzmulti super-mario.nes .cache/pads.bin \
    .cache/fuzz_pads.bin "$(cat .cache/fuzz_starts.txt)" 300                 # G3 (Lean side)
PYTHONUTF8=1 python tools/fuzz_gen.py 5                                      # G3 (cynes side)
python tools/gen_fuzz_pads.py                                               # G3 inputs
tools/bench_gen.sh .cache/pads2200.bin 3                                     # G4
```

## Open problems

* G4 at 5.17x, not 10x — the fix is the state representation (see Profile above), not more
  code-shape work. A `Mem`-split refactor touches every field access in `Gen/{Basic,Exec}.lean`
  (~200 sites) but is mechanical, and `gentool check`/`fuzzmulti` catch any slip immediately.
* The generated model must be kept in sync manually with fixes landing in
  `NesMario/{Machine,Ppu,Cpu,Nes}.lean` (by design: this directory is owned by R2).
* The sprite-start lines (14/frame) still simulate all 341 dots; an analytic sprite-0 hit time
  (T2's `zeroTime` idea) could remove ~0.2 ms/frame more.

## S4 update: R4b model sync + the Part B proofs (2026)

**Part A (sync) — all gates green.** The generated model now shares the exact model's `Machine`
structure and `zeroRam`/`boot` behaviour via the same definitions (`NesMario/MapperFill.lean`'s
random PRG-RAM fill at `$6000-$7FFF`, random nametable fill, reset clearing the PPU odd-frame
latch), so `gentool check super-mario.nes .cache/pads.bin` reports **17868 frames identical (RAM +
cycles = 532,143,058)** — the frame-33 divergence noted above is gone. Re-verified on the final
file state:

```
lake build                                    # Build completed successfully (23 jobs)
python tools/gen_ops.py --check               # up to date
gentool check super-mario.nes .cache/pads.bin # OK: 17868 frames identical (RAM + cycles)
gentool replay ... vs .cache/cynes_ram_17868.npy  # identical
gentool fuzzmulti ... 300                     # 30/30 cases identical
python tools/fuzz_gen.py 5                    # 5/5 cynes comparisons identical
PYTHONUTF8=1 python tools/ace_fuzz.py --model gen --seed 1234 --roms 200
    # 199/200 gate ROMs identical, 20/20 wild identical, 256/256 opcodes covered;
    # the single failure `chaos99` is a frozen/fault-path divergence at frame 2 (open, see note 46 §4)
```

**Part B (proofs).** New files: `NesMario/Proofs/GenProj.lean` (generated by `tools/gen_proj.py`:
the 80-field relation `Rel` between `Gen.St` and `Nes` + its projection lemmas),
`NesMario/Proofs/GenBus.lean` (the `StateM`-over-`Id` reduction lemmas, the fused-cycle lemma
`cyc3_quiet`, and `structure BusAssumptions` for the bus obligations),
`NesMario/Proofs/GenExec.lean` (generated by `tools/gen_exec_proofs.py`: 45 *unconditional* +
4 *conditional* per-mnemonic execution lemmas), `NesMario/Proofs/GenAxioms.lean` (axiom audit).
Full report: `notes/50-gen-equivalence.md`. No `sorry`, no new `axiom`; `#print axioms` is
`[propext, Classical.choice, Quot.sound]` only.
