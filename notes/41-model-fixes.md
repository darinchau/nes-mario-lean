# 41 — R4: remaining Lean-vs-cynes mismatches (status: **fixed in R4b, see §8**)

Scope of R4: close the residual CPU/PPU differences left by T5 (`notes/37-ace-groundwork.md` §5):
`chaos51`/`wild14` ("semantic") and `chaos96`/`chaos150`/`wild0` ("NMI timing"), the `$2007`
first-read `$00` vs `$01`, and the dot-337/339 dummy nametable fetches.

**Result: no model fix was made.** The reported symptoms were re-examined and the original
classification turns out to rest on a misread cynes savestate. This note records the corrected
facts, two new localisation tools, and the exact reason the remaining divergence could not be
closed in this pass.

## 1. Correction: cynes savestate field offsets (note 37 §5 mislabels)

`CPU::stream_state` (``.cache/cynes/src/cpu.cpp``) writes `_program_counter` and
`_target_address` as **two bytes each**, so the byte offsets used by T5's `cynes_regs()` were
shifted. Correct layout of `nes.save()`:

| off | field |
|---|---|
| 0 | `_frozen` |
| 1 | `_register_a` |
| 2 | `_register_x` |
| 3 | `_register_y` |
| 4 | `_register_m` (ALU latch) |
| 5 | `_stack_pointer` |
| 6,7 | `_program_counter` (lo, hi) |
| 8,9 | `_target_address` (lo, hi) |
| 10 | `_status` |

T5 read offset 6 as "pc" and 8 as "status", which produced the note-37 table entries
"cynes `pc=$0084` … sp=`$7A`" (really `pc_lo`, not `pc`) and the claim "SP off by 2 / latch
`$B0` vs `$00`". Re-read with the correct offsets, the end-of-run CPU state of the failing ROMs
agrees between the engines far more than note 37 suggests. `tools/ace_dbg.py::cynes_regs` already used the
correct layout; the misreading is only in the prose table of note 37 §5 (and it is what the
"semantic vs NMI-timing" split was based on).

## 2. New tools (both in `tools/`, tested working)

### `tools/ace_ddmin.py` — delta-debug a failing corpus member
Rebuilds one named member of `ace_fuzz.py`'s corpus *including the exact pad stream it was fuzzed
with* (pads come from one RNG stream in corpus order), confirms the divergence, then greedily
NOP-fills code bytes while the Lean/cynes RAM difference survives.

```
python tools/ace_ddmin.py chaos51 --dry     # confirm + print cynes CPU state
python tools/ace_ddmin.py chaos51           # reduce (≈200 runs, ~5 min)
```
`chaos51` reduces from 200 random bytes to a 12-byte block (`a2 7a 4b 82 96 65 86 d6 d7 eb ca 60`)
and still diverges — i.e. the failure is *not* a property of any one opcode, it survives on a
program that degenerates into NOPs + `RTS` with a garbage stack (wild RAM execution).

### `tools/fuzz_seq.py` — instruction-level differential fuzzer (no cynes trace needed)
Each ROM contains many straight-line sequences; after **every** instruction the CPU dumps
`{A,X,Y,P,SP}` to RAM (`PHP PHA TXA PHA TYA PHA / TSX / LDA $0n,X / STA dst / PLA TAY PLA TAX PLA
PLP`, stack-balanced, so the dump is invisible to the program). The first differing snapshot byte
therefore names the guilty instruction exactly. Registers are re-seeded from a table before each
test (`LDA #a / LDX #x / LDY #y / LDA #p / PHA / PLP`), SP deliberately is not.

```
python tools/fuzz_seq.py --roms 10 --units 30 --steps 6 --seed 7     # 1800 snapshots/ROM
python tools/fuzz_seq.py --find 3                                    # print ROM 3's sequences
```
Baseline: seeds 7+0…3, 4 ROMs × 30 units × 6 steps = 720 instructions, **all snapshots identical**
(so single-instruction semantics over ram-only addressing modes are clean; the residual bugs need
control flow, interrupts or RAM execution).

### `tools/ace_trace.lean` — Lean-side per-instruction trace (scratch harness)
`lake env lean --run tools/ace_trace.lean ROM PADS FRAMES FROM_FRAME MAX_INSN` prints
`frame k pc op s sp a x y dot nmi` per instruction, plus an `END` line with the final state. This is
what makes the Lean side observable frame-internally; cynes has no equivalent (see §4).

## 3. Where the divergence actually starts: the *boot frame*, not frame 0

`Nes.boot` = power → `step 0` → reset (mirroring `tools/replay.py::boot`). The mandatory boot frame
executes the ROM once from the power-on state, and its leftover `A`/`P`/`SP` **survive the reset**
(`cynes CPU::reset` and our `NesMario.Nes.reset` both only do `p |= I`, `sp -= 3`). So a boot-frame
divergence is silently injected into frame 0 of every run.

Comparison at the end of the boot frame (`lake env lean --run`, correct savestate offsets):

| ROM | verdict (T5) | cynes pc / a / p / sp | Lean pc / a / p / sp | match |
|---|---|---|---|---|
| chaos51 | fail | `$087A` / `$E5` / `$89` / 123 | `$087A` / `$6D` / `$49` / 123 | pc, sp only |
| wild14 | fail | `$0324` / `$16` / `$01` / 197 | `$0324` / `$40` / `$01` / 141 | pc, p only |
| chaos96 | fail (NMI) | `$8100` / `$7E` / `$45` / 255 | same | **full** |
| chaos150 | fail (NMI) | `$8100` / `$00` / `$8D` / 250 | same | **full** |
| wild0 | fail (NMI) | `$0001` / `$00` / `$06` / 251 | same | **full** |
| chaos0 | pass | `$8100` / `$C6` / `$05` / 252 | same | **full** |
| chaos1 | pass | `$8100` / `$1D` / `$8D` / 251 | same | **full** |
| wild1 | pass | `$00EF` / `$E8` / `$85` / 255 | same | **full** |

Reproduce with `.cache/bootcmp.py`-style loop: `cynes.NES(rom); st=nes.save(); st[24]=0;
nes.load(st); nes.step(1); nes.save()` versus
`lake env lean --run tools/ace_trace.lean ROM PADS 1 9 0` (prints only `END`).

Conclusions:
- `chaos51` and `wild14` (the "semantic" pair) **already diverge inside the boot frame**, while
  executing wild RAM (both programs end in the BRK/`RTI` "snowball": RAM `$0000` is `BRK`, the IRQ
  handler is `INC $15 / RTI`, so the CPU cycles `BRK → $8120 → RTI → BRK` thousands of times per
  frame — `chaos51`'s boot frame runs 4639 instructions, 1504 of them `BRK`).
- `chaos96`, `chaos150`, `wild0` match *exactly* at the end of the boot frame and differ only later,
  so they remain a pure NMI-timing class as previously classified.
- `chaos51` differs in `A` and `P` (bit 6 `V`), `wild14` in `A` and `SP` (-0x28), with `pc` equal in
  both cases: consistent with a *pull* of a divergent stack byte (`PLA`/`PLP`/`RTI`) — i.e. the root
  cause is upstream, in what was pushed.

## 4. Why it stopped here: no cynes instruction trace is obtainable on this machine

cynes exposes only whole frames (`NES::step`, `nes.step()`, savestates at frame boundaries), so
frame-RAM diffs cannot localise the *first* divergent instruction of a wild-execution program (a
random stream has no addressable instruction boundaries to bisect over).

Options considered, with the blocker for each:

| approach | blocker |
|---|---|
| build cynes from source with a trace patch | **no C++ compiler on this machine** (`gcc`, `g++`, `cl`, `clang`, `cc` all absent; no MSVC install dirs). `pip download cynes --no-binary :all:` also needs a compiler. |
| bisect the boot frame by forcing a freeze | needs the instruction boundaries of a *wild* stream, which is exactly what is unknown; workable only for ROM-space programs |
| probe methodology (extend `ace_io_probe`/`ace_stack_probe`) | requires knowing which instruction to probe, which is what is missing |
| implement a Python 6502 that matches cynes bit-for-bit | large, itself error-prone; would need the same luck as reading the C++ |

**Recommended next step (no compiler needed):** a freeze-bisect tracer. cynes'
`NES::step()` returns immediately once `cpu.is_frozen()`, and a savestate then carries the full CPU
state; so patching the *k*-th instruction of a ROM-space program to a JAM
(`$02`/`$12`/`$22`/…) makes `nes.step()` stop after exactly *k* instructions. Binary search over *k*
(~log₂ N ≈ 15 runs for a 5000-instruction boot frame, ~0.2 s each) yields, for cynes, the exact
instruction index where `{pc,a,x,y,p,sp}` first differs from the Lean `ace_trace.lean` stream — i.e.
a true instruction-level differential trace without a cynes trace patch. For RAM-executed code the
bytes have to be patched at their *source* (the `LDA`/`STA` immediates that wrote them), which is the
only extra bookkeeping needed.

## 5. Items in R4's brief that were not even reproduced

> Answered in §8.4: both are explained by the mapper power-on fill (§8.1) and the frame-latch reset
> (§8.3), and are now covered by regression ROMs.

- **`$2007` first read `$00` vs `$01`, and the dot-337/339 dummy fetches.** Reading
  `PPU::read`/`PPU::tick` in `.cache/cynes/src/ppu.cpp` against `NesMario/Ppu.lean` line by line
  again showed no discrepancy for the `$2007` buffered-read path (`rdDelay = 6`, palette branch
  serving `pal` directly, VRAM branch serving `buf`); the `x == 337 || x == 339` fetches at line 261
  are `_nes.read_ppu(0x2000 | v)` and are **pure** for NROM (CHR ROM read, no side effect), so the
  missing read cannot change RAM — the observable difference would have to come through
  `_open_bus`, which our model also tracks. Neither symptom could be reproduced with the probes that
  exist, and `tools/fuzz_ppu.py` (the G4 harness that would decide it) was not written in this pass.
  Treat both as **unverified** — do not "fix" them from the note-37 text alone.

## 6. Gates

> Superseded by the §8.5 table; the rows below are the R4 state of the same gates.

| gate | status |
|---|---|
| G1 build (`lake build`, `lake build fasttool gateexact gatefast frametool smbtool`) | PASS (unchanged: this pass touched no `.lean` model file) |
| G2 full-TAS replay exact + fast | not re-run — no model change was made, so the previous 17,868-frame verification stands |
| G3 fuzz 200/200 + wild 20/20 + coverage 256 + JAM 12, new seed 99 | **FAIL** — 197/200 as reported by T5; root causes for 2 of the 5 documented in §3, not fixed |
| G4 targeted PPU tests (≥10 synthetic ROMs) | **not delivered** |
| G5 this note | done |

No gate was weakened; the model is unchanged, so no verification claim changes hands.

## 7. Files added by this pass

- `tools/ace_ddmin.py` — corpus-member delta debugger (see §2)
- `tools/fuzz_seq.py` — instruction-level snapshot differential fuzzer (see §2)
- `tools/ace_trace.lean` — Lean per-instruction trace harness, run with
  `lake env lean --run tools/ace_trace.lean ROM PADS FRAMES FROM MAX`
- this note

## 8. R4b: all three root causes found and fixed

The blockers of §4 are gone: g++ 15.2 (MinGW) is installed, so `tools/cynes_trace/` builds cynes
v0.1.2 (the wheel's tag) with a small additive patch and prints a per-instruction trace in the same
format as `tools/ace_trace.lean`.

Before any conclusion is drawn from the native build it must reproduce the wheel. It does, and the
gate is self-contained (it feeds the wheel's mapper power-on fill via `CYNES_FILL`):

```
export PATH="$HOME/scoop/apps/gcc/current/bin:$PATH"
sh tools/cynes_trace/build.sh
python tools/cynes_trace/verify_native.py --all      # 220/220 runs identical
```

Without the fill it is 217/220 — the three exceptions are exactly the fill-sensitive members of the
next section.

### 8.1 Root cause A — `$6000-$7FFF` is 8 KiB of PRG RAM, randomly filled at power-on

*Hypothesis.* `chaos51`/`wild14` diverge *during* the boot frame while executing wild RAM, i.e. on
data no one initialised; `$6000-$7FFF` was the only address range whose contents the model did not
take from cynes (`NesMario/Cpu.lean` returned open bus, with a comment asserting "cynes' NROM mapper
has no PRG-RAM").

*Method.* `tools/cynes_trace/trace.cpp` per-instruction trace vs `tools/ace_trace.lean`, diffed with
`tools/cynes_trace/diff_trace.py`; then read the cynes source that produced the trace.

*Observation.* In `chaos51` the first divergence is boot-frame instruction 352 — opcode `$FF`
(`ISC $0050,X`, unofficial) with `$51/$52 = $00/$79` and `X = $79`, so the effective address is
`$7979`, inside `$6000-$7FFF`. cynes returns the byte `Mapper::Mapper` put there and computes a
different `A`; the model returned open bus. `src/mapper.cpp`: `NROM` calls
`map_bank_cpu_ram(0x18, 0x8, 0x0, false)`, i.e. **8 writable PRG-RAM banks**, and `Mapper::Mapper`
fills its memory with random bytes:

```cpp
using random_bytes_engine = std::independent_bits_engine<std::default_random_engine, 8, uint32_t>;
std::generate(ram.get(), ram.get() + size, std::ref(random_bytes_engine{...}));
```

The values are 0/1 (the `W = 1` template argument), the engine is default-seeded so every process of
a given binary draws the *same* fill, and the same call also fills the 2 KiB of nametables:

```
python tools/cynes_trace/dump_fill.py        # writes .cache/cynes-fill/<member>.fill, groups
                                             # the corpus by distinct fill; the canonical one is
                                             # committed as tools/cynes_trace/fill/cynes-0.1.2-wheel.fill
```

A fresh `nes.save()` carries this image at offset `0x3E2`, length `0x2800` = 0x2000 PRG RAM + 0x800
PPU RAM; 1012 of the 2048 nametable bytes are 1, so the fill is observable through `$2007` too.

*Fix.* `NesMario/MapperFill.lean` (generated by `tools/gen_mapper_fill.py`, no `sorry`), a
`prgRam : ByteArray` field in `NesMario/Machine.lean` and `NesMario/Frame.lean::GameState`, read/write
in `NesMario/Cpu.lean`, and `vram := ntBoot` (the nametable half of the same fill). The fast model
(`NesMario/Fast/Model.lean`) got the identical three edits; it is hand-maintained, so
`tools/fast_gen.py` must **not** be re-run over it.

*Conclusion.* `$6000-$7FFF` was the whole of the "semantic" class; with it modelled, `chaos51`,
`wild14`, `chaos96` and `chaos150` are RAM-identical, and so is every wild-RAM member of the corpus
(20/20). `$4020-$5FFF` remains open bus (correctly unmapped in cynes' NROM).

### 8.2 Root cause B — the harness, not the model: `has_crashed` latches

*Hypothesis.* `wild0` was classified as "NMI timing", but both engines JAM during the boot frame.

*Observation.* cynes' `has_crashed` is a latch (`src/nes.cpp`: `if (!has_crashed) has_crashed =
_cpu.has_crashed();`) and the savestate stores the latched byte 0, so it stays true after `reset`. The
Lean side reported "frozen at the end of the run". Both models freeze during the boot frame and behave
identically afterwards; the mismatch was in the comparison.

*Fix.* `ace_fuzz.cynes_run` snapshots savestate byte 0 right after the boot step (`boot_crashed`) and
`nesmario cover` prints a `bootcrashed` line taken *between* `power` and `reset` (`Main.lean`) instead
of re-deriving it. All callers updated. No model change — this one was never a fidelity bug.

### 8.3 Root cause C — the frame latch was not cleared by `reset`

*Hypothesis.* The dot-337/339 dummy fetches were a red herring; what matters is cynes' odd-frame
*skip* of the pre-render line's dot 339, which depends on a latch that `PPU::reset` clears.

*Method.* `tools/ace_io_probe.py` (one `STA $2001` with a rotating mask per frame, i.e. rendering
toggling mid-frame) plus `diff_trace.py` on the same ROM.

*Observation.* The probe diverged at frame 5, and the trace diff showed a *one-dot* offset between the
engines (cynes line 3 dot 0 vs Lean line 2 dot 0 at the same cycle count) — a frame-boundary offset,
not a value bug. cynes' `PPU::reset` (`src/ppu.cpp:202-244`) clears `_latch_cycle`, and the boot frame
always toggles it once, so a model that keeps the power-on value has the skip one frame out of phase
for the rest of the run.

*Fix.* `reset` in `NesMario/Nes.lean` and `NesMario/Fast/Model.lean` clears `oddLatch`.

*Conclusion.* `ace_io_probe.py` is now identical for `STA $2001`; only the two documented, intentional
Lean faults remain (`$4014` DMA page-cross and `$4015` reads).

### 8.4 The two R4 "unverified" items, answered

* **`$2007` first read `$00` vs `$01`.** Not a `PPU::read` bug: the first buffered read returns the
  stale buffer (0 in both engines) and the *second* read returns the nametable byte, which was the
  thing that differed (Lean zeros vs cynes' fill). With `vram := ntBoot` the probe reads agree
  exactly: eight reads at `v = $2100` give `00 01 01 00 01 00 00 00`, i.e. the fill shifted by one
  buffer entry, and a `$5A` written at `$2000` reads back through the `$2800` mirror. Both are pinned
  by the `ppu_nt_read` regression ROM.
* **dot 337/339 dummy nametable fetches.** In cynes these are `_nes.read_ppu(0x2000 | v)`, which for
  NROM has no side effect at all (`Mapper::read_ppu` is a pure array read), so the fetch itself can
  never change RAM; the only observable was the *dot count*, and the count was wrong because of the
  latch (§8.3). No model change was needed beyond the `reset` fix.

### 8.5 Gates

| gate | command | status |
|---|---|---|
| G1 build | `lake build`, then `lake build nesmario frametool smbtool fasttool gateexact gatefast` | PASS; no `sorry` in `NesMario/`, `Main.lean` or `tools/` (the only grep hit is the prose sentence at `NesMario/Smb.lean:301`) |
| G2 | `python tools/difftest.py` | PASS — `17868 frames identical (Lean frame k == cynes frame k+0)`, 297 s |
| G2 (fast) | `python tools/fast_gate.py g2` | PASS — `17868 frames RAM-identical to cynes; 152.1s = 8.51 ms/frame` |
| G3 seed 1234 | `python tools/ace_fuzz.py --seed 1234` | PASS — 0 gate failures (200 ROMs), wild 20/20, 0 opcodes uncovered |
| G3 seed 99 | `python tools/ace_fuzz.py --seed 99` | PASS — same |
| G4 | `python tools/ace_regress.py` | PASS — 5 ROMs (`prg_ram_rw`, `prg_ram_fill`, `boot_jam`, `ppu_nt_read`, `ppu_latch`) + 2 fill spot checks |
| G4 negative control | `git revert --no-commit 5d7ed22`, rebuild, rerun | `prg_ram_rw` frame 0 (7 B), `prg_ram_fill` frame 0 (64 B), `ppu_nt_read` frame 0 (5 B: `$021 $022 $024 $028 $02A`) and `ppu_latch` frame 5 (1 B: `$1FE`) all FAIL; `boot_jam` PASS (it pins the §8.2 harness fix, a separate commit) |
| native == wheel | `python tools/cynes_trace/verify_native.py --all` | PASS — 220/220 |
| G5 | this note | done |

No gate was weakened: G2/G3 are the same comparisons as before, run against a model that is now
*more* faithful (`$6000-$7FFF` and the nametable fill are modelled instead of asserted unused).

### 8.6 Files added by R4b

- `tools/cynes_trace/build.sh`, `trace.cpp`, `cynes-trace.patch` — native, instrumented cynes
- `tools/cynes_trace/diff_trace.py`, `verify_native.py`, `dump_fill.py`,
  `fill/cynes-0.1.2-wheel.fill`
- `tools/gen_mapper_fill.py` → `NesMario/MapperFill.lean` (generated; regenerate only if the
  reference fill changes)
- `tools/ace_regress.py` — the five root-cause regression ROMs
- `tools/ace_trace.lean` extended with PPU dot/scanline, a RAM hash and the `boot` mode

### 8.7 The optional AccuracyCoin gate: attempted, blocked by design

<https://github.com/100thCoin/AccuracyCoin> (NROM, 147 hardware tests, results in RAM `$400-$4FF`)
looked like a cheap extra fidelity gate. Two blockers, both *deliberate* model decisions rather than
fidelity bugs:

1. `AccuracyCoin.nes` has iNES `flags6 = $00` (horizontal mirroring) and the model refuses it:
   `NesMario/Machine.lean:145` (`Fast/Model.lean:159`) throws
   `iNES: only NROM-256 / vertical mirroring supported`. Patching `flags6` to `$01` makes both engines
   load it (cynes parses the same header, so the comparison stays fair), and that is what the attempt
   below did — but the model is single-mirroring by design.
2. The model is fail-stop: `Nes.setFault` sets `frozen := true`, and `nesmario` exits 2 on the first
   fault. AccuracyCoin writes `$4015` bit 4 early, so the run dies at frame 12 with
   `frame 12: fault DMC enabled (not modelled)`; the later APU tests would trip
   `read $4015 (APU status not modelled)` as well. Making it run means modelling the APU frame
   counter, DMC (including its cycle stealing) and `$4015` reads — none of which SMB touches, which is
   exactly why they were excluded.

So the AccuracyCoin gate is **not** claimed; what would be needed is horizontal-mirroring support plus
APU/DMC modelling, or an AccuracyCoin build with the APU suites removed. The blocker reproduces in a
handful of lines: patch `flags6` to `$01`, run 600 frames with Start held for the first three
(`0x08`) through `ace_fuzz.lean_run`; it prints `frame 12: fault DMC enabled (not modelled)` and
returns no RAM.

### 8.8 What is still not modelled, and why that is safe

`$4015` reads and `$4014` DMA crossing a page boundary (both raise a documented Lean fault and are
reported by `tools/ace_io_probe.py`), the APU frame counter/IRQ (SMB never clears `I`), DMC, and
`$4020-$5FFF` (unmapped in cynes' NROM, so open bus is exact). The PRG-RAM fill is *this wheel's*
fill: a different cynes build draws a different one, so `NesMario/MapperFill.lean` pins "the binary we
test against" — that is the right thing to pin, and `tools/gen_mapper_fill.py` regenerates it.
