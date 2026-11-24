# 41 — R4: remaining Lean-vs-cynes mismatches (status: NOT fixed, localisation improved)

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
