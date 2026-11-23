# 34 — Fast Lean model (T2): analytic visible-line skip, verified against the cycle-exact model

**Result up front (gates in §6):** the fast model (`NesMario/Fast/Model.lean`, exe `fasttool`) is
**RAM-identical to cynes on all 17,868 TAS frames** and **RAM- and cycle-identical to the
cycle-exact Lean model on 30 × 300 fuzz frames**. It is **2.4× faster** (23.0 → 9.6 ms/frame), not
20×. The 20× gate is **not met**; §7 gives the measured reason and the size of the work it would take.

Files: `NesMario/Fast/Model.lean` (fast model — a copy of `NesMario/{Machine,Ppu,Cpu,Nes}.lean` produced by
`tools/fast_gen.py`, then optimised in place; **do not re-run the generator**, it would discard the
optimisations), `tools/Fast.lean` (exe `fasttool`: `replay`, `bench`),
`Tools/Gate.lean` + `Tools/ExactGate.lean` + `Tools/FastGate.lean` (G3 fuzz driver over both models),
`tools/fast_gate.py` (G2/G3 orchestration), `tools/fast_bench.py` (G4), `tools/fast_ablate.py` (ablations).

---

## 1. Measurement discipline (two traps that cost time here)

1. **Never compare ms/frame across PPU ablations.** Anything that changes PPU timing changes the
   number of CPU cycles executed per frame (e.g. 2 dots/cycle instead of 3 → 44,689 vs 29,793
   cycles/frame), so ms/frame is not comparable. The invariant is **ns per executed CPU cycle**
   (`total_seconds / cycles_executed`; the fast/cycle-dump replay prints `cycles`).
2. **A "PPU tick" micro-benchmark must not accumulate `dy`.** A loop that keeps calling `tick`
   walks `dy` out of the visible region and then measures only the cheap vblank/blank path — my
   first tick benchmark read 200 ns/op because of this; the honest per-dot figure (state re-seeded
   each frame, dots sampled over all 262 lines) is **58.8 ns/dot**.
3. This machine runs 4 parallel agent worktrees; wall-clock varies by ±45% over minutes
   (`fasttool replay` of the same 17,868 frames measured 177.8 s, 195.0 s and 266.0 s in one hour).
   All A/B numbers below are **interleaved and min-of-N**, and I only report ratios measured that way.

## 2. Where the time went (profile of the cycle-exact model)

Ablations of the exact model on the 2000-frame TAS prefix (`tools/fast_ablate.py`), reported as
ns per CPU cycle:

| variant | ns/cycle | Δ |
|---|---|---|
| base (`NesMario`, unmodified) | 668 | — |
| background pipeline removed (`loadBg`) | 443 | −34% |
| foreground pipeline removed (`evalFg`/`updFg`/`clearFg`/`loadFg`/`blend`) | 449 | −33% |
| whole visible-line pipeline removed (`skel`) | 449 | −33% |
| direct `StateM` values instead of `modify`/`modifyGet` lambdas | 651 | −2.5% |
| 2 PPU dots per bus access | n/a (changes cycles ⇒ incomparable) | — |

So **the entire per-dot pixel/eval pipeline was one third of the exact model**, and removing it
alone would cap the speed-up at ~1.5×. Struct-update micro-benchmarks (exe `fasttool bench`):

| primitive | ns/op |
|---|---|
| empty loop iteration | 1.49 |
| `{ n with f := v }` through a non-inlined function on the 100-field `Nes` | 3.85 |
| the same, inlined | 2.52 |
| 32 in-place updates on `Nes` | 5.4 total (≈0.17 each) |
| one `Ppu.tick` (dots sampled over a whole frame) | 58.8 |
| one bus access, RAM read (`busRead`) | 231 |
| one bus access, no register work (`rawDummy`) | 203 |
| one complete 6502 instruction (`cpuTick`, 3.1 cycles avg) | 903 |

Two conclusions that shaped the design:

* **Lean's reset/reuse is already doing its job** (0.17 ns per in-place field update), so the
  "big structure is copied" hypothesis is *false* here; splitting the state would not have paid.
  32 in-place updates/iteration cost 5.4 ns — struct size is not the problem.
* The cost is **per-CPU-cycle**, not per-pixel: 231 ns for one bus access × 29,793 accesses/frame
  ≈ 6.9 ms/frame, plus ~190 ns of decode/execute per instruction over its own bus cycles.

## 3. Design of the fast model

### 3.1 What the CPU can observe (the observable set)

SMB never reads the PPU's pixel output; it only sees

* `$2002`: `vblank`, `sprite0Hit`, `spriteOverflow`,
* `$2007`: the VRAM latch/read-buffer, i.e. `v` (and the increment),
* `$2004`: `oamPtr`-addressed OAM byte (also used by OAM DMA),
* `$2005`/`$2006`: writes set `w`/`t`/`v` with the `wrDelay` deferral,
* the NMI line, the odd-frame skip, and the frame boundary (`vblank` at (241,1)).

Everything else in `tick` — shifters, palette latches, `bd*`/`bs*`, `fgData` — is scratch that
only `blend` reads, and `blend`'s only machine-visible output is `sprite0Hit`.

### 3.2 The skip: `Ppu.lineSetup` (called at every `dx > 339` wrap)

A visible line `dy < 240` is **skipped** (`fastLine := true`, `fastV := v`, `oamPtr := 0`) iff

```
fastOK && dy < 240 && rend && !prevZero && !sprite0InRange(dy) && fgRdDelay == 0
        && spritesInRange n < 9
```

* `sprite0InRange(dy) = false` and **`prevZero = false`** (sprite 0 was not in range on line
  `dy-1` either): this line's `zeroLine = zeroShould(prev line) = false`, so `blend` cannot set
  `sprite0Hit` on this line even though `fgSh`/`fgPos` are stale.
* `spritesInRange < 9`: the secondary-OAM scan cannot raise `overflow` (`$2002` bit 5). `evalFg`
  may still advance `oamPtr`/`fgCount`/`fgData`, but `resetFg` re-zeroes all three at the next line
  start and nothing reads them while `zeroLine = false`.
* `fgRdDelay == 0`, `dy < 240`, `rend`: no cross-line carry state.

While such a line is skipped, dots 1..340 have **no** effect that survives into the next line
except the scroll arithmetic on `v`, which is replayed analytically when needed (§3.3).

### 3.3 `v` is replayed, not simulated: `lineV` / `materialize`

The exact model advances `v` only via `loadBg` at `x % 8 == 0` for `x < 257` or `321 ≤ x < 337`
(dots 8,16,…,256, 328), `incY` at dot 256 and `resetX` at dot 257, all in that order inside the
dot. `lineV n upto` replays exactly that sequence from `fastV` up to the current dot, and
`materialize` = `lineV n n.dx` + clear `fastLine`. Every CPU access that can observe `v`
(`$2005`/`$2006`/`$2007`, and any register write) calls `materialize` first, after which the line
continues on the exact path. `$2002` does not read `v`, so `vblank`/sprite-0/overflow polling keeps
the line skipped.

### 3.4 Faults instead of silent divergence

`$2003`/`$2004` accesses and `$2004` reads expose `oamPtr`, whose value *is* the per-dot scan state
and therefore differs on a skipped line. Instead of guessing, the model raises `fault`:

* `$2004` read during a fast line → `fault "$2004 read during a fast line (line .., dot ..)"`,
* `$2003`/`$2004` write during a fast line → same shape,
* the replay driver exits non-zero and prints the frame number (`fasttool replay` → `frame N: fault …`).

**No gate run ever triggered one** (see §8: that also means those paths are untested).

### 3.5 Collapsing the three dots of a CPU cycle

`rawRead`/`rawWrite`/`rawDummy` advance the PPU by 3 dots per CPU cycle. On a skipped line, with no
`wrDelay`/`rdDelay` pending and the render flags already settled, `tick`'s only effect is
`dx := dx + 1` (the pipeline is behind `!fastLine`, the wrap needs `dx ≥ 340`, and the
`rendDelayed`/`maskOn`/`wrDelay`/`rdDelay` updates are no-ops). So

```
canSkipDots n k := fastLine && dx + k ≤ 339 && rendDelayed == rend && wrDelay == 0 &&
                   rdDelay == 0 && maskOn n == rend
advanceK n := if canSkipDots n k then { n with dx := dx + k } else (K exact ticks)
```

and the three call sites use `advance2` (before the register access) and `advance1` (after it).
`maskOn n == rend` is the important clause: `tick` re-derives `rend := maskOn n` on *every* dot, so a
`$2001` write must not be able to leave `rend` stale. Cycles and RAM are unchanged (verified).

### 3.6 Coverage on the real run

`fasttool replay` of the full TAS: **4,033,959 visible lines skipped, 254,601 simulated exactly**
→ **94.06%** of visible lines bypass the pixel/eval pipeline entirely, and 532,143,058 total CPU
cycles (29,782/frame on average) are still executed exactly.

## 4. What did *not* work (recorded so it is not retried)

* `@[inline]` on `Ppu.tick` / the pipeline helpers: the compiler's LCNF pass times out
  (`maximum heartbeats exceeded` while compiling `NesMario.Fast.Model`). Inlining the PPU hot path
  is not available.
* Replacing the `modify`/`modifyGet` lambdas by direct `StateM Nes` values: 2.5% (noise-adjacent).
* Splitting `Nes` into hot/cold substructures: pointless, see §2 (in-place updates already work).
* Hoisting `spritesInRange` out of the line-start decision: it is 16 OAM reads once per line
  (≈34 µs/frame), noise at this scale.

## 5. Equivalence evidence

| gate | artifact | result |
|---|---|---|
| G2 | `fasttool replay` on all 17,868 TAS frames vs cynes | **17,868/17,868 frames RAM-identical** |
| G3 | `gateexact` vs `gatefast`, 30 start frames × 300 fuzz frames | **30/30 runs: RAM and `cyc` identical on every frame** |
| G3 | cynes cross-check, runs 0/4/10/20/29 (TAS frames 195, 2400, 6000, 12000, 17800) | **5/5 runs, 300/300 frames RAM-identical to cynes** |

G2 and G3 were re-verified on the committed tree, with **both** sides of the G3 comparison
generated from the same binaries (`gateexact` prefix 425 s under load, `gatefast` prefix 163 s,
both 30 × 300 fuzz frames). Trace directories: `.cache/g3_ex` (exact) and `.cache/g3_fa` (fast).

> Trap worth remembering: `.cache/` traces are only comparable if both sides were produced by the
> *same* harness version — the fuzz pad stream comes from `genPad`, so an older trace directory
> silently compares different inputs (RAM matches only by luck, cycle counts differ by a few
> cycles). I lost an hour to a stale `.cache/g3_ex`; regenerate both sides together.

G3 start frames (TAS frame boundaries reached by replaying the TAS, spread over all worlds,
including flagpole and level-transition frames):

```
195 700 1200 1800 2400 3000 3600 4200 4800 5400 6000 6600 7200 7800 8400 9000 9600 10200
10800 11400 12000 12600 13200 13800 14400 15000 15600 16200 17000 17800
```

Inputs per frame (`Tools/Gate.lean`, `genPad`, splitmix64 seeded `1+i`): 30% fully random bytes
(all 256 values, so Start/Select appear), otherwise "hold Right" runs with sustained A/B, occasional
Left/Up/Down, B-dashes and rare Start/Select. 300 frames per start state.

## 6. Gates

| gate | status | command |
|---|---|---|
| G1 build | **PASS** — `Build completed successfully (20 jobs)` / `(34 jobs)` for the exes | `lake build && lake build fasttool gateexact gatefast` |
| G2 TAS equivalence vs cynes | **PASS** | `fasttool replay super-mario.nes .cache/pads_all.bin .cache/fast_ram_v2.bin` then compare with `.cache/cynes_ram_17868.npy` (`python tools/fast_gate.py g2`) |
| G3 fuzz equivalence vs cycle-exact Lean | **PASS** | `gateexact super-mario.nes .cache/pads_all.bin .cache/g3_ex <KS> 1 300`; `gatefast … .cache/g3_fa <KS> 1 300`; `python tools/fast_gate.py g3` |
| G4 speed ≥20× | **FAIL (2.40×)** | `python tools/fast_bench.py 1200 3` |
| G5 note | this file | — |

G4 numbers (interleaved A/B/A/B, min of 3, same machine/build mode). Final build, two independent
runs:

```
1200 frames   exact 23.029 ms/frame (43.4 fps)   fast 9.690 ms/frame (103.2 fps)   2.38x
1200 frames   exact 23.253 ms/frame (43.0 fps)   fast 9.669 ms/frame (103.4 fps)   2.40x
 800 frames   exact 22.902 ms/frame (43.7 fps)   fast 9.576 ms/frame (104.4 fps)   2.39x
```

For reference the same measurement *before* the `advanceK` dot collapsing gave `exact 19.402`
→ `fast 11.624 ms/frame` = **1.67×**, i.e. collapsing the three dots of a CPU cycle into one
increment was worth ~17% on the fast model (11.62 → 9.67 ms/frame) and is the reason the ratio
moved from 1.67× to 2.4×. Full-TAS pairs (single runs, load-dependent): exact 414.98 s
(23.2 ms/frame) vs fast 259.69 s (14.5 ms/frame) = 1.60×; fast alone ranged 9.6–14.9 ms/frame
over the session.

## 7. Why 20× is out of reach with this design (budget arithmetic)

The gate (1.3 ms/frame) over 29,782 cycles/frame allows **43.6 ns per CPU cycle** — *everything*
included: instruction fetch, decode, execute, the CPU/PPU bus crossing, sprite DMA.

Measured in the fast model on this machine: one bus access with **no** register work (`rawDummy`,
i.e. 3 dots + APU latch + `poll` + range match) costs **203 ns** (measured before the `advanceK`
collapsing, so an upper bound — halving it still leaves the interpreter 2–3× over the whole
per-cycle budget), and the cheapest RAM read
(`busRead`) 231 ns; a complete instruction 903 ns (≈3.1 accesses). Even *after* the analytic line
skip removed the pipeline from 94% of lines and the dots were collapsed, a single cycle of this
interpreter costs ~4–5× the entire per-cycle budget of the gate. Real 20× therefore requires
abandoning the cycle-by-cycle interpreter, not tuning it. cynes (the C++ reference) runs
~1.43 ms/frame = ~48 ns/cycle precisely because it is a hand-written switch interpreter with no
pixel pipeline; the gate is effectively "match a C++ emulator in Lean".

The rewrite that could get there (not attempted — it is a multi-hour change and re-verification
task):

1. A small `S` structure (`a x y s p pc`, `ByteArray` memory of 2 KiB, cycle counter) instead of the
   100-field `Nes`, with PPU state in an `Array`-backed record updated in place.
2. A **Lean-level generator** that emits, for each of the ~150 official opcodes, a `def` with the
   addressing mode inlined and the bus access fused (`fetch`, `read`, `write` as direct `ByteArray`
   operations plus a fixed-dot PPU advance), avoiding the `Mode`/`Mn` double dispatch, the
   `readCpu`/`writeCpu` match chains and the `StateM` layer.
3. Keep the analytic line skip of §3 on top (it is orthogonal and verified).

Estimated payoff: removing the generic dispatch and the per-call `Nes` traffic plausibly buys another
3–6× (to ~1.5–3 ms/frame); whether it reaches 1.3 ms/frame is unknown without building it. That
estimate is why I stopped at the verified 2.4× rather than claiming the gate.

## 8. Open problems / residual risk

* **The fault paths have never fired** (`$2003`/`$2004` access while a line is skipped). They are
  the only places where the skip would be unsound, so they are both the safety net *and* untested
  code. A targeted test (write `$2003`/read `$2004` from a raster-timed code path) is the obvious
  next validation step; SMB's stock code only touches OAM during vblank, and the fuzz runs never
  produced one.
* **Lag frames**: the WR TAS has *no* lag frames after boot (`FrameCounter $09` stalls only on
  frames 0–6); lag is exercised only inside the fuzz segments (random input), not by the TAS
  itself. The cycle-exact comparison therefore covers lag indirectly.
* **cynes cross-check for G3**: `python tools/fast_gate.py cynes 0 4 10 20 29` re-replays
  `TAS[0:K] ++ fuzz pads` in cynes and compares RAM frame by frame — 5/5 runs identical (§5).
* The `advanceK` dot collapsing is verified equivalent (RAM + cycles on all gate runs) but its
  individual speed contribution could not be isolated in a clean A/B — the machine is shared with
  three other agents and wall-clock swings ±45% on a minute scale.
* `tools/fast_ablate.py` patches `NesMario/Fast/Model.lean` textually; if the fast model is edited,
  its patterns (`VIS`, `VIS_BG`, `VIS_FG`, the `modify`/`modifyGet` lines) must be kept in sync.
