# 20 — Game plan: SMB (NES, JU cartridge) as a Lean verification problem

Scope decision (user, 2026-11-23): **formalize the original JU cartridge ROM
(`super-mario.nes`), not FDS.** The 2026 "game end glitch" ACE is FDS-only (it rewrites
game code that lives in the FDS's 32 KiB PRG-**RAM**; on cartridge the same write hits ROM
and does nothing; also IRQs crash the cart version). So the ACE is not a route for us. Keep it
only as a *tactic hint*: its entry point is an out-of-bounds write from
`DuplicateEnemyObj` (Bowser needing 2 enemy slots) into `Player_State`, which sends
`JumpEngine` off its table. That out-of-bounds write mechanism **does** exist in the cart ROM
and belongs on the suspicious-transition list (see Phase 3).

## The honest framing

"Prove 4:54.032 is optimal" is a universally quantified statement over ~17,671 frames × 2^8
inputs per frame, against a 2 KiB-RAM machine. A direct proof is infeasible. What *is*
feasible is a **ladder of verified claims, each of which shrinks the gap**:

```
  upper bound (constructive)          lower bound (proof)
  ─────────────────────────           ────────────────────
  any input movie, replayed in        "no input sequence reaches OperMode=2
  the Lean model == emulator,         in < N frames" for a growing N, proved
  reaching the axe in T frames        segment-by-segment with abstractions
                   T  ≥  optimum  ≥  N
```

Either T goes below 17671 (a **new TAS**, which is checkable by replay) or N climbs toward
17671 (an **optimality proof**, which needs Lean). Both are progress, and both reuse the
same model.

## Architecture

```
super-mario.nes ──► Lean `Rom` (ByteArray, 32 KiB PRG, decoded at compile time)
                       │
   6502 ISA semantics ─┤  Cpu.step : CpuState → CpuState     (Layer 1, ISA)
                       │
   NES frame semantics ┤  Nes.frame : Machine → Pad → Machine (Layer 2: run CPU until
                       │     next NMI completes; PPU modelled only as: vblank/NMI timing,
                       │     sprite-0 hit timing, PPUSTATUS reads; APU as don't-care)
                       │
   Game abstraction    ┤  Smb.State (named RAM fields from decompiled.html) and
                       │  Smb.step, *proved* to simulate Nes.frame on the reachable set
                       │     (Layer 3: refinement / simulation lemma)
                       │
   Objective           └  frames(inputs) := #frames from 1-1 control to OperMode=2
```

Differential oracle at every layer: **cynes** (deterministic after our fix, notes/30) and
Mesen. Any trace mismatch is a model bug, so we can catch it without a proof.

## Phases

### Phase 0: oracle and harness ✅ (done, notes/30)
- cynes replays HappyLee to the axe in exactly **17671 frames = 4:54.032**.
- Formal objective fixed: first `OperMode=1,Task=3,GES=8` frame → first `OperMode=2` frame.

### Phase 1: executable Lean model of the machine (weeks of work, highly mechanical)
1. Lake project `NesMario/` pinned to Lean `v4.36.0` (already installed via elan).
2. `NesMario/Cpu6502.lean`: registers, flags, all opcodes the ROM actually uses (we can
   enumerate these by static disassembly of the reachable PRG, so no unofficial opcodes
   are needed for the cart run). Cycle counts are needed because NMI timing and lag frames
   depend on them.
3. `NesMario/Bus.lean`: RAM mirroring, PPU register side effects that the game observes
   (`PPUSTATUS` vblank/sprite-0 bits, the `$2002` read loops at `$813d`/`$8150`),
   joypad shift register (`ReadPortBits` at `$8e6a`).
4. **Conformance test**: replay HappyLee in Lean (compiled, `#eval`/binary) and diff the
   RAM against cynes at every frame. Target: 17,867 frames bit-identical on `$0000-$07FF`.
   *Milestone M1 = Lean model replays the WR movie.*

### Phase 2: game-level abstraction + per-segment search (the "find a faster TAS" engine)
1. Decompose the run at the transitions that `tools/replay.py` already prints:
   level loads are **framerule-quantized** (21-frame `IntervalTimerControl`, `$077f`), so
   each level only has to finish within a window. For each segment, compute the
   **slack** = frames left before the next framerule boundary that would be lost or gained.
   Segments where HappyLee is ≤ a few frames from saving a framerule are the targets.
2. Search per segment, using the emulator (fast) and confirming in Lean (sound):
   beam search / BFS over (x, subpixel, speed, y, vy, state, enemy slots) with dominance
   pruning (state A dominates B if same "discrete" parts and A is further right with ≥ speed).
   Inputs reduced to the 2^6 meaningful combos (no Select; Start only as pause).
3. Fuzz the "suspicious transitions" list (Phase 3) for new shortcuts.

### Phase 3: whitebox suspicious-state-transition catalogue
Static scan of `decompiled.html` for places where game state can leave its intended range:
- `JumpEngine` dispatch sites (`GameEngineSubroutine`, `Player_State`, `Enemy_ID`,
  `OperMode`, `AreaParserTaskNum`, …) whose index variable can be written out of range
  (this is the ACE entry class; on cart it can still cause wild jumps into PRG ROM,
  which are deterministic and enumerable).
- Indexed writes with unchecked offsets (`DuplicateEnemyObj`, block-buffer writes,
  `($06),y` metatile stores, object-slot overflow).
- Known-glitch families to re-derive from source and *quantify*: wall clips, wrong-warp
  (4-2 → warp-zone), flagpole glitch, bowser bridge, the 8-4 loop checks,
  "lightning 4-2", the 1-1 pipe framerule.
Each entry: precondition, effect, whether reachable on the WR route, potential frame gain.

### Phase 4: lower bounds in Lean (the "prove optimal" direction)
Feasible statements, in increasing difficulty:
1. **Movement lemmas** on the abstract `Smb.step`: max horizontal speed (`$28` = 40 sub-
   pixels/frame ⇒ x advances ≤ 2.5 px/frame, ignoring clips), max subpixel accumulation.
   These are small bit-vector facts, easy for `decide`/`bv_decide`.
2. **Framerule lemma**: a level transition happens only when `IntervalTimerControl`
   wraps, so segment time is quantized. Proved directly from the ROM code.
3. **Segment lower bounds**: distance / max speed + forced delays (flagpole slide,
   castle walk, pipe animations: `ChangeAreaTimer`, `WorldEndTimer`), conditioned on
   the route (no ACE/wild jump reachable). That bounds route length from below.
4. **Route enumeration**: the area-change graph (warp zones, pipes) is finite; prove no
   shorter route exists unless a jump-table OOB is reachable (link to Phase 3).
5. The full theorem `∀ inputs, axeFrame inputs − startFrame ≥ 17671` is the end goal;
   realistically it will be stated modulo explicit, named assumptions (e.g. "no wild
   JumpEngine dispatch reachable"), each of which is a separate open lemma.

## Immediate next steps (proposed order)
1. Commit tools + notes (this commit).
2. Framerule / slack table for every HappyLee segment (cheap, tells us where to search).
3. Lake project skeleton + 6502 core, with a cynes-diff harness.
4. In parallel: Phase 3 static scan of `JumpEngine` call sites + indexed writes.

## Round S (dispatched after R1-R4b merge)

| id | task | note | status |
|---|---|---|---|
| S1 | 4-2 positive control: harness must find Maru370's 1-frame 4-2 improvement (full window 6584-7722, span 1/2, then beam) | 43 | running |
| S2 | input-independent lower bound: distances from ROM level data (Lean decoder + Python cross-check), acceleration ramp, `routeLowerBound` | 44 | running |
| S3 | formal T1: `step_factors_abs` (stage 0), non-interference `step_respects_abs` over an `AtFrameBoundary` invariant (1), invariant preserved (2), `next_correct_reachable` (3) | 45 | running |
| S4 | fast model ≡ exact model proof (after R2's codegen fast model lands) | 46 | waiting for R2 |
