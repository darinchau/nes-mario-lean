# 107 — Brief for an external review of the lower-bound programme

Self-contained state of the proof, written for a reviewer with no access to the repository.
Every claim below is either a Lean theorem in the tree or explicitly labelled a hypothesis.

## 1. The claim under construction

Super Mario Bros. (NES, US/JU cartridge). Objective: **no controller input sequence finishes faster
than 17,671 frames** (4:54.032 at RTA timing, L+R chords legal). Start: power-on. End: the axe room's
axe fires (`OperMode` becomes 2). The reference movie is HappyLee's 4:54.032 TAS, which uses exactly
17,671 frames, so a bound of 17,671 is simultaneously the optimality claim and a matching
construction.

Formally the target is a statement about a cycle-exact NES model in Lean 4:

```
∀ (pad : Nat → UInt8), finishFrame (machine entry pad) ≥ 17671
```

where `machine entry pad n` is the cycle-exact model run for `n` frames with one pad byte per frame,
and `finishFrame` is the frame at which `OperMode` first becomes 2.

## 2. Architecture (all in `NesMario/`)

| layer | module | status |
|---|---|---|
| CPU (all 256 opcodes incl. unofficial + JAM), PPU, APU, bus, mapper | `Cpu.lean`, `Ppu.lean`, `Nes.lean`, `Machine.lean`, `MapperFill.lean` | RAM-identical to the cynes emulator over the full 17,868-frame movie, plus 200/200 ROM fuzz |
| frame abstraction | `Frame.lean` | `GameState` = 77 fields (RAM + pc/s/p/x/y/dx/vblank/NMI latches + 20 PPU pipeline fields). Stage 1 `next_eq_abs_step` proved; stage 2 `frameBoundary` open |
| per-opcode generated model | `Gen/*` | 4.45x the exact model, RAM-identical on the movie |
| lower bounds | `Bounds/{Accel,Assembled,Blocks,CallGraph,Column,Dispatch,DispatchRam,Door,EightFour,EndLevel,Handoff,Hcov,IndexWriters,Jump,Level,Load,Parser,Physics,RamPc,RamPcRefine,Route,Scenery,StackDiscipline,StackPage,Timer,WriterEntry,WriterObligation,ZeroPage}.lean` | see §4 |
| endgame | `Endgame/{Axe,Dilation,FinalRoom,Frontier,Horizontal,L4DP,Prune,Ramp84,Room279,Vertical,WaterRoom,Room4,Room4Ramp,Room4EntryState,Room4EntryOnly,Room4Dispatch,Room4DispatchInduction,Room4Simulation,Room4SpeedLaw,Room4WaterStep}.lean` | see §5 |
| proofs about the abstraction | `Proofs/{Basic,Boundary,Cong,NonInterference,Reach,Stage1,StepCong,StepCongPpu,Gen*}.lean` | stage 1 proven; PPU-residue junk-freeness proven |

65 Lean files, ~20,700 lines. No `sorry`. Axiom audit on the headline theorems: `propext`,
`Classical.choice`, `Quot.sound`. Exactly one `native_decide` (one 30-entry numeric layer table in
`Endgame/Room4Ramp.lean`); everything else is kernel `decide` or tactic proof. The tree builds with
`lake build` (all modules globbed so nothing can skip typechecking).

## 3. The global ladder as it currently stands

The assembly is a potential/ranking argument, not a whole-run search:

* a potential `p` on `GameState` with `p start = 17,671`, `p end = 0`;
* per frame, for **all 256 pad values**, `p (next g pa) ≥ p g - 1`;
* per leg `l`, an anti-stall clause `p l 0 + legD l * 256 ≤ p l (n l)` (no leg can sit still
  for long);
* endpoint evaluation.

Assembled result (`Bounds/Load.lean:110`, `headline_with_loads`):

| component | bound | TAS | gap |
|---|---|---|---|
| travel over the 15-leg route | 11,735 | — | — |
| end-of-level (flagpole → area end) | 530 | — | — |
| 7 level loads / hand-offs | 1,057 | 1,145 | — |
| **total** | **13,322** | **17,671** | **4,349** |

The travel half is conditional on 15 named hypotheses: `hK` (route canonicity: the movie's
area sequence is the only useful one), `hspd0/hstep/hcap` (horizontal speed dynamics),
`hadv` (adversary cannot do better than the modelled acceleration), `hfrozen` (frozen-speed
segments), `hcover` (a 256-way per-frame coverage clause), five `hscap` (8-4 sections),
`h84` (8-4 hand-off composition).

Per-leg status:

| leg | proved lower bound | TAS | gap |
|---|---|---|---|
| whole route | 13,322 | 17,671 | 4,349 |
| 8-4 final (axe) room | 279 | 279 | 0, **conditional on `hprof`** (`Room279.lean:87`) |
| 8-4 room 4 (water swim) | 696 | 696 | 0, conditional on entry state + `FrameBounds` |
| 4-2 (underground + warp room) | 1,584 | 1,681 | 97 (structural lemmas cap at ≤ 1,640 < the 1,669 threshold) |

## 4. What the bound machinery actually proves (and what it assumes)

* `Bounds/Physics.lean`: `advance_le` (≤ 640 subpixels/frame), `rghtSpeed_bound`,
  `leftSpeed_bound`, friction identities — extracted from `X_Physics $b51c`,
  `ImposeFriction $b5cc`, `MoveObjectHorizontally $bf0f`, gated differentially against the
  emulator on 1.26M cases.
* `Bounds/Accel.lean`: `accel_step` — rightward speed rises ≤ 2 per frame for all 256 pads.
* `Bounds/Jump.lean`: vertical physics (`ImposeGravity $bfd7`, `InitJS $b4e0`): `ySpeed_bound`
  ([−5,4]), `ymove_per_frame_le` (≤ 1,535 subpixels/frame), `jump_apex_le` (≤ 82.5 px),
  `jump_advance_le` (≤ 640·n). Validated on 12,673/12,673 states.
* `Bounds/Level.lean`, `Route.lean`: ROM level data embedded and byte-verified, decoder proved
  equal to the Python decoder (592 objects), distance-only route bound.
* `Bounds/Timer.lean`, `Handoff.lean`, `Load.lean`, `EndLevel.lean`: frame-rule grid (21-frame
  quantization), reload loop 151 frames/load, `flagTaskDelay_ge : a + 106 ≤ delay`.
* `Bounds/Blocks.lean`, `Scenery.lean`, `Column.lean`, `Parser.lean`: block-buffer geometry,
  scrolling-column alignment, buffer merge order. The parser's *content* (metatile generation,
  `AreaParserCore $8f2a`) is **not** formalized; only duration and geometry are.
* `Bounds/StackPage.lean`, `StackDiscipline.lean`, `RamPc.lean`, `Dispatch.lean`,
  `CallGraph.lean`: stack-page census, `pc` never in RAM (obligation W), 18 `JumpEngine`
  dispatch sites with `A = table length` (`56` kernel-`decide` theorems), block-transition
  coverage.

## 5. The endgame, which is the most developed part

Room 4 of 8-4 (the water swim) is being closed to an **entry-state-only** theorem:

```
entry snapshot bytes ($57 = 0, $705 = 0, x24 ∈ [14000,14384)) + per-frame ROM speed law
  ⇒ any route that triggers the pipe side-check needs ≥ 696 frames
```

Nine-row premise ledger:

| # | premise | status |
|---|---|---|
| 1 | `Δx24 = 16·$57` is the only displacement | proved in the water model |
| 2 | trigger = side-check cell `buffer1[0x60][slot 4] = $6c` at `x24 ≥ 275200` | ROM-decoded + kill-poke + threshold scan |
| 3 | that cell is live at the crossing | closed (ring-buffer argument) |
| 4 | 30-frame ramp ≤ 341 and 341 attained | proved over all 256 inputs; one `native_decide` |
| 5 | water-step bounds for every controller path | proved (24 adversarial paths) |
| 6 | entry position enters only as `14000 ≤ X0 < 14384` | proved (`omega` + `decide`) |
| 7 | no `$86`/`$6d`/`$0400` writer outside `PlayerCtrlRoutine` fires in room 4 | decode-certified (228 facts); **whole-frame `Cpu.cpuTick` induction open** |
| 8 | every real `step` frame is a `WaterStep` transition (`FrameBounds`) | **hypothesis** |
| 9 | post-pipe endgame schedule | outside this package; one post-exit counterexample recorded |

Recent additions: the position ledger was converted from "measured on the movie at a fixed frame
count" into a **per-frame write-set induction with no frame count**
(`Room4DispatchInduction.lean`: `Inv_step`, `inv_all`, `ledger_le`, `frames_to_pipe_of_dispatch`,
all pad-universal). A separate route derived the ROM horizontal speed law (`Room4SpeedLaw.lean`,
model == emulator on all 696 frames). Estimated remaining ROM-local work for the five speed-law
groups: 2–3 weeks.

The axe room proves 279 frames via a `decide`-checked table `maxDistY` (280 entries, y-aware
horizontal reach), conditioned on `hprof : ∀ t ≤ 278, p t ≤ roomEntryX24 + maxDistY t`, where `p`
is the player's reachable position. `hprof` is **open**; a two-regime certificate came up one
frame short.

4-2: 1,584 certified. The leftover 97 frames sit at a vertical "door" (a one-lane tunnel above a
brick pillar) and in the warp room. A jump-arc planner (12,915 runs) and a forward beam search
found at most +2.90 frames, never a lane crossing; the warp-room floor route is walled at
x = 626.4. So 4-2 is closed by negative evidence only, and the decisive arithmetic says structural
lemmas capture ≤ 56 of the 97, so "no ≥ 13-frame gain" is equivalent to "TAS is within 12 frames of
optimal" — it needs per-frame optimality proofs.

## 6. The per-frame bridge (current plan)

The frame abstraction exposes `GameState.next (pad : UInt8) (g : GameState)`. The planned bridge:

1. **one strobe per frame**: `$4016` is touched at exactly four sites, all inside `ReadJoypads
   $8E5C`; one call site (`$80E7`, inside the NMI body `$8082-$8181`); `$4017` is written once with
   `#$FF` (IRQ inhibit); no `cli` anywhere. Hence one pad byte per frame is a complete input
   description, given no ACE (no wild jump can re-enter `ReadJoypads` mid-frame).
2. prove `stepFrameC σ n = stepFrame (fun _ => σ (strobeCycle n)) n` (no Lean yet);
3. name `wallFrames ≥ gameFrames` (lag and late-NMI monotonicity);
4. verify `hcover`'s 256-way clause really is `∀ pad`, not a "sane pad" subset.

## 7. The one open soundness worry that motivated this review

The room-4 water model assumes displacement comes only from accumulator integration
(`$0400 += ($57 & 0x0f) << 4`, carry into `$86`). A documented SMB1 glitch (VRAM buffer
corruption) can in principle write `$0400` from an 8-bit-indexed VRAM buffer store: buffer-1
overflow puts the byte count into `VRAM_Buffer2_Offset $0340`; the next column sweep writes
`$0341+b .. $0341+b+143`, reaching `$0400` iff `b ≥ 48`. Forced-offset probes confirm writes at
`b = 56/62/63/64`. Room 4's buffer-1 occupancy peaks at 21 (64 needed), and the route's two
real overflows put score digits at b = 2 and b = 7. So the primitive is real but ~43 bytes of
queue away in this room. A separate work package is meant to (a) search for a `b ≥ 48` landing in
room 4 and (b) prove a span lemma that no VRAM store leaves `$0300..$0440`, plus an occupancy
lemma. Neither arm has been started.

## 8. Questions for the reviewer

Please answer each explicitly, in priority order, and say when a premise as stated looks
**unsound** rather than merely unproved. Be concrete about what code/lemma would settle it.

1. **Framing.** Is "potential `p` with a 256-way universal step + per-leg anti-stall clause" a
   sound way to bound a game run, or does it hide a reachability gap (the potential must be defined
   on *all* reachable states, and the anti-stall clause plus `hcover` must compose across legs)?
   What invariant strengthening is normally needed to make such a decomposition airtight?
2. **Soundness audit.** Given only the ledger above, which rows are at risk of circularity — i.e.
   facts that were *measured on the reference movie* and then used as hypotheses of a theorem that
   is quoted as if it bounded all runs? Rank them and propose the cheapest falsification test for
   each.
3. **`hprof`.** The axe room's 279-frame bound rests on an empirical reach profile. Is there a
   standard reformulation that avoids certifying a table of maximum distances (e.g. a
   distance-to-goal DP with a proven envelope, or an interval/reachability abstract domain), and
   what would it cost?
4. **Room 4.** Is reducing "the trigger cell is live" to a ring-buffer argument convincing, or does
   it need the parser's writes formalized? And is an entry-state-only theorem enough for a global
   bound, given the entry state itself is produced by the previous room?
5. **Prioritisation.** To remove 4,349 frames with the least total effort, what order would you
   attack: (a) the model-fidelity bridge `FrameBounds`, (b) the ROM-local speed-law groups,
   (c) the 15 travel hypotheses (`hK`, `hcover`, …), (d) the 4-2 vertical door,
   (e) the VRAM `$0400` span lemma? Justify by "frames retired per unit of proof risk", not by
   novelty.
6. **What to drop.** Which of these lines of work would you abandon as low value, and why?

Answer format: numbered sections matching the questions; keep each to a few paragraphs; end with a
ranked list of the next three actions you would take, each with a one-line risk.
