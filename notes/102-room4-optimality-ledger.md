# 102 — Room 4: where the optimality claim stands after the entry-state round

Consolidation of `notes/91`–`101` for the question that framed the work package
([90](90-vram-0400-room4.md)): *is 696 frames optimal for 8-4 room 4 from the room's entry state,
and what exactly must be assumed about that state?*  Written in the `8-4-room-4-scan` worktree.

**Answer. No counterexample was found, and the claim is now a theorem whose only premises are a
model-fidelity hypothesis, the ROM-decoded trigger and the dispatch coverage of §4 — the entry
state contributes one scalar (`x24 ∈ [14000, 14384)`) plus motion bookkeeping.**

## 1. The two forms of the statement

| form | statement | where |
|---|---|---|
| water model | `Run n x v → pos ≤ 14336 + 16·v → SideIndex i → ((pos/256 + xA i)/16, row) ∈ pipeBottoms → 696 ≤ n` | `WaterRoom.frames_to_pipe`, `Room4.no_entry_before_696` |
| machine | any frame sequence from the entry state that reaches the side-check cell hits the threshold `x24 ≥ 275200` no earlier than frame 696 | `Room4Simulation.machine_to_run` + `Room4.optimal_696` |
| entry-conditioned | the same, with the entry position any `X0 ∈ [14000, 14384)` | `Room4EntryState.no_entry_before_696_of_x0` |
| tightness | `341` is the least valid ramp constant; the movie attains `16301@695`/`16325@696` | `Room4Ramp.ramp_constant_least`, notes/98 §1 |

## 2. Premise ledger

| # | premise | status | evidence |
|---|---|---|---|
| 1 | `Σ $57` is the only displacement (`Δx24 = 16·$57`, `x24 = 14336 + 16Σ − losses`) | **proved** in the water model; the identity holds on every frame of the movie | notes/91 §1; `tools/vram/room4_probe.py` |
| 2 | the trigger is the side-check cell `buffer1[0x60][slot 4] = $6c` at `x24 ≥ 275200`, not a position compare | **ROM-decoded + measured + causal** | notes/92 §1/§3/§4 (adder `$e3b0`, slot `($86+13)>>4`, kill-poke) |
| 3 | the cell is *live* at the crossing (renderer ≤ 1 page behind, never ahead) | **closed** (ring-buffer argument + byte-identical dump + `--window` audit) | notes/92 §3, §6 |
| 4 | the 30-frame ramp is `≤ 341`, and `341` is attained | **proved over the full 256-input space**; one `native_decide` for the number | notes/101, `Endgame/Room4Ramp.lean` |
| 5 | the water-step bounds hold for every controller path | **proved** (24 paths, adversarial post-exit path included) | notes/94, `Room4WaterStep.prefix_bounds` |
| 6 | the entry position enters only through `14000 ≤ X0 < 14384`; all other bytes are either guarded or unused | **proved** (`omega` + `decide`) | notes/98 §1/§2, `Endgame/Room4EntryState.lean` |
| 7 | dispatch: no `$86`/`$6d`/`$0400` writer outside `PlayerCtrlRoutine` fires in room 4 | **decode certified** (228 facts, 42 kernel scans); the 696-frame `Cpu.cpuTick` induction **open** | notes/97, `Endgame/Room4Dispatch.lean`; in-room evidence notes/98 §6 |
| 8 | model fidelity: every real `NesMario.step` frame in room 4 is a `Prefix`/`Run` transition of the water model | **hypothesis** (`FrameBounds`, notes/93) | `Room4Simulation.machine_to_run` |
| 9 | the endgame after the pipe (GES 2 → schedule `$28`) — needed only for the *global* 4:54 claim | outside this work package; a post-exit counterexample is recorded | notes/89, notes/94 §4 |

Rows 1–6 are now closed; row 7 is closed on the decode side and open only as a whole-frame
induction; rows 8–9 are the honest hypotheses of the assembled theorem.

## 3. Axiom ledger

`#print axioms` on the assembled chain body: `propext`, `Classical.choice`, `Quot.sound` — plus,
in `Room4Ramp.lean` only, `rampBound_30._native.native_decide.ax_1_1` (`Lean.ofReduceBool`, one
numeric evaluation of the layer table) and the `bv_decide` certificates for the four `canon`
lemmas.  `by decide` cannot do that table (kernel recursion depth at `n = 4`, heartbeat limit with
`maxRecDepth 400000`).  Nothing in the chain uses `sorry` or a user `axiom`.

## 4. Counterexample attempts on record (all negative)

1. **Entry-position sweep** of the full 277-tick entry state: only the frozen-gap coincidence
   fired (`notes/90`); every other shift lost the trigger entirely.
2. **Frozen `x24` grid** (`$57` pinned to 0 so the post-move position is exactly the poked one):
   erratic first-trigger values (274944/275184) — traced to stale hitbox halves, not to the pipe.
3. **Clean threshold scan** (`--speed 24`, speed frozen, whole grid): a single monotone step at
   `275200`, `GES 8` below and `GES 2` above, nothing in between.
4. **Kill-poke**: zeroing the pipe cell makes the trigger disappear at any `x24`; rewriting `$6c`
   into a *non-pipe* cell makes it fire there instead — the trigger really is the cell.
5. **Window edges**: `X0 = 14384` fires on frame 695 with the movie's pads, `X0 = 14383` does not
   (`tools/vram/room4_window_edge.py`) — the arithmetic of §6/notes/98 is exactly right.
6. **VRAM 1-pad trigger sweep** across the whole room: no non-pipe trigger anywhere, buffer
   "loaded for pipe" on every frame; the NMI `InitBuffer` zeroes `$0300`/`$0340` every frame, so no
   stale offset can aim the renderer at `$0400`.
7. **Dispatch**: every store site and branch gate of the eight families decoded; the ledger
   identity holds on all 696 frames, `Player_State ∈ {0,1}`, `$0700 ≤ 24`.

## 5. What is left, in cost order

1. **The eight gate facts** (`$86`/`$6d` families): each is one `cmp`/`bcs` from its decoded
   fact — days, and it turns row 7 into "no gate fires" *proved*, with the terrain-absence
   argument as the only residue.
2. **The `Cpu.cpuTick` induction** (row 7, whole frames): weeks; needs the RAM-write projection
   (`Bounds/WriterObligation.lean`) instantiated at room 4 with 696 iterations.
3. **Model fidelity** (row 8): the largest remaining gap conceptually — it is what makes the
   assembly's hypothesis `FrameBounds` appear; `Room4XPhysics.lean` + `Proofs/CpuRam.lean` are the
   two halves that can be pushed further.
4. **Post-pipe endgame** (row 9): the schedule-`$28` chain of `notes/89`; orthogonal to room 4's
   own optimality.

Reproduce the core in one go:

```
lake build NesMario.All                                        # 147 jobs, green
PYTHONUTF8=1 python tools/vram/room4_window_edge.py            # 695/695+1 window edges
PYTHONUTF8=1 python tools/vram/room4_dispatch_check.py         # in-room dispatch evidence
```

## See also

- `notes/91` ledger + threshold, `notes/92` trigger causally closed, `notes/93`/`94` the assembly
  and the water paths, `notes/95` coverage links, `notes/97` dispatch decode, `notes/98`
  entry-state window, `notes/101` the ramp constant.
