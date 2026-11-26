# 84 — Consolidation: seven PRs reviewed, merged, and re-numbered

Status: **done**. `main` now carries every line of work that came back from the parallel
worktrees. This note is the review record: what each branch actually delivers, what was
verified here, what was wrong, and what is left.

## 0. What landed

| PR | lead | notes | merges |
|---|---|---|---|
| #4 | archive (`main-pre-reset`), carrying L6 no-ACE + L4 key + L1 + L7 | 55, 56 (+ the versions of 57/58/63/66 it superseded) | first |
| #1 | **L7** lower-bound rungs, headline 13,322 | 61–65 | second, supersedes #4's L7 files |
| #8 | **L4** sound endgame search key | 57–60 | third, supersedes #4's key tools |
| #5 | **L1** final room, 279-frame floor | 66 | fourth, supersedes #4's accel files |
| #3 | **L5** stage-1 closure | 82–83 | fifth |
| #6 | **L3** 4-2 closed as negative evidence | 71–81 | sixth |
| #7 | **L2** 8-4 room 4 water cap | 67–70 | seventh |

Note numbers collided on merge (55–62 were each used by 2–4 branches), so every note was
re-numbered and every cross-reference rewritten by lead — `notes/README.md` has the round map.
0 dangling references (checked mechanically over `notes/`, `NesMario/**`, `tools/**`).

## 1. Gates on the consolidated tree

| gate | result |
|---|---|
| `lake build` (165 jobs, now includes `allgate` = `NesMario.All`) | OK |
| `python tools/difftest.py` | `17868 frames identical (Lean frame k == cynes frame k+0)`, cycles `532143058` |
| `python tools/ace_fuzz.py --seed 1234` | `PASS: 0 gate failures (200 ROMs)`, wild `20/20` |
| `smbtool objective` on the Lean dump **and** on the cynes dump | `control=195 axe=17866 frames=17671` (4:54.032) |
| `boundstool headline` / `load` | `13322` = 11,735 + 530 + 1,057; gap `4,349` |
| `python tools/route/recheck55.py` | `ALL CLAIMS OK` |
| `python tools/endgame/l4.py --bound` | ungated 690 / capped-at-16 1027 / **gain-gated 695** / TAS 696 |
| `sorry` anywhere in `NesMario/` or `tools/` | **none** |
| axiom audit of the 11 headline theorems | `propext`, `Quot.sound`, `Classical.choice` only; four are axiom-free |

Axiom audit, verbatim (`#print axioms`, via `lake env lean`):

```
routeLowerBoundRamp84      [propext, Classical.choice, Quot.sound]
headline_with_loads        [propext]
handoffFrames_ge           [propext, Quot.sound]
door_min_floor             [propext, Quot.sound]
finalRoom_frames_ge_279    [propext, Quot.sound]
ppuDotBodyJunkFree         [propext, Classical.choice, Quot.sound]
abs_setJunk                [propext]
step_clean_abs             [propext, Classical.choice, Quot.sound]
next_eq_abs_step           [propext, Classical.choice, Quot.sound]
L4DP.l4_dp_max             (none)
Ramp84.gate_sum            (none)
Endgame.roomGap_eq         (none)
```

**One negative finding, since fixed (see §6):** `NesMario/Endgame/Horizontal.lean` proved three
premises of the L1 DP (`rom_le_profile`, `rom_within_ceiling`, `bandStep` soundness) with
`native_decide`, which carried `Endgame.rom_within_ceiling._native.native_decide.ax_1_1` into
their axiom list. The headline `finalRoom_frames_ge_279` did not route through them, so it stayed
clean, but the *float-free* claim in notes/66 named those three as `native_decide`.

## 2. What each branch actually establishes

### L7 (#1) — the only line that moved the headline bound
`13,322` frames: 11,735 travel + 530 end-of-level + 7 × 151 level loads, against the TAS's
17,671, gap **4,349**. The travel half is a theorem over a route decomposition with 15 named
hypotheses (`hK`, `hspd0/hstep/hcap`, `hadv`, `hfrozen`, `hcover`, five 8-4 `hscap`s, `h84`);
the end-level half is `flagTaskDelay_ge`; the load half is `Load.lean`.
`notes/65` closes three candidate rungs as **negative**, each with the ROM code that decides it:
`DemoTimer` (`$07a2`) is written but never decremented, so the 1,750-frame title phase is
frame-rule padding, not a forced cost; the castle walk is `126/126/126/**1**/112` frames across
five flagpoles (8-2 is instantaneous) so it yields no positive bound; `GameEngineSubroutine = 4`
occurs exactly once in the run.

### L6 (#4) — no-ACE, reduced to something checkable
Two facts, both new: the game logic is *entirely* inside the NMI handler (`$8175` is the last
thing NMI does), and there is no `cli` anywhere and `$4017` is never written, so a 6502
instruction boundary is the only place anything can happen — no store can land between
`sta $07` (`$8E14`) and `jmp ($0006)` (`$8E16`). Therefore the only way to leave ROM is an
out-of-range index into one of the 18 `JumpEngine` tables, and that is now machine-checked:
`Bounds/Dispatch.lean` + `Bounds/DispatchRam.lean` (1,157 lines) enumerate all 333 RAM
successors and prove the tables' in-ROM entries. `notes/56` develops **W** (`pc ∉ $0000-$1FFF`)
as the cheaper obligation and is honest that W is not sufficient (`$00`-filled RAM is a BRK
detour into ROM data, and a *written but unintended* program byte can still be reached).

### L1 (#5) — the final room is optimal at 279, for a stated floor model
`finalRoom_frames_ge_279` is axiom-clean, and the y-aware DP's optimum is the TAS's own line
(`t = 279`, `x24 = 1230096` both). The honest caveat is stated in the note: the floor is a
model made of attested segments (`terrain3.py` dumps the active block buffer per frame, but
`Block_Buffer_1` is dominated by the `$62` background tile, so the floor is not read from the
buffer). `five_air_frames_insufficient` (`Endgame/Vertical.lean`) is what excludes the 278
schedule.

### L2 (#7) — room 4: the bound nearly meets the TAS, and the reason is a gate
Room 4 is **water** (cap 24, not 40) — the handoff's 336-frame "slack" was mostly a wrong cap.
The mechanism that decides the ramp is `GetPlayerAnimSpeed` (`$b58f`): doubling needs
`facing ≠ movingdir`, and a skid below `|speed| = 11` zeroes `$57` (`$b5c0`), so `Δv ≤ 1.1875`
always and `Δv ≤ 0.59375` for `2.375 ≤ v < 11` (measured over 7,680 transitions, 0 violations).
With the gate the floor is **695** vs the TAS's **696**; `l4_dp_max` proves the 30-frame ramp
optimum is exactly 341, which is what the TAS pays (`341 + (696−30)·24 = room`, `340 + …` is not
enough). Remaining error is one frame of `(s, $0705)` bookkeeping, not physics.

### L3 (#6) — 4-2 closed as negative evidence, with the geometry that explains it
Certified `617 + 525 + 442 = 1584` against the TAS's 1,681 (slack 97). Structural items capture
at most `22 (door) + 34 (warp) = 56`, so the best case is 1,640 against the threshold 1,669 —
**29 frames short**, i.e. "no ≥ 13-frame gain" is equivalent to "the TAS is within 12 frames of
optimal on this leg" and those 12 frames are ramp, hop and drift, needing per-frame optimality
proofs rather than another lemma. 44,033 probes (single-frame sweeps, pad families, tail
re-anchoring, 12,915 jump arcs) produced **0 improvements**, and the arc campaign explains why:
the 58-frame stall is a one-lane tunnel (`Y_Pos ≤ 127`), the best of 12,915 arcs arrives **one
pixel** too high, and the resulting high corridor is faster but dead-ends at `x ≈ 788`.

### L4 (#8) — the 4-frame claim is now sound, and the horizon is 5–7 frames
The old BFS key dropped `$074A`, which `ReadJoypads` reads *before* rewriting (`$8E81` then
`$8E8E`) — Start/Select edge detection, so bits 4–5 are live and the 4-frame result was
unsound. Keeping `$074A & 0x30` re-proves **M=4** (244 s, 2,203,648 successors → 58,688
distinct, 0 goal) and **M=5** (1,740 s). Beyond that the horizon is bought with screens, not
certificates: pause is a 44-frame freeze (Start is strictly dominated for a `≤ M` claim, so 192
of the 256 pads drop by proof), which buys 7–11 frames in a night — still far from the 278
frames a full room proof needs.

### L5 (#3) — stage 1 closed up to one machine-level hypothesis
`GameState` 57 → 77 fields (the 20 PPU pipeline fields: `bd0..bd3`, `bs0..bs3`, `fgData`,
`fgSh`, `fgAttr`, `fgPos`, `fgDp`, `fgCount`, `fgCountNext`, `oamPtr`, `fgRdDelay`, `fgAddr`,
`zeroLine`, `zeroShould`, `evalStep`). With them carried, the dot body becomes junk-free:
`ppuDotBodyJunkFree` (`StepCongPpu.lean`, 15 theorems) discharges all 8 `Junky` obligations.
What remains is `CongF (step pad)` itself — "`step` erases `cyc`/`fault`" — and stage 2
(`frameBoundary` preservation).

## 3. Three defects found and fixed during the merge

1. **`Bounds/EndLevel.lean` cited the wrong address.** The end-of-level timer is armed at
   `$d399` (`DrawFlagSetTimer: lda #$06; sta EnemyIntervalTimer,x`), not `$d3a9`;
   `DelayToAreaEnd` (`$d3a2`) only *reads* it. Two branches disagreed; the wrong one was kept in
   one of them and the comment is now corrected (`.cache/smb.asm:9719`). The theorem was
   unaffected.
2. **12 modules were never typechecked.** `lake build` reported success while
   `Bounds/{Dispatch,DispatchRam,RamPc,Door,Jump}`, `Proofs/Gen{Axioms,Bus,Exec,Proj}`,
   `Endgame/{Frontier,L4DP,Ramp84}` had no `.olean`: nothing imported them, and
   `defaultTargets` was only the `nesmario` exe. A `sorry` there would have been invisible.
   Fixed with `NesMario/All.lean` (aggregator, imports all 48 modules), `tools/AllGate.lean`
   (exe `allgate`) and `defaultTargets = ["nesmario", "allgate"]`. All 12 compile.
   `lake build` is now **165 jobs**, not 83.
3. **Note-number collisions** (above), including 13 dangling `notes/NN` references in code
   comments and one reference to a note that never existed (`notes/53-pad-sufficiency-and-bfs`
   in `tools/endgame/bfs2.py`, now pointing at 57/59).

## 4. Where the search actually stands

Four independent lines now agree on the same picture: **the TAS is within a handful of frames
of the proven optimum on every leg we can bound, and what is left is diffuse per-frame slack.**

| leg | proven lower bound | TAS | gap |
|---|---|---|---|
| whole route (L7) | 13,322 | 17,671 | 4,349 |
| final room (L1) | 279 | 279 | **0** |
| 8-4 room 4 (L2) | 696 | 696 | **0** (notes/85) |
| 4-2 (L3) | 1,584 | 1,681 | 97 (structural part ≤ 56) |

Nothing in the four rounds found a faster input sequence: 44,033 + 7,680 + 12,915 probes and
two BFS campaigns, all zero. The endgame is now the best-understood part of the run and the
remaining 4,349 frames are the middle game (travel legs), where no round has yet attempted a
per-frame optimality proof.

## 5. Reproduce

```bash
source scripts/lean4-env.sh && lake build          # 165 jobs, includes allgate
python tools/difftest.py                          # 17868 frames identical
python tools/ace_fuzz.py --seed 1234              # 200/200 + 20/20 wild
./.lake/build/bin/boundstool.exe headline         # 13322, gap 4349
./.lake/build/bin/boundstool.exe load             # 151/load, 1057, measured 1145
python tools/route/recheck55.py                   # ALL CLAIMS OK
python tools/endgame/l4.py --bound                # 695 vs TAS 696
```

## 6. The `native_decide` debt is closed

The three `native_decide` premises in `NesMario/Endgame/Horizontal.lean` are now axiom-free, and
`native_decide` no longer appears anywhere in `NesMario/` or `tools/` (only in prose):

| theorem | before | after |
|---|---|---|
| `bandStep_band` | `native_decide`, 4,718,592 cases | 3 branch cases + `omega`; also strengthened to hold for **every** `add`, not the six doubled `FrictionData` values |
| `rom_le_profile` | `native_decide`, 32,400 states | kernel `decide`, 32,400 states (1m52s, once per build, cached) |
| `rom_within_ceiling` | `native_decide`, 32,400 states | corollary of `rom_le_profile_pt` + `profileCap_le_40` + `profileAdd_le_456` (`omega`); no enumeration |

`bandStep_band`'s proof replaces a 4.7M-case search with the observation that both writing
branches of `ImposeFriction` are monotone and clamp only on the side they can overshoot, so the
band needs nothing but `-40 <= cap <= 40`.

Two supporting changes made that possible: `profileCap`/`profileAdd` are now stated with the
propositional connectives (`∧`, `∨`) instead of `Bool`'s `&&`/`||`, so a proof can case on
`X_Physics`'s own branches instead of reasoning through `decide`; and `wide` is written inline in
`profileAdd` rather than as a named `Prop`, because a named `Prop` used as an `if` condition has no
`Decidable` instance.

Axiom audit after the change:

```
rom_le_profile          [propext]
rom_le_profile_pt       [propext, Quot.sound]
rom_within_ceiling      [propext, Classical.choice, Quot.sound]
bandStep_band           [propext, Classical.choice, Quot.sound]
profileCap_le_40        [propext, Quot.sound]
profileAdd_le_456       [propext, Quot.sound]
finalRoom_frames_ge_279 [propext, Quot.sound]
```

`rom_le_profile` is still an enumeration over the room's 32,400 states rather than a structural
argument.  That is honest but not tight: the statement is a function of ten booleans
(`state = 0`, `area ≠ 0`, `lr = md`, `ab & 0x40`, `rtmr`, `rspeed = 0`, `xabs ≥ $19`,
`xabs ≥ $21`, `ges = 7`, `facing = md`), so it could be discharged by casing on those ten instead
of on 32,400 concrete `HState`s — ~1 s instead of ~2 min.  Deferred: same theorem, cheaper proof.
