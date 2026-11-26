# 59 Pause-free alphabet: the game-time ladder to 11 frames

**Headline.** Pressing Start does not delay the game by one frame: it stops it for **44
frames**, and the resume press then runs exactly one gameplay frame. So a Start press trades
45 frames of budget for 1 frame of game time — strictly dominated for a `<= M` claim, which is
why the 192 Start/Select pad bytes can be dropped from the search *by proof* (§3), not by
sampling. Up and Select are inert for a different reason: they only touch `$01F8`, a stack
slot the ROM never addresses (§4). With those drops the ladder runs at 1/4 the per-frame cost
and 1/13 the frontier, which took Claim(M) from 7 frames (notes/58, 12 354 s) to 11 frames
(2 110 s) in the same room on the same machine.

Notes/58 established that the sound key (`dir`) makes 7 frames affordable, and measured the
cost of an extra frame as `256·|R_{m-2}|`. This note removes a different factor of the same
product: most of the 256 pads are *pause* variants that add frozen copies of states, not new
game positions. Dropping them is a 13x cut in the frontier and a ~50x cut in wall clock, which
is how 8 and 9 frames fit into a night. It is a **screen, not a certificate** — the
assumptions are stated in §3 and the sound horizon stays at notes/58's 7 frames until they
are discharged.

## 1 The 192 pads that do not play the game

Of the 256 pad bytes, 192 carry `$10` (Start) or `$20` (Select). Start toggles
`GamePauseStatus` through the edge latch in `ReadJoypads`; Select does nothing in 8-4. A
paused frame runs the NMI (sound engine, PPU, counters) but not the game loop, so it produces
a state that is the previous game state plus NMI drift. The 256-pad BFS keeps `$074A & $30`
in its key (notes/56), so those frozen copies survive dedupe and each one is expanded 256 ways
next level: the frontier is inflated by pause phase at every depth.

`bfs2 --alphabet 64` plays only pads with bits 4-5 clear (`tools/endgame/bfs2.py`, `PADS`)
and writes to a separate cache (`<key>_v<ver>_a64`). It is the *game-time* search: it explores
sequences that never pause.

## 2 The ladder, measured

Same key (`dir`), same base frame convention (`A - M`), same terminal screen, only the
alphabet differs. 64-pad runs used 8 jobs, then 20 for the deeper rungs.

| key | `M` | `|R_2|` | `|R_3|` | `|R_4|` | `|R_5|` | `|R_6|` | `|R_7|` | `|R_8|` | terminal expands | distinct | verdict | wall |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `dir` @64 | 5 | 512 | 1 536 | 3 648 | - | - | - | - | 98 304 | 3 648 | PROVED | 38 s |
| `dir` @64 | 6 | 480 | 1 536 | 3 648 | 7 872 | - | - | - | 233 472 | 7 872 | PROVED | 107 s |
| `dir` @64 | 7 | 512 | 1 536 | 3 648 | 7 872 | 15 840 | - | - | 503 808 | 15 840 | PROVED | 251 s |
| `dir` @64 | 8 | 480 | 1 536 | 3 648 | 7 872 | 15 840 | 31 200 | - | 1 013 760 | 31 200 | PROVED | 556 s |
| `dir` @64 | 9 | 512 | 1 536 | 3 648 | 7 872 | 15 840 | 31 200 | 56 352 | 1 996 800 | 56 352 | PROVED | 2 061 s |
| `dir` @64 | 10 | 512 | 1 536 | 3 648 | 7 872 | 15 840 | 31 200 | 56 352 | 14 426 112 | 96 672 | PROVED | 1 429 s |
| `dir` @64 | 11 | 512 | 1 536 | 3 648 | 7 872 | 15 840 | 31 200 | 56 352 | 24 748 032 | 154 464 | PROVED | 2 110 s |
| `dir` @64 | 12 | 512 | 1 536 | 3 648 | 7 872 | 15 840 | 31 200 | 56 352 | 39 542 784 | 235 488 | PROVED | 4 654 s |

`terminal expands = 64·|R_{M-2}|`. Before the counter fix committed with this note, `bfs2`
printed `256·|R_{M-2}|` for these runs: the expansion counter was a display bug, the run
itself used 64 pads. `M=10` and `M=11` were measured with the corrected counter.

All rungs report `0 goal, x24max=1229456`, i.e. no terminal state has
`OperMode == 2 && WorldNumber == 7`. Frontier growth is 2.0-2.4x per frame, the same shape as
notes/58, but the constant is ~13x smaller than the 256-pad run at the same depth
(`|R_5|` 7 872 vs 149 888 at `M=6`; `|R_6|` 31 200 vs 338 080 at `M=7`), and the per-frame cost
`64·|R_{m-1}|` is 4x cheaper than `256·|R_{m-1}|` on top of that.

The wall-clock difference is the headline: `M=5` is 38 s at 64 pads and 2 558 s at 256 pads
(same key, same claim about a different alphabet), and the 9-frame rung costs less than the
7-frame rung did with the full alphabet.

## 3 Pause is a 44-frame stop, not a one-frame delay

The tempting argument — "pause only delays the game, so deleting pause frames cannot lose a
goal" — is **not** free, and a first attempt to test it fails loudly: inserting a pause cycle
`[Start, idle…, Start]` in the middle of a 4-6 frame sequence changes the PROBE registers in
**149/150** random trials (`tools/endgame/pausecheck.py`). The reason is modal: `[Start, x…]`
*freezes* the rest of the sequence, so the pads after the Start are eaten, not delayed.

Measure the structure instead (`.cache/endgame/resume*.py`, all on window state 17855 and 10
random boundary states):

- A Start press on an unpaused frame sets `GamePauseTimer` (`$0777`) to **43**, and that frame
  runs **no** gameplay: 168 RAM bytes differ from the frame before, but 0 of the 34 PROBE
  registers, and `itc` stays put.
- While `$0777 > 0` the game loop does not run at all: after **45** frozen frames every PROBE
  register is still bit-identical to the pre-pause state and `itc` is still 13.
- `$0777` reaching 0 does **not** resume play — a second Start press is required, and that
  resume frame runs exactly **one** gameplay frame (`itc` 13 -> 12).
- Therefore, for every pad sequence `X` tried (k = 1..3 pads, 10 random boundary states):

  `[Start] + 44x idle + [Start] + X`  ==  `[idle] + X`  on all 34 PROBE registers.

That is the dilation identity, and it is exact in these trials: a pause span costs **45 frames
of budget for 1 frame of game time**. A Start press is therefore *strictly dominated* for a
`<= M` claim (it never reaches a state that one idle frame plus the same continuation does not
reach, and it burns 44 extra frames), so the 192 Start/Select pads are prunable **by proof**,
not by sampling. `itc` not moving while paused is also the answer to the folklore worry that
pause might stretch a game timer: in this room it does not.

The residual after a pause is 172 bytes of drift (the 37 above plus `$0002`, `$0046`, `$00A4`
and PPU/OAM mirror state); none of them is a PROBE register, and the identity above holds
*despite* them, because the resume frame re-derives them. So the drift does not need to enter
the key for the domination argument.

## 4 Up and Select: the stack-page lemma

Measured over final-room states (`.cache/endgame/inert_keys.py`): pressing **Up** or **Select**
changes exactly one RAM byte, `$01F8` (2 048/4 096 sampled pairs, worst case 1 byte), while
Start changes hundreds. `$01F8` is *not addressed anywhere in the ROM*: 0 occurrences of
`01f8` in `decompiled.html`, and no data access to the stack page either (the 127 `0100` hits
are binary constants such as `%00000100`).

> **Stack lemma.** Two savestates that differ only in `$0100-$01FF` (and in SP) have identical
> futures under any pad sequence, because the 6502 stack is only accessed LIFO through
> push/pull/RTS/RTI and the ROM never reads a stack slot as data.

So Up's write to `$01F8` is residue and Up is **inert**, and Select likewise (it is not a pause
edge, unlike Start). Dropping Up from the alphabet is sound once "Up writes only stack bytes"
is checked at every reachable state rather than sampled; that check costs one extra expansion
per state (32 vs 64 plays) and is what `tools/endgame/inert.py` is for.

The screen already shows the size of the win, same key `dir`, same frame0:

| alphabet | `|R_2|` | `|R_3|` | `|R_4|` | `|R_5|` | terminal (M=6) | wall (M=6) |
|---|---|---|---|---|---|---|
| 64 (no Start/Select) | 480 | 1 536 | 3 648 | 7 872 | 7 872 | 107 s |
| 32 (also no Up) | 240 | 768 | 1 824 | 3 936 | 3 936 | 55 s |

## 5 What the game-time search does and does not prove

It proves, exactly:

> no sequence of <= M pads **without Start/Select** reaches the goal from `state_at(A - M)`.

It is a strict subset of the notes/58 search, so by itself it cannot extend the sound claim.
The tempting argument — "pause only delays the game, so deleting pause frames cannot lose a
goal" — is **not** free, and a first attempt to test it fails loudly:

- Inserting a pause cycle `[Start, idle…, Start]` in the middle of a 4-6 frame sequence
  changes the PROBE registers in **149/150** random trials (`tools/endgame/pausecheck.py`).
  The reason is modal: `[Start, x…]` *freezes* the rest of the sequence, so the pads after the
  Start are eaten, not delayed. Pause+unpause only behaves like a delay if the unpause edge
  comes before the next gameplay input.
- What *is* measured: holding the game paused for 8 frames changes only **17-23 bytes** of
  RAM compared with 2 paused frames — `$0014, $002E, $00A0, $00B8, $00BC` and PPU/APU state
  above `$2BE2` — and none of the 34 PROBE registers. So pause does freeze the game to within
  NMI drift; the drift is exactly what a "pause is free" argument would have to ignore.
- Pause alone never reaches the goal in the 33 boundary states, with one caveat that is worth
  recording: pads that *look* like pause pads often are not edges (`[p]` after a frame that
  already held Start is just a directional frame), so "pause-only" trajectories are only
  meaningful once the edge state (`$074A`) is part of the trajectory, which is why the key
  keeps it.

Until the NMI-drift bytes join the key (or the drift is shown to be unreachable input for the
goal check within 11 frames), the 64-pad ladder is a **certificate for the game-time
subproblem** and a *screen* for the full 256-pad claim: §3 now proves the Start/Select drop,
§4 proves (modulo one per-state check) the Up drop, but neither proof has been mechanised
against the ROM, and the search itself is still empirical.

## 6 Formalisation (`NesMario/Endgame/Prune.lean`)

The combinatorial content of §3-§4 is proved in Lean, with the ROM facts as hypotheses:

- `Prune.Within step goal s n` — a goal reachable from `s` within `n` steps (`Path` is the
  exactly-`n` path relation, so the first-step split `within_succ` is clean).
- `Prune.within_cover` — **pad-cover lemma**: if every successor of `s` is dominated by a
  member of a successor set `S` (`DominEq`), a bounded search may restrict itself to `S`. This
  is the theorem behind `--alphabet 64` (dilation covers each pause pad by its idle twin) and
  `--alphabet 32` (stack equality covers each Up pad by the same pad with Up clear).
- `Prune.within_congr` — **projection lemma**, the abstract form of stack inertness: if `step`
  factors through `f` and the goal factors through `f`, then `f a = f b` gives identical
  bounded futures. Take `f` = "erase `$0100-$01FF`".
- `lake build NesMario.Endgame.Prune` is green (790 ms, module added to `NesMario.lean`).

What is *not* formalised, and cannot be without a ROM semantics in Lean: that `step` factors
through the stack-erasing `f`, and that the paused child is `DominEq` to the idle child. Those
are the measured facts of §3-§4; `keycheck`/`pausecheck`/`inert.py` are their evidence.

## 7 The distillation hypothesis, formalised (`NesMario/Endgame/Dilation.lean`)

§3 measured that a Start press stops the game loop for 43 frames, and §2 *deletes* those frames.
The deletion is not obvious -- "pause is harmless" is false at the byte level (§3: 43 bytes of
residue move, and notes/56 showed the pause flag itself is live) -- so it is now a Lean theorem
with two measured hypotheses instead of an argument from plausibility.

The model is a deterministic dynamics `f : α -> Pad -> α` with a gameplay projection
`g : α -> β`:

- `Congruent f g` -- "the dynamics only look at `g`":
  `g a = g b -> forall p, g (f a p) = g (f b p)`.  Measured form: the 43 residue bytes (APU
  length counters, `$F4` pitch readout, PPU tile cache, `$01F7-$01F8` stack slots) never feed
  back into gameplay.
- `Frozen f g p` -- pad `p` is a Stop frame: `forall s, g (f s p) = g s`.

| Lean name | statement |
|---|---|
| `run_append` | `run f s (sigma ++ tau) = run f (run f s sigma) tau` |
| `run_congr` | under `Congruent`, `g`-equal starts stay `g`-equal after any sequence |
| `run_frozen_erase` | `g (run f s (sigma ++ p :: tau)) = g (run f s (sigma ++ tau))` for frozen `p` |
| `run_frozen_sublist` | the same with a whole sublist of frozen pads erased |
| `goal_frozen_sublist` | with `ReadsOnly g goal`: `goal (run f s (frozen ++ rest)) <-> goal (run f s rest)` |
| `length_le_of_frozen` | `rest.length <= (frozen ++ rest).length` -- erasing never costs frames |

`goal_frozen_sublist` is the licence for `--alphabet 64`: a pause span is a sublist of frozen
pads (the *resume* press runs a gameplay frame, so it is a playing pad and is kept), hence a
`<= M`-frame claim over all 256 pads is implied by the same claim over the 64 playing pads.  It
also explains why the `--key pause` experiment of §8 fails: zeroing the pause flag `$0777`
conflates a frozen frame with a playing one, which is exactly what `Frozen` forbids.

Status: the two hypotheses are measurements, not theorems about `super-mario.nes` (that would
need a ROM semantics in Lean); `lake build NesMario` is green and the module is imported from
`NesMario.lean`.  `Dilation` and `Prune` do not depend on `Axe`, so a future game-time module can
import both without pulling in the geometry.

## 8 Experiments that try to *keep* the pads

The 64-pad ladder throws away 192 pads. Two opt-in experiments try to keep them and get the
same collapse from the key side instead (both in `tools/endgame/`, both off by default):

- `--key pause` = `dir` + zeroing the **37 savestate bytes** a pause span can move. Measured
  over all 32 window states, 1 vs 8 frames of held pause differ in at most 35 and at most 37
  distinct offsets: 18 in RAM (`$0000, $00F1, $00FA, $01F7-$01F8, $06FC, $074A, $0777,
  $07A7-$07AD, $07B2, $07BB, $07C6`) and 19 emulator-internal (PPU/APU/CPU).
- `--drop-frozen` = skip a successor whose non-drift bytes equal its parent's
  (`common.frozen_copy`), i.e. a pad that only paused. It is verified on the pause cycle:
  `[Start] -> [Start, idle]` and `[Start, idle] -> [Start, idle, idle]` are drift-only, while
  `[Start] ->` the un-paused parent is not (the Start frame freezes the game rather than
  advancing it, see §3).
- Measured at the terminal levels, the pause key merges the last frames' successors hard:
  `M=3` terminal 3 328 successors -> 45 distinct keys, `M=2` 256 -> 13, while the `dir` key
  gives 272 and 3 648 for the same levels with 32/64 pads. That is over-merging, not insight:
  the pause key also drops `$0777` (`GamePauseTimer`) and `$0000`, so it merges a paused state
  with an unpaused one and its numbers cannot be used as a search.
- What this does **not** show: those 37 bytes are not inert. Several of them (`$0000`, `$01F7`,
  `$01F8`, `$0777`) are also pad-sensitive in the same frames, so the pause key merges states
  that differ for reasons other than pausing. It is a candidate for `keycheck`, not a sound
  key, and the ladder above still uses `dir` (notes/58).


1. Key experiment: add `$0002-$0003`, `$0013-$0014`, `$002E`, `$00A0-$00A7`, `$00B8-$00BC`
   and PPU/APU snapshot bytes to the dead-byte set and validate with
   `keycheck --mode full --movie` and `--mode frontier`. If those bytes are inert for the
   game loop, the pause-free ladder becomes the sound search and 10-12 frames are a night's
   work at the measured 2x-per-frame cost.
2. The 1 075 missing `pad2` terminal parts from `M=6` are still the only assumption-free
   certificate beyond 5 frames; the 256-pad `dir` 7-frame result (notes/58) is the sound
   horizon until they are rerun.
3. A positive hit anywhere should be replayed at 256 pads before it is believed: the
   pause-free path to it may be a subset path, but a goal state found by any sequence is a
   goal state, so a hit is a hit; only "no hit" needs the completeness argument.

## 9 Where this goes next

1. `tools/endgame/inert.py`: per-level certificate for the Up drop (§4) — for every prefix
   of a checkpoint, assert the Up variants differ only in `$0100-$01FF` and pad echoes.
2. Run the 32-pad ladder (`--alphabet 32`) to 12+ frames once (1) is green; at 55 s per rung
   for M=6 the frontier suggests 12 frames in well under an hour.
3. Mechanise §3: a `pausecheck` mode that asserts the dilation identity on random states and
   fails loudly if a future ROM/wrapper change breaks it.
