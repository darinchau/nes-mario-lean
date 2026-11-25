# 59 Pause-free alphabet: the game-time ladder to 9 frames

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

`terminal expands = 64·|R_{M-2}|`. Before the counter fix committed with this note, `bfs2`
printed `256·|R_{M-2}|` for these runs: the expansion counter was a display bug, the run
itself used 64 pads. `m10`-`m12` are being measured with the corrected counter.

All rungs report `0 goal, x24max=1229456`, i.e. no terminal state has
`OperMode == 2 && WorldNumber == 7`. Frontier growth is 2.0-2.4x per frame, the same shape as
notes/58, but the constant is ~13x smaller than the 256-pad run at the same depth
(`|R_5|` 7 872 vs 149 888 at `M=6`; `|R_6|` 31 200 vs 338 080 at `M=7`), and the per-frame cost
`64·|R_{m-1}|` is 4x cheaper than `256·|R_{m-1}|` on top of that.

The wall-clock difference is the headline: `M=5` is 38 s at 64 pads and 2 558 s at 256 pads
(same key, same claim about a different alphabet), and the 9-frame rung costs less than the
7-frame rung did with the full alphabet.

## 3 What the pause-free search does and does not prove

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
goal check within 9 frames), the 64-pad ladder is a **screen**: it is what you run to decide
whether a deeper 256-pad certificate is worth starting, and it is where a positive hit would
be found first.

## 4 Experiments that try to *keep* the pads (`--key pause`, `--drop-frozen`)

The 64-pad ladder throws away 192 pads. Two opt-in experiments try to keep them and get the
same collapse from the key side instead (both in `tools/endgame/`, both off by default):

- `--key pause` = `dir` + zeroing the **37 savestate bytes** a pause span can move. Measured
  over all 32 window states, 1 vs 8 frames of held pause differ in at most 35 and at most 37
  distinct offsets: 18 in RAM (`$0000, $00F1, $00FA, $01F7-$01F8, $06FC, $074A, $0777,
  $07A7-$07AD, $07B2, $07BB, $07C6`) and 19 emulator-internal (PPU/APU/CPU).
- `--drop-frozen` = skip a successor whose non-drift bytes equal its parent's
  (`common.frozen_copy`), i.e. a pad that only paused. It is verified on the pause cycle:
  `[Start] -> [Start, idle]` and `[Start, idle] -> [Start, idle, idle]` are drift-only, while
  `[Start] ->` the un-paused parent is not (the first Start frame still runs the game loop).
- Measured at the terminal levels, the pause key merges the last frames' successors hard:
  `M=3` terminal 3 328 successors -> 44 distinct keys, `M=2` 256 -> 13. With the *full* key they
  are 256/3 328 
distinct. So nearly every pad at the end of the room only moves counters, sound and
  sprite state, not the player.
- What this does **not** show: those 37 bytes are not inert. Several of them (`$0000`, `$01F7`,
  `$01F8`, `$0777`) are also pad-sensitive in the same frames, so the pause key merges states
  that differ for reasons other than pausing. It is a candidate for `keycheck`, not a sound
  key, and the ladder above still uses `dir` (notes/58).

## 5 Where this goes next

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
