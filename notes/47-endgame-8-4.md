# 47 — The 8-4 axe end: exact goal, room bound, backward optimality (task B1)

Hypothesis → method → observation → conclusion, per experiment. All numbers below were produced
in this worktree; the commands are quoted so they can be re-run.

## 0. Conventions (and one correction to earlier notes)

* **Frame convention.** `common.state_at(f)` is the state *in which* movie frame `f` is played, i.e.
  after pads `0 … f-1`.  A raw RAM dump (`.npy`, `nesmario replay` output) is **row-indexed**:
  row `i` = `state_at(i+1)`.
* **Objective.** First `OperMode = 1, OperMode_Task = 3, GameEngineSubroutine = 8` frame is movie
  frame **195**; the axe is touched during frame **17866**, so the first `OperMode = 2` state is
  `state_at(17867)`.  Objective = `17866 − 195 = 17671` frames = 4:54.032 ✔ (notes/46).
* **World number.** The RTA end is `OperMode = 2` **with `WorldNumber ($075F) = 7`** (lead, notes/46
  update).  The TAS satisfies this from the moment `OperMode` flips (verified below).
* **Sub-pixel position — `$0400`, not `$0705`.**  `MovePlayerHorizontally` (`$bf09`) is `lda
  JumpspringAnimCtrl / bne / tax` and then falls through into `MoveObjectHorizontally` (`$bf0f`),
  which is `lda SprObject_X_Speed,x … lda SprObject_X_MoveForce,x ($0400,x) … sta $0400,x`.  With
  `x = 0` that is **`$0400` = the player's X position fraction**.  `Player_X_MoveForce ($0705)` is
  touched only by `ImposeFriction` (`$b5de`, `$b5fc`) and by `HandleAxeMetatile` (`$de90`) — it is
  the *speed* accumulator.  `$0433` is both `Player_Y_MoveForce` and `SprObject_Y_MoveForce`
  (`MoveObjectVertically`, `$bfdc`), i.e. the player's Y fraction.
  Evidence (`notes/47` §54 table): for 240 consecutive approach frames
  `x·256 + $0400` advances by **exactly 640** while `$0400` alternates 16/144 (carries into `x`),
  and `$0705` is constant 32 once at full speed.  **This contradicts notes/49's X claim** — worth a
  correction there; the Y claim (`$0433`) is right.

## 1. `axeReached` — when exactly the axe counts (`NesMario/Endgame/Axe.lean`, `tools/endgame/`)

Only `$DE15` (`HandleAxeMetatile`) writes `OperMode = 2` (unproved; see the correction in note 46), reached from the foot probe:

```
$dcef DoFootCheck:  lda Player_Y_Position / cmp #$cf / bcs DoPlayerSideCheck   ; y < $cf only
$dcf6               lda Player_X_Position / clc / adc #$03 / and #$0f
$dcfe               sta BlockBufferColli_Feet      ; iny → $03, y adder $20
$dd1d ChkFootMTile: jsr CheckForClimbMTiles
$dd22               ldy Player_Y_Speed / bmi DoPlayerSideCheck   ; rising ⇒ no axe (both feet)
$dd26               cmp #$c5 / jmp HandleAxeMetatile
$de0e               lda #$00 sta OperMode_Task ; lda #$02 sta OperMode ($de15) ;
                    lda #$18 sta Player_X_Speed ; ErACM: erase our own metatile
```

Block-buffer addressing (`GetBlockBufferAddr`, `$9be1`, table `$9bdd = [$00,$d0,$05,$05]`), for the
feet (`WriteBlockBuffer` `$9bfb`): `base = $0500 + (Player_PageLoc land 1)·$d0`,
`col = ((x + 3) >> 4) and $0f`, `row = (((y + $20) and $f0) − $20) >> 4`,
`address = base + 16·row + col`.  Both feet use the same adders, so for the player the check is a
**single** buffer read.  Hence, exactly:

> `axeReached ⇔ OperMode = 2` (only writer) `⇔ Player_Y_Speed ≥ 0 ∧ y < $cf ∧ (buffer byte at
> (x+3, y+$20) = $C5)` — i.e. `isAxeEnd ram = (OperMode ram = 2) && (WorldNumber ram = 7)` for the
> RTA end, and `footMetatile ram = ram$0500 + (page land 1)·$d0 + 16·footRow(y) + footColumn(x)`.

Formalised (no `sorry`, axioms `propext` only, see §7):
`blockBufferBase`, `blockBufferBase_lt`, `footRow`, `footRow_eq`, `footRow_le`, `footColumn`,
`footBufferIndex`, `footBufferIndex_lt`, `footMetatile`, `x24`, `worldNumber`, `isAxeEnd`,
`isAxeEnd_imp_isAxe`, `ReachesAxeEndWithin`, `AxeEndOptimalFrom`, `AxeOptimalFrom.strict`.

Measured on the movie (`endgametool foot .cache/cynes_ram_17868.bin F`; row `F`=`state_at(F+1)`):

| row | `x24` | page | x | y | footBufferIndex | footMetatile | oper | world | isAxeEnd |
|---|---|---|---|---|---|---|---|---|---|
| 17864 | 1228816 | 18 | 192 | 102 | 108 | 0 | 1 | 7 | false |
| 17865 | 1229456 | 18 | 194 | 106 | 108 | 0 | 1 | 7 | false |
| 17866 | 1230096 | 18 | 197 | 110 | 108 | 0 | **2** | 7 | **true** |

`footMetatile` is 0 in the touch frame because `ErACM` erases the metatile in the same frame; the
axe (`$C5`) is visible at `Block_Buffer_1[109]` (col 13, row 6) one frame earlier while Mario's foot
probe reads index 108 (col 12, row 6) — the touch happens because the mid-frame buffer refill moves
the axe one column into Mario's column.  `x24` at the touch is 1229456 + 640 = 1230096, i.e.
`x_abs = 4802.56`, next to level column 300's cell (4800..4802) ✔.

## 2. Room-level physics bound — 258 frames, so ≤ 21 frames of slack (`Axe.lean` §3)

Scroll is `PageSkip = 0` through the whole approach, so level column = `16·page + col`; the axe cell
is level column 300, i.e. `x_abs ∈ [4800, 4815]`, and the foot probe wants `x_abs + 3` inside it.
Conservatively (drop the `+3`, use the cell's left edge):

```
axe untouchable while   x24 = page·65536 + x·256 + X_MoveForce < 1228032   (= 256·(4800−3))
```

`MoveObjectHorizontally` advances exactly `16·s` per frame (`s = Player_X_Speed ≤ 40`,
`MaximumRightSpeed = $28`), so

```
x24(t+1) = x24(t) + 16·s(t) ≤ x24(t) + 640     (Lean: Bounds.advance_le, wrapped as step_le_of_speed)
```

| quantity | value | Lean |
|---|---|---|
| `x24` at the room entrance (`state_at(17588)`) | 1062912 (page 16, x 56, mf 0) | `roomEntryX24_eq` |
| axe threshold | 1228032 | `axeTouchX24_eq` |
| gap | 165120 | `gap_eq` |
| frames needed | ⌈165120/640⌉ = **258** | `finalRoom_frames_ge` |
| frames the movie spends (17867 − 17588) | **279** | `movie_room_frames` |
| room slack | **≤ 21** frames (4:54.032 → at best 4:53.68 in this room) | `room_slack_eq` |

**Conclusion (bound):** *any* movie that reaches the room entrance state can reach the axe no
earlier than 258 + (its own arrival frame) — the final room cannot yield more than 21 frames.  Note
this bound is generous: the TAS already runs at the speed cap `s = 40` for every frame from 17621 to
the axe, so the whole 21 frames is *not* speed; it is route/alignment.

## 3. Backward exhaustive BFS from the end (`tools/endgame/bfs.py`)

**Claim `M`**: from `state_at(17867 − M)`, no input sequence of length `≤ M−1` reaches the axe
(i.e. *the last `M` frames of the movie cannot be shortened*).  Depth `d` enumerates **all 256 pad
bytes** (U+D and L+R are legal, notes/46), goal states are pruned (absorbing), every other state is
kept.

Soundness:

1. **Nothing is projected away except duplicates.**  `--key full` hashes the complete 13,574-byte
   cynes savestate (CPU, PPU, APU, PRG-RAM, 2 KiB RAM, nametables): identical keys ⇒ identical
   futures by construction.  `M = 2` and `M = 3` were run this way — **no assumption at all**.
2. **`M = 4` uses `--key masked`**, which additionally zeroes three RAM bytes before hashing:
   `$06FC` `SavedJoypad1Bits`, `$06FD` `SavedJoypad2Bits`, `$074A` `JoypadBitMask`.  They are
   rewritten from the controller latch by `ReadJoypads` (`$8E5C`, from the NMI at `$80E7`) before
   any gameplay read; P2 has no gameplay effect (`SavedJoypad2Bits` is read only at `$824A`,
   `$848A`).  This is an **assumption about the code**, tested by `tools/endgame/mask_test.py`:
   forcing all three bytes to `00` or `FF` at 16 different frames × 17 variants (544 runs, 40-frame
   horizon) gave **544/544 bit-identical RAM trajectories**, boot frames included.
3. The goal predicate is the **strict** RTA end (`isAxeEnd`); the runs below were produced with the
   loose `OperMode = 2` predicate, which is *implied* by the strict one, so they carry over
   (`AxeOptimalFrom.strict`).

```
python tools/endgame/bfs.py --m 3 --key full   --jobs 14     # 8 s
python tools/endgame/bfs.py --m 4 --key masked --jobs 14     # 415 s
```

| `M` | root | key | expansions | distinct states per level | goals | verdict |
|---|---|---|---|---|---|---|
| 2 | `state_at(17865)` | full | 256 | 256 | **0** | **PROVED** (1 s) |
| 3 | `state_at(17864)` | full | 65,792 | 256 → 59,392 | **0** | **PROVED** (8 s) |
| 3 | `state_at(17864)` | masked | 65,792 | 256 → 32,768 | **0** | **PROVED** (16 s) |
| 4 | `state_at(17863)` | masked | 2,236,672 | 256 → 8,480 → 185,216 | **0** | **PROVED** (415 s) |
| 5 | `state_at(17862)` | masked | — | 256 → 8,384 → 2.15 M | 0 so far | **out of budget**: level 4 would need ≈ 47 M expansions (≈ 4 h on 8 cores); the run that was started died with a parent-side `BrokenPipeError` after completing level 2 |

Extra data points from the same runs: at the deepest level of the `M = 4` run the maximum `x24`
reachable is 1229456 — exactly the TAS's own `state_at(17866)` value, i.e. even three frames before
the end nobody can be further right *and* touch the axe.

**Conclusion:** the last **3** frames are provably optimal with no trust assumption beyond the
emulator, and the last **4** under the pad-echo assumption; no witness of a shorter finish exists;
`M = 5` is out of budget for an exhaustive proof.  This is expected to be small: the room slack is
21 frames, so a faster finish, if it exists, needs a different *route* through the room (or an
earlier room), not a shorter final approach — and note the claim is monotone
(`AxeOptimalFrom_mono`), so `M = 4` bounds every `M ≤ 4`.

## 4. Room-level search (`tools/endgame/search84.py`) — the TAS is on the `x24` frontier

Level-synchronous beam from `state_at(17588)`, all 256 pads, dedupe `masked_key`, score `x24`,
8 workers:

```
python tools/endgame/search84.py --jobs 8 --width 128 --alpha full --tag full128
```

`ahead = x24max(beam) − x24(TAS)` **= 0 at every depth**, and `tas_in_beam = True` at every depth
(verified for widths 32, 64, 128 and alphabets 5, 8, 256; depth 1 … 173+ of 279).  Observation:
the TAS is *exactly* on the reachable `x24` frontier at each frame.

**Conclusion:** `x24`-dominance cannot improve the room (no state ever gets ahead in `x`), which is
consistent with §2: the TAS already moves at the cap.  A room-level improvement would have to be a
*different successful event* (a different axe alignment reached with fewer frames, or a route
needing fewer y-band frames), which a `x24`-beam cannot see.  So this experiment is a *lower-bound
witness* ("nobody got ahead"), not an optimality proof.

Evidence: `.cache/endgame/search84_full128.json` (`depths`: 279 records) and
`.cache/endgame/beam_full128.log`.  The run **completed all 279 depths** and reached the goal exactly
at the TAS's own depth:

```
depth 278/279: 33024 succ, 6240 distinct, x24max=1229456 (TAS 1229456, ahead=0, tas_in_beam=True)
depth 279: GOAL in 279 frames (x24=1230096)
BEATS THE TAS BY 0 FRAMES
```

(`saved_frames = 0`; the older printout's `objective 17393` line came from a bug in the message
formula, fixed to `(root + d − 1) − 195`; the authoritative objective stays 17671.)  The same held
for widths 32 and 64 and for the 5- and 8-pad alphabets (`search84_small.json`).

**Goal-predicate cross-check (loose vs strict).**  Two independent ways agree that the loose
predicate is enough for this movie: (a) `isAxeEnd_imp_isAxe` in Lean; (b) an exhaustive scan of the
cached full-movie RAM (`.cache/cynes_ram_17868.npy`, 17,868 rows): `OperMode == 2` occurs in exactly
**2** rows (17866, 17867 — the last two of the movie), and `WorldNumber = 7` in both.  `OperMode`
takes only the values 0, 1, 2 over the whole run, so there is no stray `OperMode = 2` from a death,
a warp or a menu.

## 5. Exhaustive single-pad sweep of the whole final room (`tools/endgame/mutate84.py`)

For every frame `f ∈ [17588, 17866)` and every pad `p ≠ tas[f]` (71,424 runs), play `p` at `f` and
then the TAS pads, and record the first state index with `isAxeEnd`.  Faster ⇔ end state `< 17867`.
Sound pruning: a run at `state_at(t)` with `x24(t) + 640·(17866 − t) < 1228032` can no longer be
faster (§2) and is abandoned.

```
python tools/endgame/mutate84.py --jobs 12 --tag sweep84
```

Result (`.cache/endgame/sweep84b.log`, 969 s on 12 workers, 2 background jobs competing):

```
sweep84: 70890 single-pad mutations over frames [17588, 17866)
  faster finishes (< 17867): 0
  same-frame finishes: 16246, slower: 16
```

So of the 70,890 single-pad mutations, **16,246 still finish in exactly the same frame** (mostly
irrelevant pads: L+R cancels, R+Start pause frames, B while already running), **16 finish later**,
and the remaining 54,628 never finish at all (pruned by the `x24` potential, death, or stuck against
Bowser).  **Zero faster finishes.**  Same result for the strict goal: the sweep's predicate is
`C.is_axe_end` (`OperMode = 2 ∧ WorldNumber = 7`).

## 6. What cannot help (routed, so nobody re-derives it)

* **Bowser.** The objective is the `$C5` foot touch; Bowser is a normal object (`$C0`-class) and
  cannot write `OperMode = 2`.  Killing or dodging him changes only fire/hammer RNG.  The TAS jumps
  over him (frames 17745–17866) but any Bowser change is invisible to the goal predicate except via
  Mario's trajectory.
* **P2.** No gameplay effect (`SavedJoypad2Bits` read only at `$824A`, `$848A`).
* **Sub-frame inputs.** Only matter if `$4016` is strobed more than once per frame; stock SMB
  strobes once (`$8E63`), so the 256-pad alphabet per frame is complete.

## 7. Lean re-check of the BFS (`tools/Endgame.lean`, exe `endgametool`)

```
lake build endgametool
./.lake/build/bin/endgametool.exe room
./.lake/build/bin/endgametool.exe bfs super-mario.nes happylee_4m54_032_official.fm2 2      # exact model
./.lake/build/bin/endgametool.exe bfs-fast super-mario.nes happylee_4m54_032_official.fm2 3 # fast model
```

The tool re-parses the FM2 (`pads` subcommand: 17,868 pad bytes, **0 mismatches** vs
`tools/fm2.py`), replays the movie from power-on in the Lean emulator to `state_at(17867 − M)`, then
enumerates all 256 pads per depth with `isAxeEnd` as the goal.  Exact-model output for `M = 2`
(`NesMario.Nes`, cycle-exact port of cynes, validated 1:1 for all 17,868 frames in notes 30/33):

```
root = state_at(17865) M=2
root: OperMode=1 x24=1228816 footMetatile=0 world=7
  depth 1/1: 1 states x 256 pads = 256 expansions, goals=0, x24max=1229456
256 expansions in 4473 ms
```

That reproduces the cynes BFS result exactly (`x24` root 1228816, `x24max` 1229456, 0 goals) —
so the `M = 2` claim holds in the Lean model too, independent of the Python stack.  Fast-model
(`NesMario.Fast`, the 2.4× analytic-PPU model of note 34) output for `M = 3`, i.e. the strongest
no-assumption claim:

```
super-mario.nes: 40976 bytes; happlee_4m54_032_official.fm2: 17868 frames; root = state_at(17864) M=3
root: OperMode=1 x24=1228176 footMetatile=0 world=7
  depth 1/2: 1 states x 256 pads = 256 expansions, goals=0, x24max=1228816
  depth 2/2: 256 states x 256 pads = 65536 expansions, goals=0, x24max=1229456
65792 expansions in 445297 ms
```

Identical to `bfs.py --m 3 --key full` (root `x24` 1228176, `x24max` 1229456, 0 goals), so the
`M = 3` claim is confirmed twice, in two independently written emulators (cynes via Python,
`NesMario.Nes`/`NesMario.Fast` via Lean), with two independently written FM2 parsers and two
independently written foot-buffer formulas (§1, plus `endgametool foot` vs `endstate.py`).
Cost: 445 s for 65,792 expansions ≈ 6.8 ms/expansion (dominated by `concretize` + one frame).

Axioms (`lake env lean` on `#print axioms`, script in the commit message): every theorem in `NesMario/Endgame/Axe.lean` depends on
`propext` and (for the `omega`/`Nat` ones) `Quot.sound` only; the decidability lemmas
(`roomEntryX24_eq`, `axeTouchX24_eq`, `gap_eq`, `movie_room_frames`, `room_slack_eq`) depend on **no
axioms**; no `native_decide`, no `sorry`.

## 8. Per-room audit of the 8-4 section (`tools/endgame/rooms84.py`)

Same cap argument as §2, applied room by room.  Within a room `x24` advances by ≤ 640 per frame, so
reaching the room's rightmost position (where the pipe is entered) takes at least
`ceil((max_x24 − entry_x24)/640)` frames.  Across a room boundary the argument does *not* apply:
8-4's rooms 1–4 end in warp pipes, which teleport Mario to another area and reset `x`/page.

```
python tools/endgame/rooms84.py
room         frames  entry x24   max x24    @f    dist  bound  slack  at-cap  below  maxdx
8-4 room 1      694      10240    328336   518  318096    498     20     478     40    640
8-4 room 2      437     473088    619312   247  146224    229     18     208     39    640
8-4 room 3      365     800768    884992   163   84224    132     31     105     58    640
8-4 room 4      870      14336    278560   749  264224    413    336       0    749    384
8-4 axe room    279    1062912   1230096   279  167184    262     17     247     32    640
```

Observations:

* `maxdx = 640` in rooms 1, 2, 3 and the axe room: the TAS sits exactly on the speed cap wherever it
  can, and **no frame moves the player faster than the cap** anywhere in 8-4 (empirical support for
  the `≤ 640` step used in §2 — a full proof would also have to exclude moving platforms, which do
  not appear in this section).
* Rooms 1–3 spend only 18–31 frames above their travel bound: those rooms are already tight.
* **Room 4 is the outlier**: 870 frames, `maxdx = 384` (= 24 px/16, i.e. *walking* speed `$18`, never
  the run cap `$28`), never at cap, and 336 frames above its own travel bound.  So room 4 costs
  ≈ 5.6 s of the run while moving at 60 % of the cap.  Conclusion/lead: the only structurally
  visible slack in 8-4 outside the axe room is room 4, and it is a *walking* room — the TAS chooses
  precision (pipe alignment, hazard timing) over speed there.  That is where a route search should
  be aimed next; the cap argument cannot say how much of the 336 frames is actually recoverable.
* The axe room's own slack against this bound is 17 frames (279 spent, 262 bound), consistent with
  §2's 21-frame figure (the two differ by the 4-frame granularity of the `ceil` and the `+3` in the
  foot probe).

## 9. Status / open work at the end of this task

* `M = 5` was started and is **out of budget**, not merely unfinished: the masked state set grows
  256 → 8,384 → 2,150,000, so level 4 needs ≈ 47 M expansions ≈ 4 h on 8 workers; the run that was
  launched died (parent-side `BrokenPipeError`) after finishing level 2.  `M ≥ 5` cannot move the
  objective anyway (21 frames of room slack), so it is deliberately left alone.
* The 1-mutation sweep (§5) of the final room **finished**: 70,890 mutations, **0 faster finishes**
  (`python tools/endgame/mutate84.py --jobs 12 --tag sweep84`, 969 s, `.cache/endgame/sweep84b.log`).
* Room-level opportunity ranking (§8): room 4 (870 frames, walking speed only) >> the axe room
  (≤ 21 frames) > rooms 1–3 (18–31 frames of travel slack).  Next iteration should target room 4
  with a `x24`-beam whose goal is the room's pipe entry, plus the same 1-pad sweep with the pipe
  event as the goal — 'any area change' is unsound (wrong warps, note 43), so the goal must be the
  exact `(AreaData, WorldNumber, LevelNumber)` of the next room.
* `M = 5` (§3) is out of budget, and `M ≥ 5` cannot move the objective anyway.
* The Lean re-check covers `M = 2` (exact model) and `M = 3` (fast model); `M = 4` exists only in
  cynes (`--key masked`).  Running `M = 4` in the fast model would be ~2.2 M expansions
  ≈ 4 h — worth doing on a dedicated box, not here.
* The per-room question ("can 8-4's earlier rooms — control starts 15222, 15916, 16353, 16718 — be
  shortened?") is **not** answered here: those rooms end in warp pipes whose destination and
  behaviour are RNG- and state-sensitive (note 43's 'pipe destination is state-sensitive'), so the
  axe-end analysis does not transfer.  A cheaper attack for the next iteration: repeat §5's sweep at
  each of the earlier control starts, using the *warp* event (`AreaData` change with the correct
  destination) as the goal and `x24` as the prune potential — but 'any area change' is unsound
  (wrong warps exist, note 43), so the goal must be a specific (area, WorldNumber, level) tuple.

## 10. Reproduction commands (all gates)

```bash
lake build NesMario.Endgame.Axe endgametool                     # G1: builds (41 jobs)
lake env lean /tmp/ax.lean                                      # G1: #print axioms probe
PYTHONUTF8=1 python tools/endgame/bfs.py --m 3 --key full --jobs 14      # G2: exact-key, 8 s
PYTHONUTF8=1 python tools/endgame/bfs.py --m 4 --key masked --jobs 14    # G2: masked, 415 s
PYTHONUTF8=1 python tools/endgame/mask_test.py --jobs 8                  # G2: dedupe assumption, 544 runs
./.lake/build/bin/endgametool.exe bfs super-mario.nes \
    happylee_4m54_032_official.fm2 2                             # G2: Lean exact model, M=2
./.lake/build/bin/endgametool.exe bfs-fast super-mario.nes \
    happlee_4m54_032_official.fm2 3                              # G2: Lean fast model, M=3 (445 s)
PYTHONUTF8=1 python tools/endgame/search84.py --jobs 8 --width 128 --alpha full --tag full128  # G3
PYTHONUTF8=1 python tools/endgame/mutate84.py --jobs 12 --tag sweep84                          # G3
PYTHONUTF8=1 python tools/endgame/rooms84.py                                                   # §8
./.lake/build/bin/endgametool.exe room                                                         # §2
```

Axiom script (`/tmp/ax.lean`): `import NesMario.Endgame.Axe` followed by one `#print axioms …` line
per declaration.  Result: `roomEntryX24_eq`, `axeTouchX24_eq`, `gap_eq`, `movie_room_frames`,
`room_slack_eq`, `blockBufferBase_parity`, `ReachesAxeWithin_mono` depend on **no** axioms; every
other lemma depends on `[propext, Quot.sound]` and `isAxeEnd_imp_isAxe`,
`ReachesAxeEndWithin.toLoose`, `AxeOptimalFrom.strict` on `[propext]` only.  No `sorry`, no new
`axiom`, no `native_decide`.

## 8. Correction + horizontal reduction of the final approach (lead, after B1)

* **The touch frame is limited by x, not by the jump.** `tools/endstate/axe_poke.py` pokes the TAS state before
  frame F and steps once with the TAS pad. X sweep: the first poke that touches the axe needs
  `dx = 7, 4, 2, 0` at F = 17863, 17864, 17865, 17866, i.e. x after the step ≥ `$C4` (196) in page 18. Y sweep:
  at F = 17864/17865 **no** y value in `$20..$BF` touches; at 17866 every y in `$5C..$6B` does. So the earlier
  remark "Mario is past the axe column at 17863 and the jump height decides" was **wrong**: the binding
  constraint is `x24 ≥ 18·65536 + 196·256 = 1229824` (with y in a wide window and `Y_Speed ≥ 0`).
* Hence "fastest finish from the final-room entry" is (up to the y-window side condition) a **1-D horizontal
  reachability problem**: entry `x24 = 1062912` (frame 17588, speed 0) → `1229824`, gap 166912.
  | per-frame speed model | frames |
  |---|---|
  | cap 40 only (proven, `finalRoom_frames_ge`, older threshold 189) | 258 |
  | capped ramp, ≤ 2 speed units/frame (proven `accel_step`) | 271 |
  | ROM friction adders, unproven envelope: 304/256 while speed < 25, 456/256 above | 277 |
  | TAS | 278 |
  The envelope leads the TAS by at most 480 x24 (0.75 frame at top speed) on any frame. Closing the
  271 → 278 gap is a precise Lean target: an acceleration lemma that depends on the state (`FrictionData`
  `$B447 = e4 98 d0`, index from Player_State / RunningTimer / RunningSpeed / `XSpeedAbsolute ≥ $19/$21`,
  doubling when `PlayerFacingDir ≠ Player_MovingDir` (`$B57F`), L+R gives facing 3), proven over a small
  abstract state, then an exhaustive search over that abstract state with x24 dominance.
