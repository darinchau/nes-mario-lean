# 91 — 8-4 room 3 scan: geometry, hazard gate, and the 195-frame play phase

**Scope.** `rooms84.py` labels frames 16353–16718 "room 3". This note pins down what
that bucket actually contains, what the exit demands, and how far a search has got
towards beating the TAS's 195 play frames. Tools: `tools/endgame/r3.py`,
`tools/endgame/r3mut.py`, `tools/endgame/r3grid.py` (scratch probes in
`notes/scratch/r3_{probe,map,jump}.py`).

## 1. Bucket anatomy (movie frames)

| frames | what | evidence |
|---|---|---|
| …16352 | pipe-emerge script of *this* room (`EntrMode2`, y falls 1 px/frame until y < $91) | y 150→144 |
| **16354** | first control frame (`GES` = 8), x24 = 800768 → x = 3128, y = 144 | trace |
| 16354–16548 | **play phase, 195 frames** | — |
| **16549** | first frame with `GES` = 3 (`VerticalPipeEntry`), x = 3404, y = 80 | trace |
| 16549–16597 | pipe descent: y +1 px/frame 80→128, x frozen at 3404 | trace |
| 16598–16622 | area load (25 frames) | `AreaChangeTimer` |
| 16623–16717 | pipe-emerge script of the next room (y 240→145) | trace |
| **16718/16719** | first control frame in the water room (`AreaPointer` = $02, x24 = 14336 = x 56) | trace |

Two corrections to the existing map:

* room 3 **ends** at the trigger (16549), not at the bucket boundary; the 74 frames
  after it are a scripted vertical pipe (49) plus the load (25).
* the water room's emerge script starts at 16623 and its first control frame is 16718, so
  the 95-frame emergence at 16623–16717 is charged to the *room 3* bucket: the transition
  after the trigger is 74 frames (49 descent + 25 load), then 95 frames of emergence.

Because `VerticalPipeEntry` never touches `Player_X_Position`, the 49-frame descent and
the 25-frame load are independent of how the trigger was reached: **the only optimisable
quantity in this bucket is the trigger frame**, so `S = 16549 - 16354 = 195`.

## 2. What the exit demands (ROM + buffer evidence)

* Exit pipe = absolute x **3392–3423** (page 13, block columns 4–5). Lip metatiles `$10`/`$11`
  at buffer row 5 → standing y = `$50` = 80. Body rows 6–7 (y 96–127). Floor metatile `$62`
  at row 8 → y = 128.
* The pipe is therefore a **3-tile wall standing on the floor**. The player cannot walk
  through it: to cross he must be at y ≤ 80 while his foot cells are inside columns 4–5.
* Entry test: `ChkPBtm` (`$dd0e`, called from `HandlePipeEntry`) needs
  `SavedJoypadBits` Down (`$04`) plus a `$10`/`$11` metatile under a foot cell
  (`BlockBuffer_X_Adder` +`$03`/`+$0C`, `BlockBuffer_Y_Adder` +`$20`), then
  `VerticalPipeEntry` (`$b1e5`) writes `GES` = 3.
* The trigger lands **one frame after Down is latched** (TAS: Down on 16548 at x = 3407,
  `GES` = 3 on 16549 at x = 3404).
* Landing on the lip **while moving right at `X_Speed` = +40 does not trigger**: the
  right-foot cell rolls from column 5 to 6 on the next frame and the player slides off
  (variants end on the floor at x24 ≈ 898512–900256). The entry has to be made coming
  **back from the right at low speed**, which is why the TAS overshoots the pipe twice.

## 3. The obstacle gate is one frame wide

Hypothesis: a single jump from the floor could land on the lip, skipping the TAS's
double overshoot. Method: from the canonical state at frame L, hold `0x85`
(A+Right+Down) for `hold` frames, then `0x05` (Right+Down); 192 (L, hold) pairs,
L = 16455…16466, hold = 8…23 (`r3grid.py`).

Observation (`D` = died, `L` = transient lip contact, `.` = sailed past/no trigger):

```
      8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23
16455 D D D D D D D D D D L L . . . .
16458 D D D D D D D D L . . . . . . .
16461 D D D D D D . . . . . . . . . .
16464 D D D . . . . . . . . . . . . .
16466 D . . . . . . . . . . . . . . .
```

* Deaths form a **monotone frontier**: 70/192 die, 8/192 touch the lip, 0 trigger.
* The frontier moves one cell per frame of L (later jump ⇒ shorter A-hold survives), so
  the *survivable* corridor is ~1–2 frames wide between "hits the obstacle" and
  "overshoots the lip". The TAS's first arc (jump at 16461, 14-frame A-hold) sits exactly
  on that frontier.
* Conclusion: the direct landing family is closed; the over-and-back structure is forced.

## 4. Kinematic floor

`Player_X_Speed` max = `$28` = 40 subpx/frame = **2.5 px/frame**. From x = 3128 at frame
16354 to the first frame his right foot cell can touch column 4 (x ≥ 3380) is
Δx = 252 px ⇒ **≥ 101 frames**, i.e. no entry before frame **16455** (101 play frames).
The TAS's first contact with the pipe columns is at 16478 (y = 63, above the lip) —
23 frames later — so the kinematic floor is not what binds; the obstacle gate is.

## 5. Search results so far

* `r3mut.py`, 1-pad mutations over frames 16449–16548 × 14 pads = **1301 candidates**:
  310 still trigger at 16549, 75 die, 916 lose the trigger, **0 improve it**.
  Room 3 is a one-frame local optimum under this metric.
* `r3grid.py` direct-landing family: 0 triggers (§3).
* Earlier unparameterised sweeps (168 + 272 candidates) likewise found nothing.

## 6. Next

1. Two-jump parameterisation `(L1, hold1) × (delay, hold2)` with in-air braking
   (pad `0x84`/`0x82` after the apex) — the current tool only holds one pad pattern.
2. Measure the **minimum overshoot** landing (closest floor landing that still clears the
   pipe) and pair it with a short return hop: the TAS's return leg costs 47 frames
   (16502→16549) for only ~38 px of leftward travel, so this is the largest remaining
   slack by inspection.
3. Re-check whether the 74-frame transition can be shortened (`AreaChangeTimer` is
   written to `$40` and incremented by 4/frame at `$9c0f`).

## 7. Two-jump / braking search: trigger 16494 exists, destination depends on the lip half

`r3two.py` (first arc + return arc) and the direct family
`r3grid.py --jump 82 --post 04` (jump with A+Left, brake in the air, then Down)
were run from the canonical states 16440–16472.

**Result: the trigger fires 55 frames earlier than the TAS.** Earliest group, all the
same arc shifted by one frame:

```
  L=16454 hold=26 -> trigger 16494   (play 140, -55)
  L=16455 hold=25 -> trigger 16494
  L=16456 hold=24 -> trigger 16494
  L=16457 hold=23 -> trigger 16494
  L=16455 hold=27 -> trigger 16496 ... 16500 (longer holds overshoot)
```

Trajectory of the winning arc (`L=16456 hold=24`, trace): jump at 16456 from x 3338.75,
s = +40 → 18 (A+Left brakes 1 subpx/frame), apex y = 49 at 16481–16484 while crossing the
pipe columns, descends to y = 80 at **16494 with x = 3406**, `Player_State` = 0, `GES` = 3,
x frozen from then on. 27 of 96 first-arc variants die, and every launch at L <= 16453 dies
regardless of hold, so 16454 is the earliest survivable launch.

**Caveat — this is not yet a time save.** Replaying the full movie with the new pads gives
a *different transition*: at 16630 the state is `GES` = 7, `AreaPointer` = **$65**,
y = 178 (still in an entrance script), whereas the canonical is `GES` = 8,
`AreaPointer` = **$02** (water) from 16623. `PlayerEntranceCtrl` is $24 there.

Hypothesis: the vertical-pipe destination is selected from the metatile under the feet,
and the lip is two metatiles wide — `$10` in column 4, `$11` in column 5. `ChkPBtm` reads
column `(x+3)>>4` first, so

* landing at x 3380–3391 → foot column 4 → `$10` → canonical destination ($02, water),
* landing at x >= 3392 → foot column 5 → `$11` → the other entry ($65, `ent` = $24).

The TAS triggers at x = 3404 — hmm, `(3404+3)>>4 = 4` (page 13, x = 76 → column 4) → `$10`;
the 16494 hit is at x = 3406 (`(78+3)>>4 = 5`) → `$11`. So the saving requires landing
**16–26 px further left**, i.e. one more braking frame or a shorter final descent.

Next: sweep the flight pad tail (drop A / hold `0x02` near the apex) to land at
x 3380–3391 with the same 16494 timing, then re-verify that `AreaPointer` = $02 and the
water-room entry state matches the canonical one before claiming the 55 frames.

## 8. Is the 74-frame transition fixed? Yes.

* Item 3 of the plan ("re-check `AreaChangeTimer`) answered by measurement: the canonical
  trigger 16549 → emergence start 16623 = **74 frames**, and the braking variant's trigger
  16494 → emergence start **16568** = **74 frames** as well, even though it changes the
  destination. So the descent (49) + load (25) length does not depend on the approach, the
  pipe half, or the destination; the emerge script is 95 frames in both runs
  (y falls 240→145 at 1 px/frame, stopping at y < $91).
* Consequence: the bucket's duration is `195 play + 74 transition + 95 emerge = 364`, and
  any gain in this bucket is exactly the gain in the trigger frame — a 16494 trigger would
  move room-4 control from 16718 to 16663 (−55).

## 9. Task 1-3 of §7: the landing was moved left — the lip-half rule is refuted

Tools: `tools/endgame/r3lift.py` (braking-jump family with an A-drop delay `t` and a
ground-brake window `g`), `tools/endgame/r3diff.py` (field diff of two runs at the trigger).

**Task 1 — shift the landing left: done, x moved 3406 -> 3396..3402, destination unchanged.**
Sweeping `L = 16452..16458`, `h2 = 23..29`, `t = 0..12`, `g = 0..7` (343 + 16 variants) gives
69 triggers, **all at frame 16494 (play 140, -55)**, all exiting with `AreaPointer = $65`.
The landing x is 3396..3402 — page-13 column 4, i.e. the `$10` metatile, the "left half" the
TAS uses (it triggers at x = 3404, `(3404+3)>>4 = 4`, also `$10`). So both runs press the
*same* left foot cell on the *same* metatile and still split $02 vs $65. **§7's lip-half rule
is refuted.**

**Task 3 — what actually differs at the trigger** (`tools/endgame/r3diff.py`, both runs dumped
on their first `GES=3` frame, plus 80 frames later):

| field | canonical 16549 | braking 16494 |
|---|---|---|
| `$86`/`$CE` (x, y) | 76 / 80 | 69 / 80 |
| `$0057` X_Speed | -40 (`$d8`) | +17 (`$11`) |
| `$0033` facing | 2 (left) | 1 (right) |
| `$0700` | `$28` (= 40 = \|X_Speed\|) | `$11` (= 17 = \|X_Speed\|) |
| `$06EE` PlayerEntranceCtrl | `$24` | `$24` |
| `$0750`/`$0751` AreaPointer | `$02` / `$00` | `$65` / `$01` |
| foot cells (row 5) | c4=`$10` c5=`$11` | c4=`$10` c5=`$11` |

Terrain, row, y and `PlayerEntranceCtrl` are identical; the *only* non-derivative difference is
the **sign of X_Speed / `PlayerFacingDir`**. The working rule is therefore:

> the exit pipe loads the next area from the *movement* state — arriving on the lip moving right
> gives `AreaPointer = $65`, arriving moving left gives `$02` (water).

Note `$0700` is not a counter here: it tracks `|X_Speed|` (40 vs 17), and it is 0 during the load.

**Task 1b — the entry does not need Down in this family.** With `g = 0..7` (Down only after
0..7 frames of ground braking, `0x02` = Left in between) the trigger frame is 16494 in *every*
case, i.e. the entry fires on the landing frame while moving right, without the Down bit. In the
canonical run the landing at 16547 (pad `0x42`, no Down) did *not* trigger and 16548 (`0x04`) did.
So the "Down + standing" rule of §2 is the *left-facing* branch of `ChkPBtm`; the right-facing
branch is automatic. This also means the 16494 family cannot be rescued by holding Down.

**Task 2 — water-room entry not yet reproduced.** Canonical at trigger+80: page 0, x 56, y 234,
`s=0`, `$000E=7`, `$0750=$02`; braking at trigger+80: page 1, x 56, y 234, `$0751=$01`,
`$0750=$65` — a different load (floor metatiles `$62` under the feet instead of `$00`). No save
can be claimed until `$02` is produced at an earlier trigger.

## 10. Consequence: the reverse must happen in the air, so the TAS shape is forced

Since (a) X_Speed is frozen while airborne (`0x82` held 25 frames keeps s = +18), (b) reversing
needs ground contact, and (c) the pipe only yields `$02` when arriving with s < 0, every
water-exiting route has the shape

    ground -> right jump -> floor landing right of the pipe -> reverse -> jump back left -> lip

which is exactly the TAS's structure (16461 launch, 16501 floor landing, 16502 reverse jump,
16547 lip landing at s = -40). The remaining slack is the **first** arc (how early it can land on
the floor right of the pipe) and the **return** hop, not the pipe itself. The next experiment is
therefore `r3two.py` phase A with its landing detector fixed to "state 0 and y >= 128" *after*
the pipe columns (x >= 3430), then phase B from that landing with 1-2 ground frames of `0x02`
before `0x82`.
