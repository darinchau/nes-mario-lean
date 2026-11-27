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
* the water room is playable from 16623, i.e. the 95-frame emergence at 16623–16717 is
  charged to the *room 3* bucket. Any room-4 accounting must start at 16623.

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
