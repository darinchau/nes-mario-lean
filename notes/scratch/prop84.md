# 8-4 room-4 → room-5: does a frame saved in the water room reach the axe?

Handoff lead L2 (`notes/54-handoff.md`). Question: a frame gained/lost while travelling 8-4's
water room (room 4) — is it carried 1:1 to the axe frame, or absorbed by the side-pipe area
change? All numbers below are measured on the HappyLee 4:54.032 movie with the cynes oracle
(`tools/endgame/common.py`); nothing was searched, nothing was poked except the one clearly
labelled diagnostic in §5.

Script: **`tools/endgame/prop84.py`** (new), subcommands `trace | prop | speed | padscan | prng`.
Reproduce with (`PYTHONUTF8=1`, from the repo root):

```
python tools/endgame/prop84.py trace  --lo 17400 --hi 17530   # §2 table
python tools/endgame/prop84.py prop   --frames 17300 17400 17408 17412 --nd 4   # §3, §4
python tools/endgame/prop84.py speed  --frames 16719 16730 16745 17000 17300 17400 17410
python tools/endgame/prop84.py prng                           # §5
python tools/endgame/prop84.py replay --lo 16719 --hi 17420   # §9 soundness check
```

`C.window(16700, 17867)` is replayed once and cached; every run below is a 470–700 frame
replay from a room-4 savestate. Total wall time for all four commands ≈ 3 min.

## 1. Answer

* **The transition is a fixed script and absorbs nothing.** From the frame the pipe collision
  is latched (GES 2) to the first controllable frame of the axe room the cost is exactly
  **174 frames** (52 + 26 + 96), independent of the pads and of *when* room 4 was left.
  A collision one frame later moves every later marker by exactly +1: blackout +1, area load
  +1, room-5 control +1, and the axe state +1 (`17868` vs `17867`).
* **Room 5 starts from a bit-identical *physics* state.** The TAS entry and a +1 entry differ
  in 11 RAM bytes, none of them physical: `$0040`, `$0306` (VRAM buffer), `$077F` (counter),
  `$07A7-$07AD` (PRNG), `$07FA` (HUD timer). Player x/page/subpixel, y, speed, state, dirs,
  collision bits, `$0700`/`$0703`/`$0783`/scroll are identical.
* **…but the transition does carry the PRNG phase**, and the axe room contains a hazard whose
  phase is PRNG-driven. Replaying the TAS's own room-5 pads shifted by one frame therefore
  dies at room-5 frame +99; with the 7 PRNG bytes taken from the TAS entry the shifted run is
  frame-for-frame identical for the whole room and the axe lands at exactly +1 (278 frames
  from control, same as the TAS). So a room-4 gain is 1:1 to the axe *only if room 5 is
  re-timed for the new PRNG phase* (or PRNG-independence of the optimal room-5 play is shown).
* **For L2's bound**: the 681/691-vs-696 gap is therefore entirely inside room 4 (spin-up +
  cruise), not in the transition. The post-spin-up cruise is pad-degenerate (563 of the 696
  room-4 pads are `$00` and speed is held at 24 without input), so no pad edit in that stretch
  can buy a frame — measured: deleting a pad there is a no-op up to the two pad-echo bytes,
  with 0 non-counter RAM difference at the room-5 entry. The only lever is the 16719–16748
  spin-up and the bob phase at the pipe (see §7).

## 2. The pipeline, measured (unmodified TAS)

| marker | frame (state index) | evidence |
|---|---|---|
| room-4 control begins | 16719 | x24 14336, speed 0 |
| spin-up 0 → 24 | 16720–16747 | 29 frames (`speed` 0,1,2,2,3,4,4,5,5,6,7,7,…) |
| cruise at 24 (Δx24 = 384) | 16748–17414 | 667 frames, `dx24` histogram {384: 667} |
| **pipe collision latched** | **17415** | `$06DE` 0→**52**, GES 0→**2**, x = 52, `Player_State` 1→0, x24 275536 |
| alignment walk (speed 8/9) | 17416–17437 | x 52 → 64 (phase 0), `Player_X_Speed` → 0 |
| countdown reaches 0 | **17467** | `$06DE` 52,51,…,1,0 and `DisableScreenFlag` `$0774` = 1 |
| blackout (RAM cleared) | 17469–17492 | x24 = 0, GES 0, `$0760` stays 3 (8-4 is one area) |
| **axe room loaded** | **17493** | x24 1062912, yabs 45200, GES 7 |
| vertical pipe exit | 17494–17588 | y 240 → 144, 1 px/frame (96 frames) |
| **room-5 control** | **17589** | GES 8, x24 1062912, speed 0 |
| axe touched (`OperMode`=2) | **17867** (= pad `AXE_FRAME` 17866 + 1) | 278 frames after control |

So: collision → blackout = **52**, blackout → load = **26**, load → control = **96**
(with the walk 17416–17437 fully hidden inside the 52-frame countdown: it ends 30 frames
before the timer expires, so a longer walk cannot extend the total either).

## 3. Propagation grid (pad-tail edits from a room-4 savestate, no pokes)

`del` = delete one pad (one frame less input before the pipe), `ins` = duplicate one pad
(one frame more input). `d` = offset from the savestate frame `f0`; within a group all
`d = 0..3` gave the same row except where noted (17412 group). `Δ` is relative to the TAS.

Soundness of the replay path: `run()` from the 17400 savestate with the unmodified tail
reproduces the cached window state `w[17589]` **byte for byte** (full-savestate diff = 0).

| variant | coll | Δ | walk-end | black | Δ | load | Δ | ctrl | Δ | entry-state diff (13 574 B savestate) |
|---|---|---|---|---|---|---|---|---|---|---|
| TAS tail from 17400 | 17415 | 0 | 17438 | 17467 | 0 | 17493 | 0 | 17589 | 0 | — |
| `del@17300+d`, `del@17400+d`, `del@17408+d`, `del@17412+{0,1,3}` | 17415 | 0 | 17438 | 17467 | 0 | 17493 | 0 | 17589 | 0 | 3 B: `$06FC`,`$074A` (pad echo) + savestate offset 13570 (0 vs 3, joypad latch); 0 non-counter RAM bytes |
| `ins@17300+d`, `ins@17400+d`, `ins@17408+d`, `ins@17412+d` (d=0,1) | 17416 | **+1** | 17416 | 17468 | **+1** | 17494 | **+1** | 17590 | **+1** | 11 B: `$0040` 7C→70, `$0306` 8→7, `$077F` 12→11, `$07A7-$07AD` PRNG, `$07FA` 8→7; +6 non-RAM bytes |
| `ins@17412+2`, `ins@17412+3` (duplicate the `$01` at 17414) | 17415 | 0 | 17438 | 17467 | 0 | 17493 | 0 | 17589 | 0 | **0 B** — bit-identical savestate (outside-RAM differ = False) |
| `del@17412+2` (delete the `$01` at 17414) | **none** | — | — | — | — | — | — | — | — | no transition within 500 frames: without the Right press the collision is never latched |

Observations:

* Every successful transition — TAS and both directions of shift — has `$06DE` = **52** at the
  collision frame (`AreaChangeTimerData[y]`, `y` = 1 since `ScreenLeft_PageLoc ≠ 0`, `$ddea`),
  and the countdown always expires exactly 52 frames later. The collision x phase was 4 (x=52)
  in the TAS and 3 (x=51) in the +1 variants, where `Player_X_Speed` was already 0 at the
  collision frame; the TAS walked 17416–17437 (22 frames) instead, i.e. the walk took 22
  frames in one case and 0 in the other, and the total did **not** change: the walk always
  completes ≥ 30 frames before the countdown expires.
* `ins` of an `$80` (A) pad at 17412/17413 delays the collision by 1 because it delays the
  `Player_State` 1→0 drop that puts Mario's feet in the pipe tile; `ins` of the `$01` (Right)
  at 17414 does not (Right cannot raise speed above the 24 cap, so the trajectory is
  unchanged). The collision frame is therefore a function of the *vertical* (A/bob) phase as
  well as of x — a 1-frame-earlier horizontal arrival does not by itself guarantee a
  1-frame-earlier collision.
* `del` in the `$00` cruise is a total no-op (only the pad-echo bytes `$06FC`/`$074A` differ,
  which the ROM rewrites every frame): no pad can be removed to "gain" a frame in the cruise.

## 4. Pads after the collision are irrelevant to the transition

From the collision savestate (17415), replacing *the whole remaining pad stream* by a constant
pad (600 frames):

| constant pad | coll | walk-end | black | load | ctrl | non-counter RAM diff at entry |
|---|---|---|---|---|---|---|
| `$00` (neutral) | 17415 | 17438 | 17467 | 17493 | 17589 | 0 |
| `$01` (right) | 17415 | 17438 | 17467 | 17493 | 17589 | 0 |
| `$04` (down) | 17415 | 17438 | 17467 | 17493 | 17589 | 0 |
| `$80` (A) | 17415 | 17438 | 17467 | 17493 | 17589 | 0 |
| `$03` (L+R) | 17415 | 17438 | 17467 | 17493 | 17589 | 0 |
| `$0F` (U+D+L+R) | 17415 | 17438 | 17467 | 17493 | 17589 | 0 |
| `$FF`, `$7F` | — | — | — | — | none | movie stalls: Start pauses the game, the countdown never starts |

The pipe entry, the 21→0 countdown, the blackout and the room-5 load are entirely scripted:
no input is needed after the collision, no input can shorten it, and all six constant pads
below produce a *bit-identical* room-5 entry (0 non-counter RAM difference).

## 5. Room-5 entry state and the PRNG (why the TAS's room-5 pads do not survive a shift)

`python tools/endgame/prop84.py prng`:

```
TAS      ctrl=17589 axe_state=17867
+1 entry ctrl=17590 axe_state=None dead=17908
entry RAM diff (TAS vs +1): 0x40 124/112, 0x306 8/7, 0x77f 12/11,
   0x7a7 134/67, 0x7a8 127/63, 0x7a9 115/185, 0x7aa 141/198,
   0x7ab 106/181, 0x7ac 112/56, 0x7ad 164/82, 0x7fa 8/7
axes (frames after the entry frame): TAS=278  +1 raw=None  +1+TAS PRNG=278
first divergence vs TAS:  +1 raw k=99   +1+TAS PRNG k=None
TAS prng bytes $07a7-$07ad = 867f738d6a70a4
```

* The TAS's room-5 pads, applied one frame later from the +1 entry (see `run(..., align=True)`),
  reproduce the TAS frame for frame through 99 frames — including the jump at 17627–17629 and
  the landing — and then die: at room-5 frame +99 (`variants` frame 17689), x24 1115536
  (446.4 px short of the axe at 1229824), GES 11, `Player_X_Speed` 0. Sprite slots differ from
  the TAS's from that point.
* Copying the 7 bytes `$07A7-$07AD` (`PseudoRandomBitReg`) from the TAS entry makes the shifted
  entry replay the TAS's room 5 exactly (no divergence in 279 frames) and put the axe state at
  **17868 = TAS 17867 + 1**, i.e. 278 frames from control, the same as the TAS.
* Conclusion: the shift is carried by the PRNG phase, not by the player's physical state. The
  TAS's final-room input is PRNG-phase-specific, so `axe' = axe + Δ` is the right expectation
  but not automatically true for *replayed* inputs — room 5 has to be re-timed for the shifted
  phase (relevant to L1: the 271/277/278 search should be run per PRNG phase, or invariance
  shown).

## 6. Water speed cap (input to the room-4 lower bound)

For each frame, all 256 pads were played for one frame and the largest |Δx24| kept
(`prop84.py speed`):

| frame | max abs Δx24 | pad | Δx24 | speed |
|---|---|---|---|---|
| 16719 (room-4 start) | 32 | `$02` | −32 | 254* |
| 16730 | 128 | `$01` | +128 | 8 |
| 16745 | 352 | `$01` | +352 | 22 |
| 17000 | 384 | `$00` | +384 | 24 |
| 17300 | 384 | `$00` | +384 | 24 |
| 17400 | 384 | `$00` | +384 | 24 |
| 17410 | 384 | `$00` | +384 | 24 |

\* the 16719 row is the tail of the room-4 entrance (the player is still in the vertical pipe
exit), not a swim frame.

Max over 7 frames × 256 pads: **|Δx24| = 384**, i.e. 24 px/frame in 1/16-px units — the water
cap (`MaxRightXSpdData[1] = $18 = 24`, reached with `Player_State ≠ 0` and |speed| < 25 at
`$b51c`). At 24, pressing Right *holds* 24 (clamp), pressing nothing holds 24 (speed persists
outside `ImposeFriction`), and no pad produces > 24 or > 384. This is the assumption L2 says
must be proved before the 691 bound: it is consistent here at every sampled frame, on the
*physical* ground that the row selector only leaves row 1 when |speed| ≥ 25 and the only speed
writer that can raise speed is `ImposeFriction`, whose cap for |speed| < 25 is 24
(`notes/47`, ROM `$b51c`/`$b5cc`).

## 7. Caveats / open items for L2

* The `x & 0x0F == 0` fork at `$ddc6` (`beq ChkGERtn` — **no** timer write, so the next `dec`
  wraps `$06DE` to 255, +203 frames) was never exercised in these runs: every transition above
  had x phase 3 or 4 and timer 52. A search that *gains* frames must avoid landing the
  collision on a phase-0 frame; conversely, that fork is a 203-frame trap, not a shortcut.
  Worth a directed test in `tools/endgame/room4.py`.
* The collision frame depends on the A/bob phase, not only on x (§3), so the room-4 lower
  bound's "first frame at which the pipe tile is reached" needs the vertical state in the
  abstraction (or a proven monotone: earlier x ⇒ no later collision).
* Room-5 timing depends on the PRNG phase (§5). Since the PRNG advances once per frame, a
  Δ-frame gain in room 4 changes the phase by Δ; L1's final-room search is currently stated
  for one phase.

## 8. Raw per-frame trace, unmodified TAS (state index, pad, x24, Δx24, x, speed, state, y, `$06DE`, area `$0760`, GES `$000E`)

| frame | pad | x24 | Δx24 | x | speed | state | y | $06DE | area | GES |
|---|---|---|---|---|---|---|---|---|---|---|
| 17400 | 80 | 269776 |  | 29 | 24 | 1 | 117 | 0 | 3 | 8 |
| 17401 | 80 | 270160 | 384 | 31 | 24 | 1 | 117 | 0 | 3 | 8 |
| 17402 | 80 | 270544 | 384 | 32 | 24 | 1 | 116 | 0 | 3 | 8 |
| 17403 | 80 | 270928 | 384 | 34 | 24 | 1 | 115 | 0 | 3 | 8 |
| 17404 | 80 | 271312 | 384 | 35 | 24 | 1 | 115 | 0 | 3 | 8 |
| 17405 | 80 | 271696 | 384 | 37 | 24 | 1 | 114 | 0 | 3 | 8 |
| 17406 | 80 | 272080 | 384 | 38 | 24 | 1 | 114 | 0 | 3 | 8 |
| 17407 | 80 | 272464 | 384 | 40 | 24 | 1 | 113 | 0 | 3 | 8 |
| 17408 | 80 | 272848 | 384 | 41 | 24 | 1 | 113 | 0 | 3 | 8 |
| 17409 | 80 | 273232 | 384 | 43 | 24 | 1 | 113 | 0 | 3 | 8 |
| 17410 | 80 | 273616 | 384 | 44 | 24 | 1 | 112 | 0 | 3 | 8 |
| 17411 | 80 | 274000 | 384 | 46 | 24 | 1 | 112 | 0 | 3 | 8 |
| 17412 | 80 | 274384 | 384 | 47 | 24 | 1 | 112 | 0 | 3 | 8 |
| 17413 | 80 | 274768 | 384 | 49 | 24 | 1 | 112 | 0 | 3 | 8 |
| 17414 | 01 | 275152 | 384 | 50 | 24 | 1 | 112 | 0 | 3 | 8 |
| **17415** | 00 | 275536 | 384 | 52 | 24 | **0** | 112 | **52** | 3 | **2** |
| 17416 | 00 | 275680 | 144 | 52 | 9 | 0 | 112 | 51 | 3 | 2 |
| 17417 | 00 | 275808 | 128 | 53 | 8 | 0 | 112 | 50 | 3 | 2 |
| 17418 | 00 | 275952 | 144 | 53 | 9 | 0 | 112 | 49 | 3 | 2 |
| 17419 | 00 | 276096 | 144 | 54 | 9 | 0 | 112 | 48 | 3 | 2 |
| 17420 | 00 | 276224 | 128 | 55 | 8 | 0 | 112 | 47 | 3 | 2 |
| 17421 | 00 | 276368 | 144 | 55 | 9 | 0 | 112 | 46 | 3 | 2 |
| 17422 | 00 | 276496 | 128 | 56 | 8 | 0 | 112 | 45 | 3 | 2 |
| 17423 | 00 | 276640 | 144 | 56 | 9 | 0 | 112 | 44 | 3 | 2 |
| 17424 | 00 | 276784 | 144 | 57 | 9 | 0 | 112 | 43 | 3 | 2 |
| 17425 | 00 | 276912 | 128 | 57 | 8 | 0 | 112 | 42 | 3 | 2 |
| 17426 | 00 | 277056 | 144 | 58 | 9 | 0 | 112 | 41 | 3 | 2 |
| 17427 | 00 | 277184 | 128 | 58 | 8 | 0 | 112 | 40 | 3 | 2 |
| 17428 | 00 | 277328 | 144 | 59 | 9 | 0 | 112 | 39 | 3 | 2 |
| 17429 | 00 | 277472 | 144 | 59 | 9 | 0 | 112 | 38 | 3 | 2 |
| 17430 | 00 | 277600 | 128 | 60 | 8 | 0 | 112 | 37 | 3 | 2 |
| 17431 | 00 | 277744 | 144 | 60 | 9 | 0 | 112 | 36 | 3 | 2 |
| 17432 | 00 | 277872 | 128 | 61 | 8 | 0 | 112 | 35 | 3 | 2 |
| 17433 | 00 | 278016 | 144 | 62 | 9 | 0 | 112 | 34 | 3 | 2 |
| 17434 | 00 | 278160 | 144 | 62 | 9 | 0 | 112 | 33 | 3 | 2 |
| 17435 | 00 | 278288 | 128 | 63 | 8 | 0 | 112 | 32 | 3 | 2 |
| 17436 | 00 | 278432 | 144 | 63 | 9 | 0 | 112 | 31 | 3 | 2 |
| 17437 | 00 | 278560 | 128 | 64 | 8 | 0 | 112 | 30 | 3 | 2 |
| 17438 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 29 | 3 | 2 |
| 17439 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 28 | 3 | 2 |
| 17440 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 27 | 3 | 2 |
| 17441 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 26 | 3 | 2 |
| 17442 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 25 | 3 | 2 |
| 17443 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 24 | 3 | 2 |
| 17444 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 23 | 3 | 2 |
| 17445 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 22 | 3 | 2 |
| 17446 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 21 | 3 | 2 |
| 17447 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 20 | 3 | 2 |
| 17448 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 19 | 3 | 2 |
| 17449 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 18 | 3 | 2 |
| 17450 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 17 | 3 | 2 |
| 17451 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 16 | 3 | 2 |
| 17452 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 15 | 3 | 2 |
| 17453 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 14 | 3 | 2 |
| 17454 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 13 | 3 | 2 |
| 17455 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 12 | 3 | 2 |
| 17456 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 11 | 3 | 2 |
| 17457 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 10 | 3 | 2 |
| 17458 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 9 | 3 | 2 |
| 17459 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 8 | 3 | 2 |
| 17460 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 7 | 3 | 2 |
| 17461 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 6 | 3 | 2 |
| 17462 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 5 | 3 | 2 |
| 17463 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 4 | 3 | 2 |
| 17464 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 3 | 3 | 2 |
| 17465 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 2 | 3 | 2 |
| 17466 | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | 1 | 3 | 2 |
| **17467** | 00 | 278560 | 0 | 64 | 0 | 0 | 112 | **0** | 3 | 2 |
| 17468 | 00 | 278528 | −32 | 64 | 0 | 0 | 112 | 0 | 3 | 2 |
| 17469 | 00 | 0 | −278528 | 0 | 0 | 0 | 0 | 0 | 3 | 0 |
| 17470–17492 | 00 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 3 | 0 |
| **17493** | 00 | 1062912 | +1062912 | 56 | 0 | 0 | 240 | 0 | 3 | **7** |
| 17494 | 00 | 1062912 | 0 | 56 | 0 | 0 | 239 | 0 | 3 | 7 |
| 17495–17529 | 00 | 1062912 | 0 | 56 | 0 | 0 | 238…204 | 0 | 3 | 7 |
| 17530 | 00 | 1062912 | 0 | 56 | 0 | 0 | 203 | 0 | 3 | 7 |

(`17470–17492` and `17495–17529` are exactly linear repetitions — y decreasing by 1 per frame —
and are collapsed for length; the full 131-row dump is what `prop84.py trace` prints.)

## 9. Verification record (branch move to `feature/l2-water-cap`)

The maintainer reset `origin/main` to `5c292d2` (the L2 handoff commit) and asked for this work to
live on its own branch and for the claims to be re-checked there.

**Branch state.** `feature/l2-water-cap` = `ea06257`, whose parent is `5c292d2`; no rebase was
needed and none was done. Nothing from this work was ever on `main`:
`git merge-base --is-ancestor ea06257 origin/main` was false while `origin/main` was still at
`0095211`, and `git log 5c292d2..origin/main -- tools/endgame/cgen84.py tools/endgame/fast84.py
tools/endgame/prop84.py notes/scratch/prop84.md` was empty. The only untracked leftovers of the
old tree (the two generated `gen84*.rs`) are now gitignored.

**Provenance.** The measurements above were first taken on the old L2 worktree HEAD `90b44a2`.
`git diff --stat 5c292d2 90b44a2` is `AGENTS.md | 13 +` and *nothing else* — every file under
`tools/`, `notes/`, the ROM and the movies is identical between that tree and the new base, so no
number here can have depended on a commit that the reset dropped.

**Re-ran on the branch (2026-11-25), same numbers as §2–§6.** `trace`: room-4 control 16719,
collision 17415 (x 52, `$06DE` = 52), walk end 17438, blackout 17467, load 17493 (x24 1062912,
GES 7), room-5 control 17589, axe state 17867. `prop --nd 4`: all 16 `del`/`ins` rows reproduce,
including the three special ones (`del@17412+2` → no transition; `ins@17412+2`/`+3` → Δ0 with a
0-byte entry diff). `speed`: max |Δx24| over 7 frames × 256 pads is still 384. `prng`: entry diff
still the same 11 bytes (`$0040`, `$0306`, `$077F`, `$07A7-$07AD`, `$07FA`), `+1` raw dies at
17908, `+1` with the TAS PRNG bytes gives 278 frames.

**New machine check — §3's "byte for byte" is now a script, not a one-off.** `prop84.py replay
--lo 17400 --hi 17867` (and `--lo 16719 --hi 17420`) replays the TAS tail from a mid-room
savestate and compares the *entire* 13 574-byte savestate with the cached window state after every
frame; both report `byte-identical to the cached window (worst diff 0 byte(s))`. The window cache
is per-worktree `.cache/`, so this also re-derives it from the booted ROM rather than trusting a
copied file.

**Unchanged, still open.** §7 stands as written: the 24 px/frame figure is measured at every
sampled frame plus the `$b51c`/`$b5cc` argument, not a proof, and the `x & 0x0F == 0` fork at
`$ddc6` is still unexercised.
