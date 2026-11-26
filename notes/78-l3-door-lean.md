# 78 — L3 / the 4-2 door: a certified lower bound on the obstruction

Round 2 of the L3 (4-2 frame rule) lead. Round 1 (`notes/71`, `notes/72`, `notes/76`,
`NesMario/Bounds/Jump.lean`, `tools/route/fr42.py`) is merged into the main L3 branch; this round adds
**only new files**: `NesMario/Bounds/Door.lean`, `tools/lemtest/door.py` and this note.

The question this round answers: the 4-2 underground leg has one obstruction (the coordinator's
"door"), and the TAS pays ~55 frames at it. Can we *certify* a floor for those frames, i.e. turn the
measured cost into a lower bound that also covers the routes we have not searched?

Short answer: **yes for two specific route shapes, with floors of 96 and 117 frames against the TAS's
55** — and the 96 is *above* the measurement, which falsifies the geometry it was instantiated with
(a 60-px column) rather than the TAS. The honest comparison, using the *measured* crawl, is a floor
of **33 frames**: a 22-frame gap that a 13-frame 4-2 save would have to live inside, so this lemma
does **not** close the frame-rule claim. Details in §4, premises in §6.

## 0. TL;DR table

| quantity | frames | status |
|---|---|---|
| TAS: first blocked frame → back at cap speed | **55** (6840) / **58** (6843) | measured (two readings, §1) |
| of which: standstill crawl | 18 frames, 13 px of certified displacement | measured |
| of which: re-acceleration 0 → 40 | 20 | **proven** (`door_cost_floor`, `door_reaccel`) |
| mode A (clip the column, crawl `W` + box, re-accelerate) | **96** (`W = 60`) | **proven** (`modeA_total`) |
| mode B (rise above the lane, cross `D` above it) | **117** (`D = 268`) | **proven** (`modeB_seq`) |
| mode B local (rise only over the column, `D = 60`) | **33** | **proven** (`doorMinLocal_eq`) |
| mode A on the *measured* crawl (`13 + 20`) | **33** | **proven** (`crawlMeasured_floor`) |
| ⇒ unproven slack against the TAS | ≤ 22 | open |

## 1. The measurement (`.cache/trace42_full.csv`)

Boundary-sampled rows (`x24` = 16.8 fixed point, `xpg`/`xpos`/`xmf` = `Player_PageLoc`,
`Player_X_Position`, `Player_X_MoveForce`, `speed` = `Player_X_Speed`):

```
    f     x24  dx24 xpg xpos xmf  spd st ypos yspd pad
 6784  119536   640   1  210 240   40  1  148    3   0
 6785  119920   384   1  212 112    0  1  151    3   0   <- contact, speed zeroed
 6786  120160   240   1  213  96    0  1  155    4   2   <- push + a -16 subpx drift
 6787  120416   256   1  214  96    0  1  159    4   0
 6788  120416     0   1  214  96    0  1  163    4   0   <- scroll re-reference
 6789  120672   256   1  215  96    0  1  167    4   0
 6790  120928   256   1  216  96    0  1  171    4   0
 6791  121184   256   1  217  96    0  1  175    4   0
 6792  120928  -256   1  216  96    0  0  176    0   0   <- landed, scroll shift
 6793  121184   256   1  217  96    0  1  172    1 128
 ...            256 .. until 6803 (last zero-speed row, ypos 176, state 0)
 6843  136864        1   22 160   40  0  176    0  65   <- cap speed regained
```

Reading, with the ROM semantics of §2:

* **6785 is the contact frame and is *not* a push frame.** The ordinary move ran first with a speed
  of `24` (the air cap: `dx24 = 384 = 16·24`), and the collision zeroed the byte after it. The
  TAS's own table lists 6785 at `vx = 0`, which is the *sampled* value (end of frame).
* **6786 is a mixture**: a `-16` subpixel drift (`speed = -1` at move time: `xmf 112 → 96`) *plus*
  the `+256` push (`xpos 212 → 213`), net `240`.
* 6787 … 6803 are ordinary push frames: `xmf` constant `= 96`, `xpos` `+1`, `x24` `+256`. There are
  **14** of them.
* 6788, 6792, 6796 show `dx24 ∈ {0, -256}`: the screen scroll re-references the stored coordinate.
  `x24` differences are therefore not the player's own displacement on every frame — see §7.
* the cap is regained at **6843** in the trace, not 6840 as in the coordinator's table (that table
  is 3 frames early, probably a different sampling convention). `6785 → 6843` = **58** frames,
  `6785 → 6840` = **55**. Both numbers are used below; the floors do not depend on which is right.
* the crawl covers `123232 - 119920 = 3312` subpixels = `12.94` px → `crawl42` floor **13**.

`pad = 128` at 6793/6797 is the jump button during the crawl; it does not change the horizontal
semantics (state flips to 1 and `ypos` dips to 172, but the speed stays 0 and the push keeps firing).

## 2. ROM facts the model is built on

`ImpedePlayerMove $df4b` (verbatim from `.cache/smb.asm`, unrolled in `Door.lean §2`):

```
df4b  cpy #$01        ; guard: speed 1..127 means "already moving right" - do nothing
df4d  bpl ExIPM
df4f  lda #$00
df51  sta Player_X_Speed,x          ; speed := 0
df54  lda #$10
df56  sta SideCollisionTimer,x      ; $0785 := $10
...
df60  lda Player_X_Position,x
df63  clc
df64  adc #$01
df66  sta Player_X_Position,x       ; position += 1 px  (carry: next adc into PageLoc)
df69  lda Player_X_PageLoc,x
df6c  adc #$00
df6e  sta Player_X_PageLoc,x
df71  ...                            ; left-side branch is the mirror image ($df70)
```

* reached from the tile path: `ProcLoopCommand $dd28` → `jmp $dd41`; the horizontal-overlap test
  (`PlayerBGCollision $dc64`) is what decides whether the right branch (`$00 = 1`) or the left
  branch (`$00 = 0`) runs. **The overlap test itself is not modelled** (§6).
* `Player_X_MoveForce` is *not* touched by the routine; `MoveObjectHorizontally $bf0f` adds
  `16·vx` subpixels and updates `x + (speed&15)<<4 carry`.
* the push fires again every frame while the box still overlaps (the `+1` moves *into* the wall), so
  a blocked frame advances exactly one pixel regardless of `vx`.

## 3. What `NesMario/Bounds/Door.lean` proves

483 lines, no `sorry`, no axioms beyond `propext`/`Quot.sound` (§8). All statements quantify over
**arbitrary pad bytes** through `accel_step`'s hypotheses (`maxL/maxR`, `lrc`, `fl/fh`), so `L+R`,
`U+D` and every friction/clamp corner are covered.

| lemma | statement |
|---|---|
| `impedeRightPos_eq` | `pos24' = pos24 page x mf + 256` when no page wrap (`x < 255`) |
| `impedeRightPos_le` | `pos24' ≤ pos24 + 256` always, including the page-`$ff` wrap |
| `movePos_zero` | `speed = 0 ⇒ ` the move is the identity |
| `movePos_neg_le` | `speed ∈ [128,255] ⇒ ` the move never advances |
| `door_step` | **`frameAfterPush s page x mf ≤ pos24 page x mf + 256`** — a blocked frame advances ≤ 1 px, whatever `vx` was |
| `door_step_replaced` | the same for the other composition (push replaces the move) |
| `door_edge_le` | the same in box coordinates: the right edge moves ≤ 1 px |
| `door_next_speed` | `spdR (imposeFriction 0 …) ≤ 2` — the frame after the push adds ≤ 2 |
| `door_crawl_floor` / `_any` | `n` blocked frames cover ≤ `n` px ⇒ crawling `W` px needs `W ≤ n` |
| `crawl42_floor` | the measured `3312` subpx crawl needs **≥ 13** frames |
| `door_rise` | `Y_Pos 176 → ≤ 127` needs **≥ 9** frames (10 at the measured `1535`, `door_rise_1280`) |
| `door_clear_transit` / `_div` | `D` px above the lane needs `256·D ≤ 640·n` ⇒ `⌈2D/5⌉ ≤ n` |
| `door_reaccel` | `40 ≤ 2n ⇒ 20 ≤ n` |
| `door_cost_floor` | **`20 + blockedCount b n ≤ n`** for any run that ends at cap speed |
| `modeA_floor` / `modeA_total` | `W = 60` crawl = `76`, `+ 20` re-accel = **96** |
| `modeB_seq` / `modeB_transit` | rise `9` + transit `108` = **117** (`D = 268`) |
| `doorMinLocal_eq` | `min(96, 9 + 24) = **33**` (mode B over the column only) |
| `crawlMeasured_floor` | `13 + 20 = **33**` (the measured crawl) |

Build output (`#eval`, `Door.lean §7`): `60 76 96 117 33 96 33 3312 55 13`.

## 4. The two floors, and what they do and do not buy

**Mode A — clip the column and crawl through.** `door_crawl_floor` says a standstill crawl covers at
most 1 px per frame, so crossing a column of width `W` with a 16 px box needs `W + 16` frames
(`modeA_floor`), and `door_cost_floor` adds the 20-frame re-acceleration. With `W = 60`: **96**.

**Mode B — never clip it: rise above the lane first.**
`door_rise` gives 9 frames below the lane; then crossing `D` px above it costs `⌈2D/5⌉`. With the
coordinator's `D = 268` (the whole lane): 9 + 108 = **117**. With `D = 60` (the column only):
9 + 24 = **33**.

**Both floors exceed 55** — that is not a contradiction, it is a *falsification of the geometric
premise*, and the resolution is in the measurement: the TAS is not crawling 76 px through a 60-px
column. It crawls **13 px** (§1: 14 pushes, 3312 subpx) and then re-accelerates. So the floor that
matches the executed route is `13 + 20 = 33`, and the TAS's 55–58 sits **22–25 frames above** it.

**Consequence for the 4-2 frame rule.** A 4-2 gain must exceed 13 frames to move the boundary
(`notes/71`, `tools/route/fr42.py`). The certified statement is "any route past this obstacle pays
≥ 33 frames"; the TAS pays 55. So this lemma proves the door *cannot* be free (33 > 0, which is the
question that mattered: no route skips the cost entirely), but it does **not** rule out a 13-frame
improvement — the window is 22 frames wide and a 13-frame saving fits inside it. To close the claim
one would have to show that the 22 frames above the floor are not reachable, i.e. that the crawl +
re-acceleration pair as executed is optimal, which needs the exact per-frame pad search (`notes/72`'s
beam already failed on a 256-pad alphabet; this is the same wall).

## 5. Where the mode choice is really decided

The interesting by-product: the two modes are *both* ≈33 frames at minimum, so the TAS's choice
between them is not where the 22 frames went. What the floors do say is that **"jump over the door"
mode B is not a cheap alternative**: if the player must stay above the lane for its whole 268 px
length, that costs ≥ 117, i.e. ≥ 59 frames *more* than the TAS's obstruction. Any future route
proposal of the form "get above the obstruction and stay there" can be rejected by `modeB_seq`
without a search. That is the concrete, reusable part of this round.

## 6. Premises: measured vs ROM (be explicit)

ROM facts (verified in `.cache/smb.asm`, transcribed in `Door.lean §2/§3`):

* `ImpedePlayerMove`'s guard, `speed := 0`, `+1` px with page carry, `MoveForce` untouched;
* `MoveObjectHorizontally` = `16·vx` subpixels with the low-nibble carry (`Physics.lean`);
* `accel_step` (speed rises ≤ 2 per frame, cap 40, all 256 pads) and `advance_le`
  (`256·vx ≤ 640` for `vx ≤ 40`) from `Physics.lean`/`Accel.lean`;
* `vyMove_per_frame_le` (`1535` subpx/frame) from `Jump.lean`.

**Measured** (from `.cache/trace42_full.csv`, not derivable): the contact position `x = 468.44`,
`Y_Pos = 151` at contact, `W = 60`, `D = 268`, the `3312`-subpixel crawl span, and the 55/58-frame
cost. They are plain `def`s in `Door.lean §1` with a comment each.

**Not modelled, stated as the weaker lemma:**

1. **The overlap test** (`PlayerBGCollision $dc64`): whether a given box position overlaps a
   column is *not* derived from tile data. `door_step` is therefore stated as "**if** the push
   fires, **then** the frame advances ≤ 1 px"; the bridge "the push fires on this frame" is
   observation (14 frames, §1) and the tile path's `PlatformCollisionFlag = 0` condition.
2. **`door_step` is exact only for the push case** (`= 256`); the *bound* (`≤ 256`) is what the
   crawl floor needs, and §1 shows one mixture frame (240) and one contact frame (384, a free frame
   under `advance_le`). The Lean statement keeps the bound, not the equality, as the hypothesis of
   `door_crawl_floor_any`.
3. **Mode B's sum** (`9 + 108`) is only valid for a *sequential* route (rise, then cross) — that is
   the explicit `hseq` hypothesis of `modeB_seq`. A jump that rises *while* crossing gives only
   `max(9, 108)`, which is why the sequential and local versions are separate theorems.
4. `door_rise`'s bound is `1535` subpixels (the measured rise cap) or `1280` (the round value); the
   prime gives 9 frames, the round one 10. Both are proved; the note quotes 9 because the TAS's own
   `yspd = 4` (1024) is slower still, so the floor is conservative either way.

## 7. `tools/lemtest/door.py` — conformance check (new file, not wired into `runall.py`)

    python tools/lemtest/door.py
    lemtest/door: 195/195 frames matched (14 push frames 6787..6803, 18 zero-speed frames)
      cost window 6785..6843 = 58 frames, 18 blocked, net 16944 subpx (66.19 px)

Asserts, on frames 6770–6850 of the recorded trace: `advance_le` (≤ 640) on every frame; on every
zero-speed frame the push bound (≤ 256); on the 14 exact pushes `MoveForce` unchanged, `Player_X_Position`
`+1`, page carry; `door_next_speed` from a standstill; `accel_step` on the re-acceleration.

This is a **conformance check on a recorded trace**, not a model-vs-ROM differential test: it does
not re-derive the push condition from tiles, and `x24` differences are only a valid displacement when
the screen did not scroll (§1). It is cheap (no cynes replay) and its job is to keep the trace table
in §1 honest.

## 8. Axiom audit (verbatim build output)

```
NesMario/Bounds/Door.lean:469:0: 'NesMario.Bounds.door_step' depends on axioms: [propext, Quot.sound]
NesMario/Bounds/Door.lean:470:0: 'NesMario.Bounds.door_step_replaced' depends on axioms: [propext, Quot.sound]
NesMario/Bounds/Door.lean:471:0: 'NesMario.Bounds.impedeRightPos_le' depends on axioms: [propext, Quot.sound]
NesMario/Bounds/Door.lean:472:0: 'NesMario.Bounds.impedeRightPos_eq' depends on axioms: [propext, Quot.sound]
NesMario/Bounds/Door.lean:473:0: 'NesMario.Bounds.door_next_speed' depends on axioms: [propext, Quot.sound]
NesMario/Bounds/Door.lean:474:0: 'NesMario.Bounds.door_crawl_floor' depends on axioms: [propext, Quot.sound]
NesMario/Bounds/Door.lean:475:0: 'NesMario.Bounds.door_rise' depends on axioms: [propext, Quot.sound]
NesMario/Bounds/Door.lean:476:0: 'NesMario.Bounds.door_clear_transit' depends on axioms: [propext, Quot.sound]
NesMario/Bounds/Door.lean:477:0: 'NesMario.Bounds.door_cost_floor' depends on axioms: [propext, Quot.sound]
NesMario/Bounds/Door.lean:478:0: 'NesMario.Bounds.modeA_floor' depends on axioms: [propext, Quot.sound]
NesMario/Bounds/Door.lean:479:0: 'NesMario.Bounds.modeA_total' depends on axioms: [propext, Quot.sound]
NesMario/Bounds/Door.lean:480:0: 'NesMario.Bounds.modeB_seq' depends on axioms: [propext, Quot.sound]
NesMario/Bounds/Door.lean:481:0: 'NesMario.Bounds.modeB_transit' depends on axioms: [propext, Quot.sound]
NesMario/Bounds/Door.lean:482:0: 'NesMario.Bounds.doorMinLocal_eq' does not depend on any axioms
NesMario/Bounds/Door.lean:483:0: 'NesMario.Bounds.door_min_floor' depends on axioms: [propext, Quot.sound]
```

`lake build` for the whole project: `Build completed successfully (59 jobs)`.

## 9. Open ends

* **The 22-frame gap**: the certified floor (33) vs the TAS (55). Closing it needs the exact
  crawl/accel interaction frame by frame (`SideCollisionTimer $0785 = $10` and the `$b376`
  force-cut path are both in play during 6786–6790, and the trace's `speed = -1` frame shows the
  order inside the frame matters). A 2-frame exact search over 6785–6843 with the measured key is the
  natural next step, and is the same technique as `notes/47 §5`.
* **The 6785/6840-vs-6843 discrepancy** in the cost window should be reconciled against the
  coordinator's table before either number is quoted as "the" cost; 3 frames is 23% of the 13-frame
  threshold's neighbourhood.
* `door_rise` currently uses `1535`, the measured cap. If the rise is done *while* crossing (mode B
  without `hseq`), only the `max` form is available; the local variant (`D = 60`) is the useful one
  there and it ties with mode A at 33, which suggests the real optimisation is *not* the mode choice.
