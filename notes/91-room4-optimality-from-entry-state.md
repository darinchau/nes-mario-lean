# 91 — Room-4 optimality from the entry state: the proof, and what it still assumes

Companion to `notes/90-vram-0400-room4.md` (the open question) and `notes/85-vertical-rooms-optimality.md`
(the 275152/275536 observation). This note answers the user's request: *"prove optimality of room 4
conditioned only on the entry state — or find a counterexample"*.

**Result: a proof exists, and no counterexample exists.** The theorem

> from the room-4 entry state (`GES = 8`, `x24 = 14336`, `$57 = 0`, `y = 368`, page 4) the sideways-pipe
> exit cannot happen before frame 696, and the HappyLee TAS does it on frame 696 (so `N* = 696`)

is derived from three lemmas, two of which are ROM facts (`L1`, `L2`) and one of which is a measured
threshold (`L3`). Two residual assumptions are named in §5; neither is a search question any more.

---

## 1. `L1` — the motion ledger (ROM, exact)

```
$d786  MoveObjectHorizontally (a = $57 for the player, x = 0)
       sta $01        ; $01 = a<<4            (sub-pixel increment, low nybble of a * 16)
       lsr A / lsr A / lsr A / lsr A          ; A = a>>4 (logical)
       cmp #$08 / bcc / ora #$f0              ; sign-extend to the high nybble
       sta $00                                 ; hi byte of the increment
       ldy #$00 / sty $02                      ; $02 = 0
       bpl ... / dey                           ; $02 = $ff if the increment is negative
       ; then a 3-byte add ($02:$00):$01 into ($6d):($86):($0400)
```

so the player's `x24 = ($6d<<16) | ($86<<8) | $0400` changes by **exactly `16·$57`** per frame
(24-bit two's complement add, carry-propagated): `Δx24 = 16·$57`.

Other writers of the three bytes (whole-ROM scan: `$86` 15 refs, `$6d` 31 refs, `$0400` 4 refs):

* `$df4b ImpedePlayerMove` — the response to every block collision: writes `$86`/`$6d` by `+{-1,0,+1}`
  at most (a carry chain from `$0400 = $ff`), and sets `$57 = 0`. Net `Δx24 ≤ 0`.
* `$0400`'s other 3 refs are the VRAM-buffer store `sta $0400,x` (`$f2d7`, `$f63b`, `$f6a5`) — the
  `Vram.lean` channel of `notes/90`, gated by the 3.8-frame write budget. See §5 (A).

Together: **`x24(t) = 14336 + 16·Σ_{m=16719}^{t-1} $57(m) − (impede losses)`**, `x24` is non-decreasing,
and the losses are non-negative. Re-measured on the HappyLee movie over 16719..17590: the identity holds
on every frame where no impede fires, and every deviation is an exceedance (impedes / vertical).

## 2. `L2` — the speed bound (ROM + DP, exact)

`$57` obeys the automaton of `notes/85` §2 (`ImposeFriction` `$d775`: `+$98` with B pressed, `+$130`
otherwise, saturating at `24`; skid mode `$0704` resets `$57` to 0 on the frame the direction request
flips). The per-frame bound `s' ≤ min(s + maxfriction(c), 24)` therefore holds for *every* pad, and the
DP over `B × S` gives `max Σ$57 = 16301` for `N = 695` frames (`16325` for `N = 696`; `16304` is the
first value that exceeds the exit threshold).

## 3. `L3` — the exit threshold (measured, monotone, exact to the byte)

The sideways pipe is not a position compare: it is the block-buffer side check.

```
$dd5e  DoPlayerSideCheck   y = $eb+2, counter $00 = 2
$dd73  BlockBufferColli_Side   x_adder from BlockBuffer_X_Adder[y]
$dd9c  ChkSideMTiles -> ChkJumpspringMetatiles (bcc) -> $ddbb ChkPBtm
$ddbb  cpy #$00 (Player_State must be 0 = landed)
       ldy PlayerFacingDir / dey / bne StopPlayerMove   (must face right; the pad sets it
                                                        earlier in the same frame)
       cmp #$6c (sideways pipe) / cmp #$1f (water pipe)  ; else StopPlayerMove
$ddf0  ChkGERtn: GameEngineSubroutine must be 8 (player control) exactly;
                7 (entrance) or anything else -> leave.  Then GameEngineSubroutine = 2 (= exit)
```

`BlockBufferCollision` (`$e3f0`) builds the column from `SprObject_X_Position + X_Adder` and the *page*
bit only — **the sub-pixel `$0400` does not enter the collision**. The slot is
`((page&1)<<4) | (($86 + 13) >> 4)`, a 5-bit window index, and `GetBlockBufferAddr` maps it straight into
`Block_Buffer_1`; so the test is `slot(x + 13 px) == pipe slot` and, because the scroll moves in whole
16-px columns, the window index is just the absolute column mod 32 — the test is *absolute*:

> the exit fires iff `x24 + 13·256 >= 68·256·16`, i.e. **`x24 >= 275200`** (level block column 68).

The adder is 13 px = the `BlockBuffer_X_Adder` entry `$0d` used by the side check (the measured flip
pins it to exactly 13: the threshold lies in `(275188, 275204]` and 275200 is the only column multiple in
that window).

Measured (tools/vram/room4_exit.py, frozen at the TAS's frame-17414 state, `$57` forced to 24 so that
the tested point is exactly `X`, pad `$01`, state 0, facing right, y = 368):

```
X    274944 .. 275184  (16 px steps)  ->  GES stays 8    (tested column 67)
X    275200 .. 275568  (16 px steps)  ->  GES = 2        (tested column 68)
```

i.e. a clean flip when `$86` goes 50 -> 51: **`x24_min = 275200`**, absolute, 48 units (0.19 px) above
the DP maximum at 695 frames and 336 below the measured 696-frame position (275536). The earlier
`275152 < T <= 275536` bracket of `notes/85` is resolved. (Grounded frames are rare — the TAS is airborne
for all of room 4 except frames 16732..16741, 16801, 17054 — so the exit is made from a *landing*: state
1 at the start of frame 17413, landing sets state 0, and the collision then uses the post-move x.)

## 4. Theorem

Suppose `GES = 2` first happens on frame `t` (the exit frame), `t − 16719 = N < 696`. The exit test uses
the *post-move* position of frame `t` (`PlayerMovementSubs` runs before `PlayerBGCollision` in the same
frame), so

```
x24(t+)  =  14336 + 16·Σ_{m=16719}^{t-1} $57(m) − losses      (L1)
        ≤  14336 + 16·16301 = 275152                          (L2, N ≤ 695)
        <  275200 = x24_min                                   (L3)
```

and `ChkPBtm` cannot see the pipe. Contradiction, so `N ≥ 696`; frame 696 is attained (the TAS, `Σ =
16325 ≥ 16304`). **`N* = 696`.** Note the margin: 21 speed units of slack at 696 (16325 vs 16304
required) and 48 sub-pixel units of position slack at 695.

## 5. What the proof still assumes � **both closed in notes/92**

**(A) [CLOSED, notes/92 �5]** the collision reads `$86 + 13` only, never `$0400`, so no `$0400` write
can move the threshold; and the only gameplay store into it (the `$bf34` pipeline copy) is dormant here.

**(A, original statement) `$0400` is not written by the VRAM buffer inside room 4.** `L1` is conditional on it; a single
`b ≥ 48` landing would add up to 255 units per frame. `notes/90` already bounds the budget (a buffer
write costs >= 3.8 frames of stall, so a 695-frame strategy can afford at most 2), and the whole-movie
scan shows no stored `b ≥ 48` in the room. The formal statement is the `Vram.lean` occupancy lemma.
Note this assumption is *not* used in `L3`: even a free `$0400` would have to move `$86`'s column, and
`$86` is pinned by `L1`'s other two bytes.

**(B) [CLOSED, notes/92 �3]** the cell can only hold column 68 (`$6c`) or the previous even page's
column 36 (`$00`), and the renderer is measurably ahead, so staleness can only delay the entry.

**(B, original statement) The column renderer is never behind the scroll in this corridor.** Given the slot arithmetic of
§3 the threshold is absolute, so the only way `L3` can be off by a column (which would move it to
274944, below the DP maximum) is a *stale* block-buffer slot, i.e. the pipe's column rendered one
column late. A column render takes 1-2 frames (`Pending_Draw`/`ScrollLock`, `$19`/`$1a`) while at the
cap speed the scroll advances 16 px only every ~10.7 frames, so no lag is possible here; the check to
run is the paced-render edge of `ScrollHandler`/`AreaParserTask`, not a search. All frozen trials above
use the 17414 buffer, which already holds column 68 in slot 4 (i.e. fresh).

## 6. Next

1. **Paced-render check** for (B): confirm the `Pending_Draw` pacing cannot fall a column behind at
   24 px/frame (10-20 lines of ROM reasoning), which closes assumption (B).
2. **Arm A** (`notes/90`): hill-climb `$0340` inside room 4, then the `Vram.lean` span/occupancy lemma
   for (A).
3. If (B) ever fails: a 695-frame counterexample must be a DP-optimal schedule whose render phase puts
   column 68 in slot 3; the DP tail is forced (666 frames at cap 24), so only the jump timing in the
   first ~30 frames would be free — enumerable in seconds.
