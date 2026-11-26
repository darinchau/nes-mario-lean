# 92 — Room 4: closing lemmas (A) and (B) of notes/91

*Follow-up to `notes/91-room4-optimality-from-entry-state.md` (round 8-4). User asked (m00174):
"close out the two lemmas where possible".*

Both close. **(A) dissolves** (the trigger does not read `$0400`, so the ledger's sub-pixel
bookkeeping is irrelevant), and **(B) closes on content**, not on renderer timing: the
block-buffer cell the side check reads can only ever hold the pipe (`$6c`) or the empty
column of the *previous* even page (`$00`), so a stale buffer can only **delay** the entry.
A kill-poke makes the causality direct.

The two tools are `tools/vram/room4_scan.py` (cell predicate + block-buffer dump + GES-8→2
detector) and `tools/vram/room4_exit.py` (frozen-frame trials; see §6 for why its grid is
**not** used below).

---

## 1. The predicate, from the ROM only

`DoPlayerSideCheck` (`$dd5e`) runs two halves with the adder offset `y = $eb+3, $eb+4`:

```asm
dd5e: ldy $eb      ; player's block-buffer adder offset
dd60: iny / iny    ; +2 for side collisions
dd64: sta $00      ; counter = 2
dd66: SideCheckLoop  iny        ; first pass: y = $eb+3, second: y = $eb+4
dd69: lda $ce / cmp #$20 / bcc BHalf / cmp #$e4 / bcs ExSCH   ; status-bar / below-screen skip
dd73: jsr BlockBufferColli_Side
```

`BlockBufferColli_Side` → `BlockBufferCollision` (`$e3f0`) with `X_Adder = BlockBuffer_X_Adder[y]`
(`$e3b0`):

```
e3b0: 08 03 0c 02 02 0d 0d 08 03 0c 02 02 0d 0d 08 03 0c 02 02 0d 0d 08 00 10 04 14 04 04
       ^0        ^3 ^4 ^5 ^6              ^15        ^17^18 ^19^20   (indices used below)
```

The offset `$eb` is set once per frame by `PlayerBGCollision` itself (`$dcab`–`$dcae`) from
`BlockBufferAdderData` (`$e3ad` = `00 07 0e`), with `y = 2` for a big player / crouching, `y = 1`
for swimming, `y = 0` for small:

```
dc98: ldy #$02            ; default
dc9a: crouching? -> Done   dc9f: PlayerSize != 0? -> Done   dca4: dey   dca8: swimming? -> Done   dcaa: dey
dcab: lda BlockBufferAdderData,y  ->  $eb
```

The route's Mario is **big** (`PlayerSize $0754 = 1`, not crouching), so `$eb = $0e = 14`, and the
side check's two passes use `y = 17,18` and then `y = 19,20`:

```
BlockBuffer_X_Adder[17..20] = 02 02 0d 0d      left half 2 px, right half 13 px
BlockBuffer_Y_Adder[17..20] = 18 18 18 18      row = (($ce + 18) & $f0) - $20
```

so the **13 px adder is the right half** (`$e421`'s pass-2 adders) and the 2 px adder is the left
half the code tries first; small Mario would use `y = 3,4 / 5,6`, whose adders are the same
`02 02 0d 0d` — the threshold is independent of the power-up state. (Reading `$eb` at a frame
boundary gives garbage, e.g. 72/160/232: enemies reuse the byte at `$e108`. It is only meaningful
inside `PlayerBGCollision`.)

`BlockBufferCollision` stores `X_Adder + SprObject_X_Position` (`$e3f7`) with the page carry
(`$e3fb`–`$e3ff`, `& $01`) and the callers turn that into the window:

```
BlockBufferColumnPos ($06a0) = ((page & 1) << 4) | (((($86 + 13) & $ff) >> 4))
BlockBufferAddr   ($9bdd)    : high nibble -> Block_Buffer_1 ($0500) / Block_Buffer_2 ($05d0)
GetBlockBufferAddr ($9be1)   : low nibble is *added* to the base low byte -> the slot is
                               `($86 + 13) & 15`
row offset ($e40d-$e418)     : row = (($ce + Y_Adder) & $f0) - $20, 16-byte stride
                               at the pipe $ce = $70 and Y_Adder = $12 -> (0x70+0x12)&$f0-$20 = 0x60
```

`ChkPBtm` (`$ddbb`) then gates on `Player_State = 0`, `PlayerFacingDir = 1` (right) and
metatile `$6c` (sideways pipe) or `$1f` (water pipe), and sets `GameEngineSubroutine = 2`.
The collision runs **after** the frame's horizontal move, so the tested `$86` is the
post-move one.

Therefore, on an even page, the right half reads `buffer1[0x60 + 4]` iff `$86 + 13 >= 64`, i.e.
`$86 >= 51`, i.e. **`x24 >= 275200`** in page 4 — the ROM statement of notes/91's L3, with the
constant 13 now derived rather than measured. The left half (2 px) needs `$86 >= 62`
(`x24 >= 278016`) and is therefore never the earlier trigger; the crossing frame is exactly the
one whose *post-move* `$86` first reaches 51.

## 2. The content of that cell (measured)

`tools/vram/room4_scan.py --map 17414`, frame 17414 (`$6d=4 $86=50 $0400=208`, state 1,
y = 368, i.e. one frame before the move that fires):

```
Block_Buffer_1 ($0500)                 Block_Buffer_2 ($05d0)
row 0x50  00 00 00 00 6b 62 ...        row 0x50  00 ...
row 0x60  00 00 00 00 6c 62 ...        row 0x60  00 ...
rows 0x10-0xa0  00 00 00 62 ...        all rows  00 except 0x00/0xb0/0xc0 = 62
```

So slot 4 of the side row holds `$6c` (pipe bottom) and slot 4 of row 0x50 holds `$6b`
(pipe top, which `ChkPBtm` explicitly does **not** treat as an entry). Slots 0–3 are `00`,
slots 5+ are `62`. The cell test at the threshold:

| `x24` | `$86` | slot `($86+13)>>4` | cell | fires |
|---|---|---|---|---|
| 275152 | 50 | 3 | `00` | no |
| 275184 | 49 | 3 | `00` | no |
| **275200** | **51** | **4** | **`6c`** | **yes** |
| 275536 | 52 | 4 | `6c` | yes |

and the TAS's GES 8→2 transition is at frame 17414, with `x24 275152 -> 275536`
(the move lands at `$86 = 52`): `room4_scan.py` reports
`frame 17414: x24 275152 -> post 275536 (page 4 slot 4, tile $6c, speed 24, state 1)`.

## 3. (B) closed: staleness can only delay

`buffer1` holds the columns of one *even* page, so slot 4 of row 0x60 is
`level column 16*(P/2) + 4`, where `P` is the last even page the parser rendered:

- `P = 4` → column 68 → `$6c` (§2);
- `P = 2` (one page stale) → column 36 → measured **`00`** at frame 17248 (the player is in
  page 3 there and `buffer1` still holds the page-2 block: row 0x60 is all `00`);
- `P = 0` → early room, also no pipe.

A false **early** entry is the only thing (B) had to exclude, and it would need `P = 4` while
the player is left of column 68. At page 2 the slot-4 condition `$86 >= 51` is reachable
(x24 ≈ 144 128), but the parser cannot be two pages ahead: the rendered window is 16 columns
wide (`ParsedColumns`-style window), so while the player is in page 2 the right edge is at
column `32 + 19 = 51 < 64`. Measured direction of the lag: `buffer1` **already** contains the
page-4 content at frame 17300 (`$6c` in slot 4) while the player is still in page 3, i.e. the
renderer is ahead by ~10 columns at the crossing, not behind. On odd pages the window hits
`Block_Buffer_2`, which has no pipe in that row at all (§2), so page 3/5 cannot fire either.

Hence: `x24 < 275200` ⟹ no fire, for every renderer phase, i.e. (B) holds unconditionally.

**Empirical confirmations along the run's own trajectory.** `room4_scan.py --window` lists every
frame whose *post-move* side window covers slot 4, with the cell it read (the row moves with the
player's y, so different rows are exercised):

| page | frames | cell |
|---|---|---|
| 0 | 16719–16748 | `00` (row 0x80) — *including* grounded, facing-right frames 16719–16736 |
| 1 | 16902–16919 | `00` |
| 2 | 17072–17089 | `00` |
| 3 | 17243–17260 | `00` (one frame, 17246, reads `$62` from row 0x00) |
| 4 | **17414 only** | **`$6c`** |

The pipe's column enters the side-check window **exactly once in the room**, on the frame the entry
happens (`first frame whose window cell is a pipe metatile: f=17414 cell=$6c x86=50`), and in pages
0–3 the same window was reached with `Player_State = 0` and facing right while the cell was `00`:
the gate really is the buffer content, not the geometry. This is the run-level counterpart of the
content argument above, and it needs no assumption about renderer timing.

## 4. Causality: a kill-poke

Because `$0564` is `buffer1[0x60 + 4]`, writing `$00` there mid-run must suppress the entry
if the model is right:

```
control                        -> x24 278560  GES=2   EXIT
poke $0564=0 at 16800..17250   -> x24 278560  GES=2   EXIT   (cell rewritten afterwards, $6c again)
poke $0564=0 at 17300..17413   -> x24 279184  GES=8   NO-EXIT (cell stays $00)
```

Two facts follow. **The cell is live**: the final entry really is caused by reading that byte
at frame 17414, and nothing else. **Its last render is between 17250 and 17300**: after that
the scroll renderer never touches it again, which is exactly the "static content, read every
frame" property §3 relies on. The poked runs also show the wall behaviour when the entry is
suppressed — the player runs on to x24 = 279184 and stalls with GES still 8.

## 5. (A) closed: the trigger does not read `$0400`

`BlockBufferCollision` uses only `$86` (+ the page carry), never `$0400` (`$e3f7`–`$e3ff`).
So the sub-pixel bookkeeping of the ledger (`x24 = 14336 + 16*Σ$57 − losses`) cannot move the
threshold: the predicate is a function of `$86` alone. The only gameplay store into `$0400`
is the pipelined object record copy `$bf34 sta SprObject_X_MoveForce,x` (`x = 2`), which
stores the staged `$0300+2`; on the TAS trace `$0300 = 0` at frame 17300 and the ledger
identity `Δx24 = 16*$57` holds on every frame of the window, so no extra fraction write
occurs. (A) was the "does a stray `$0400` write move the player?" worry; it cannot matter,
and it does not happen.

## 6. Correction to notes/91: the frozen-trial grid is not reproducible

Notes/91 §3 quoted `tools/vram/room4_exit.py --scan-x` as a clean flip at 275200. Re-running
it in the same worktree gives different answers in different poke modes:

```
--scan-x --step 16 --speed 24   -> "first trigger x24 = 274944"
--scan-x --step 32              -> "first trigger x24 = 275184"
--check                         -> poking x = 275536 does not even trigger (metatiles ff/49)
```

The reason is that the trial teleports the player: `set_x24` alone leaves the *other* hitbox
halves and the object's cached collision state inconsistent, and `ChkPBtm` is reached from
more than one half-check, so the poke path does not reproduce the natural crossing. The
threshold **275200** stands, but its evidence is now §1 (ROM adder + slot arithmetic) and
§2/§4 (cell content + kill-poke), not that tool. `room4_exit.py` keeps the frozen machinery
for hypothesis screens; its grid is marked non-authoritative in its docstring.

## 7. The single-tic analysis (now redundant, recorded for Arm B)

An independent route to the same threshold was to model the trigger per stored tick rather
than per frame. Measured in the room: the stored displacement is 3 px per tick (`Δx24 =
16*$57 = 384` units = 1.5 px per frame at the cap, i.e. 3 px per *stored source pixel* every
two frames) and the window test is "the tested point is in the pipe's column", a 3-px band
that the player crosses at 1 px per store. A tick whose store lands `k ∈ (5,10)` px inside
column 68 fires on its own tick; with `24m − 16 ∈ (5,10) ⟹ m ∈ {1,2}` that needs
`k ∈ (10.67, 11.33]`, i.e. `Σ$57 >= 16366 > 16325 = DP(696)`. The `k*` double count of
notes/69 §4 is precisely this: the same 3 crosses the boundary twice per pipelined column,
so the guarantee has to be `3(10.67 + 0.33) = 33` px, not 32 — which is why the 32-px budget
in notes/90 is the wrong yardstick. With §1–§4 in place this machinery is no longer needed;
it stays as a second, independent way to see the 275200 threshold (Arm B of notes/90).

## 8. Status of the room-4 theorem

`N*(room 4 from the entry state) = 696` now rests on

1. **L1** the ledger (`x24 = 14336 + 16*Σ$57 − losses`), notes/91 §1 — unchanged;
2. **L2** the DP bound `16301@695 / 16325@696`, notes/70 — unchanged (Arm A);
3. **L3** the threshold `x24 >= 275200` — ROM-derived (§1), causally confirmed (§4), and
   mechanically checked as `Room4.optimal_696` (§9);
4. **(A)** dissolved (§5), **(B)** closed on content (§3).

Open: the `$0340`/`s`-function (Arm A) still assumes no room-4 VRAM interaction beyond
`$0400`; and the DP's own audit.  The threshold and the composition are now also
*mechanically checked* in Lean — see §9.

## 9. The Lean assembly

`NesMario/Endgame/Room4.lean` (new, builds, no `sorry`).  The lower bound was already
assembled inside `NesMario/Endgame/WaterRoom.lean`:

```
frames_to_pipe : Run n x v -> pos <= 14336 + 16*v -> SideIndex i ->
    ((pos / 256 + xA i) / 16, row) in pipeBottoms -> 696 <= n
```

which chains `L4DP` (the four-pad automaton), `ramp_bound : Run 30 _ v -> v <= 341`,
`envelope` (24/frame after the ramp), `water_pipe_layout = [(68, 6)]`, `side_reach
(xA i <= 13)` and `contact_min (hit -> 275200 <= x24)`.  `Room4.lean` states the same bound
in the ROM's `x24` language, pins the constants, and adds the missing tightness half:

| theorem | statement | kind |
|---|---|---|
| `needUnits_exact` | `14336 + 16*16304 = 275200` | exact threshold, no rounding |
| `hit_needs_units` | `pos = 14336 + 16v -> hit -> 16304 <= v` | threshold in `Σ$57` units |
| `hit_needs_units'` | same from `pos <= 14336 + 16v` | only the *upper* half of L1 needed |
| **`optimal_696`** | `Run n x v -> pos = 14336+16v -> hit -> 696 <= n ∧ 16304 <= v` | **the assembly** |
| `no_entry_before_696` | `hit -> 275200 <= 14336 + 16v` | position form |
| `l4_695_short_of_threshold` | `341 + 665*24 < 16304` | 695 frames short of the *threshold* |
| `l4_696_enough` | `16304 <= 341 + 666*24` | 696 frames cover it (21 units slack) |
| `tas_entry_position` | `14336 + 16*16325 = 275536` | the TAS's entry-frame position |
| `best_after_695` | `14336 + 16*16301 = 275152` | best possible position at 695 |
| `shortfall_48` | `275200 - 275152 = 48` | the gap is 48 x24 units (< one `$86` step) |

Evidence: `lake build NesMario.All` green (133 jobs); `#print axioms
NesMario.Room4.optimal_696` gives `[propext, Classical.choice, Quot.sound]` — no `sorryAx`.
`Ramp84.l4_tight`/`l4_short` remain the room-length halves.

What is still a hypothesis, and where:

| obligation | Lean form | discharge |
|---|---|---|
| L1 ledger | `hpos` (or `pos <= ...` in the primed form) | measured every frame, notes/91 §1 / `room4_probe.py` |
| L2 simulation | `Run n x v` | `L4DP`'s over-approximation (all four pads map to "accelerate"), its max is sound |
| provenance | `hit` = the sampled cell is a pipe bottom | `water_pipe_layout` proved; **liveness/staleness measured** (§2, §4) — `frames_to_live_bottom` states it as `terrain`/`resident` |
| (A) `$0400` | *not needed*: `contact_min` reads `$86` only | static analysis + `$0300 = 0` (§5) |

So the room-4 statement is now: **a machine-checked implication** from (ledger, `Run`,
sampled-cell-is-pipe) to `696 <= n`, plus machine-checked tightness arithmetic; the three
hypotheses are exactly the things this note measured.

## See also

- `notes/91-room4-optimality-from-entry-state.md` — the theorem, the ledger, the earlier L3.
- `notes/90-vram-0400-room4.md` — the work-package framing; §"Hypothesis P" is refuted, see that note.
- `notes/85` — the `275152 < T <= 275536` bracket this note resolves to `T = 275200`.
