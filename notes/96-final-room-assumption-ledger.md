# 96 — the 8-4 axe room: what the 279 proof assumes, and how little of it is about terrain

Status: current. Companion to note 66 (the accel/Y work) and note 61 (the pipe handoff rung).
Scripts: `notes/scratch/{floor_real,floor_lab,floor_vs_attested,terrain_robustness,window_scan,
sensitivity,mechanism_track,floor_map,probe_grid,probe_axe_room,probe_pipe_entry}.py`.

## 1. The number

The repo proves **279 played frames** for the axe room: from the first frame the player controls
(movie 17588, `state_at(17588).GameEngineSubroutine = 7`) to the frame the axe fires (17866,
`state_at(17867).OperMode = 2`), inclusive.

`297` occurs nowhere in the tree (all four worktrees, `origin/main`, `decompiled.html`, the FM2).
Spans that do exist on the movie frame grid, all ending at the axe:

| anchor | frames to 17866 | note |
|---|---|---|
| 17415, 8-4.4 side-pipe trigger (`GES = 2`) | 451 (452 inclusive) | 174 of these are note 61's handoff rung |
| 17493, rise starts (`ChangeAreaTimer`) | 373 | |
| 17588, last rise frame (`GES = 7`) | **278 (279 inclusive)** | **the proven rung** |
| 17569 | 297 | mid-rise, `y ≈ 164`; no state significance |

The room is shorter than 297 frames, so *no* final-room interval ending at the axe can be 297
frames long. 297 = 17866 − 17569 exactly, but 17569 is the middle of the pipe rise; nothing in
the state changes there (`probe_pipe_entry.py`). Open question for the author of the claim.

## 2. Assumption ledger

| # | assumption | carried by | status |
|---|---|---|---|
| A1 | entry state `x24 = 1062912` (page 16, x 56, sub 0), `Player_Y_Position = 144`, `V = 0`, facing 1, moving-dir 1 | hypothesis of `finalRoom_frames_ge_279` (`Room279.lean:87`) | **pinned by ROM** — see §3; needs the entrance-routine lemma, not new physics |
| A2 | horizontal map `X_Physics $b51c` / `ImposeFriction $b5cc` / `MoveObjectHorizontally $bf0f` | `NesMario/Endgame/Horizontal.lean:96-155`, `rom_within_ceiling`, `rom_le_profile`, `bandStep_band` | done; python map agrees 6 888/6 888 frames |
| A3 | vertical map `ImposeGravity` / `MovePlayerVertically` / foot check / land rule | `NesMario/Endgame/Vertical.lean` (ROM transcription, note 97); `tools/endgame/xcheck_vertical.py` | **done** — python↔Lean checksum and 720/720 ROM-patched states; caveat: `|dy| ≤ 5`, not 4 |
| A4 | terrain: which frames can be grounded | was `ramp_y.floors` (TAS-attested) | **cut to one local bit** (§4–§6) |
| A5 | gate: `x24 ≥ roomEntryX24 + 166656` ⇒ axe fires | `Room279.lean:81` (`roomGap13_eq`), `Frontier.lean:104` (`axeGateX24 = 1229824`) | measured, both below the envelope 1230096 |
| A6 | `hprof`: every run satisfies `p t ≤ roomEntryX24 + maxDistY t` for `t ≤ 278` | `Room279.lean:87-93`, table `Room279.lean:39` | **open** — the theorem; note 98 kills the §7 two-regime certificate (one frame short) |

`maxDistY` is `decide`-checked (280 entries; `maxDistY_278_lt` 166544 < 166656 ≤
`maxDistY_279_ge`). The table is the research object; `hprof` is the statement about it.

## 3. A1 and the "physics condition" are ROM constants, not assumptions

`Entrance_GameTimerSetup $9131` is the whole entry state, one instruction each:

```
9131  lda ScreenLeft_PageLoc ; 9134  sta Player_PageLoc
9136  lda #$28               ; 9138  sta VerticalForceDown      <- the fall cap 40
913b  lda #$01               ; 913d  sta PlayerFacingDir        (facing 1)
                             ; 913f  sta Player_Y_HighPos        (1)
9141  lda #$00               ; 9143  sta Player_State           (0, on the ground)
9145  dec Player_CollisionBits
9165  lda PlayerStarting_X_Pos,y        ; $9116 = 28 18 38 28  -> $38 = 56
916a  lda PlayerStarting_Y_Pos,x        ; $911c = 00 20 b0 50 00 00 b0 b0 f0 -> $f0 = 240
916a  sta Player_Y_Position ; 9168 sta Player_X_Position
```

For the axe room the area header selects the "pipe exit, 8" path: `AltEntranceControl = 2` gives
`y = 56` (matching the measured `x24 = 16·65536 + 56·256`) and `PlayerStarting_Y_Pos[8] = $f0`
gives `y = 240`, the rise from note 61 that ends at 144. So A1 reduces to *which bytes the area
header holds* plus the 96-frame rise — and `VerticalForceDown = $28 = 40` is set by the same
routine, i.e. the "physics condition" of the current statement is not an extra hypothesis either.

## 4. A4 cut: the floor no longer comes from the TAS

Old (`ramp_y.floors`): the floor model is the TAS's own ground frames, widened by a 3-px sliver —
the DP may stand only where the TAS stood. That is circular, and it is an *under*-approximation,
which is the unsound direction for an upper bound.

Also sharpening A1: the first controlled frame is not `y = 144` but `y = 145` (`state_at(17588)`);
144 is reached on the next frame, which is also the settle the DP models (`dy -2, +1`).

New (`floor_real.py`): rebuild the surface map from the live `Block_Buffer_1/2` with the ROM's own
indexing (`col = ((x+3)>>4)&15`, `row = (((y+$0d)&$f0)-$20)>>4`), a cell standable if it is solid
with two empty cells above it, `Player_Y_Position = 32 + 16·row − 32`. Each column is seen from
the player's own 16-column window at ±8 columns, so the map is a property of the room.
Ten segments (`.cache/endgame/floor_real.json`), `d = x24 − roomEntryX24`:

```
Player_Y  96 (foot 128):  d 661..676
Player_Y 112 (foot 144):  d 677..708
Player_Y 128 (foot 160):  d 357..660
Player_Y 144 (foot 176):  d -11..20   101..132   246..262
Player_Y 176 (foot 208):  d -59..-12   21..100   133..310   453..519
```

`d` in x24 units (1 px = 256).

| floor model | segments | col 12 crossed | axe column crossed | envelope | max lead over TAS |
|---|---|---|---|---|---|
| TAS-attested (status quo) | 6 | 276 | 279 | 1230096 | +0 (p_x24 grid) |
| **real (block buffer)** | 10 | 276 | **279** | 1230096 | +32 (0.125 px) |
| `{144,176}` everywhere | 2 | 276 | 279 | 1230096 | |
| `{144}` everywhere | 1 | 276 | 279 | 1230096 | |
| real + a jump on every frame | 10 | 276 | 279 | 1230096 | |
| every 16-aligned height everywhere (`any16`) | — | 276 | 278 | 1230368 | |

with the real map the DP's envelope *is* the TAS line (0.125 px sub-pixel slack, no whole pixel),
so 279 is saturated: the TAS is optimal in the model and no pad sequence ties or beats it.

Two independent derivations agree (`floor_real.py`: `world = page·256 + 16c + 16(c − myc)`, |off| ≤ 8;
`floor_true.py`: `world = page·256 + 16c + (x − 16·myc)`, |off| ≤ 15, no modulo): 10 resp. 11
segments, same DP answer (`col12 = 276`, `col13 = 279`, `final = 1230096`). Wrapping the column
offset mod 16 (`floor_vs_attested.py`) displaces cells by 256 px and invents foot-160 floors at
`d 101..196` and `709..762`; that variant is wrong, but the DP survives it (279) *and* survives
every other over-approximation in §5 — the strength of the cut.

Frame indexing, pinned: `traj[t]` is the console's x24 after frame `17587 + t`, so `traj[279] =
x24(17866) = 1230096`, and the axe column 13 (`x24 ≥ 1229568`) is crossed exactly at `t = 279`
(`traj[278] = 1229456`, 112 x24 short). The axe grab itself moves the player back 640 x24 during
frame 17866 (1230096 → 1229456), so 279 counts the grab frame.

## 5. Terrain is worth exactly one bit

Over-approximating the floor is the sound direction for an upper bound, so "how much floor can be
granted for free" measures what the bound leans on. Adding one standable height `h` *everywhere*
on top of the real map:

```
h = 64, 80, 96, 112, 144, 160, 176, 192, 208, 224, 240  ->  279
h = 128                                                 ->  278   (envelope 1230368)
real + every height (16..240 everywhere)                ->  278   = `any16`   (monotone)
```

`Player_Y = 128` is foot 160 — the height of the room's raised middle platform (`d 357..660`).
No other height matters, including the two real staircase levels (96, 112) and the entry ledge.

Bisecting the window that buys the frame (`window_scan.py`):

- `[0, w]` px past the entry: **278 for w ≥ 19, 279 for w ≤ 18** → the critical window is the first
  **19 px** of the room.
- `[w, 700]` for every `w` up to 700: always 279 — extending the raised platform to the right, or
  putting a foot-160 surface anywhere past the entry, buys nothing.

Mechanism (`mechanism_track.py`, window `[0,19)`): the DP's `t = 7` jump (which the TAS also makes)
lands at `t = 19` on the phantom foot-160 surface at `d ≈ 12 px`, runs 16 px above the TAS's
32-px drop, leaves the surface at `d ≈ 22 px`, and is **+80 x24 (0.3 px) by t = 24**, widening to
+272 x24 at `t ≥ 33`; the axe column is reached at 278 with envelope 1230368.

So the entire terrain content of the 279 bound is:

> at the entry ledge there is no standable surface 16 px above the pipe top, in the first 19 px.

Since the spawn puts the player *on* that pipe top with two empty cells above his feet (the foot
check needs exactly that), this is a local consistency fact about the spawn column, not a
statement about the floor of the room.

## 6. The room as the buffers see it (for the record)

Entry: the player stands on the pipe top at `d −11..20` (`Player_Y 144`); the barrel is the
`$12/$13` + `$14/$15` column pair seen at 17595. Then a 32-px drop to `d 21..100` (foot 208), a
2-tile step at `d 101..132`, a second pipe top at `d 246..262`, the raised floor `d 357..660`
(foot 160), a two-step staircase `d 661..676`/`677..708` (feet 128/144) up to the axe. The axe cell
is `$c5` at buffer row 6, col 13; the final frame is a **jump into it** (`Player_Y_Position = 106`
at 17866, so the foot probe `y + $24 = 142` reads row 6). TAS schedule: 53 grounded frames,
226 airborne, ~5 ground episodes, `|V| < 25` only on `t = 0..23`, `V = 40` from `t = 24`.

## 7. Why `y` matters at all (shape of A6)

`accel_abs.latch` depends on the mode through two branches: on the ground, `B` + `lr = md` latches
the fast row (`rtmr = 10`, adder `$e4` = −28, cap 40); in the air the fast row is latched when
`|V| ≥ 0x19` (25), and otherwise `chk_rfast` gives caps 24/16 and adders −104/−48. So at
`|V| ≥ 25` with right + `B` held, ground and air give the *same* step; the modes differ only for
coasting (`pad = 0`, ground auto-brakes) and below 25. Hence the bound splits into

1. a 24-frame vertical prefix (`t = 0..23`), where A1 and A3 are the whole story, and
2. a cap phase (`t ≥ 24`, `V = 40`), where the recurrence is `y`-free and terrain enters only
   through which frames are *forced* airborne (the coast frames must be airborne to keep 40).

That is the cheapest shape for `hprof`: it needs the vertical model only where it is decidable by
short enumeration, and a pure `x` recurrence where it is not.

## 8. "Pipe entry → axe" on top of the rung

- 17415 (8-4.4 side-pipe trigger) → axe is **451 played frames (452 inclusive)**.
- 174 of those are note 61's rung (52 `ChangeAreaTimer` + 26 load + 96 rise); inside the rung only
  the trigger frame is input-controlled (`GES = 2..7` is the exit script).
- The remaining 278 are this room's 279 minus the shared boundary frame.
- So an unconditional "pipe entry → axe ≤ 452" needs: A1 + A3 + A6 here, plus note 61's 174-frame
  rung *as a lower bound over all entries* (argued at rung level, not yet as a proof over pad
  sequences), plus the claim that no earlier anchor inside the pipe script is optimisable.

## 9. Ranked next steps

1. ~~**A3: port `tools/endgame/vertical.py` into `NesMario/Endgame/Vertical.lean`.**~~ **Done (note
   97).** The module is now the ROM's own tables and branches, with python↔Lean and ROM↔model
   cross-checks; two facts from it: the vertical speed range is `[-5,5]` (not `[-4,4]`, so `|dy|`
   can reach 5), and the DP's vertical rule is a simplification that `hprof` must replace.
   (Superseded text, kept for the record: the older stub had `jumpForce = [4,4,4,4]` vs
   `JumpMForceData $20,$20,$1e,$28,$28,$0d,$04`; `jumpSpeed = [0xD8,0xE0,0xE8,0xF0]`, which is
   `MaxLeftXSpdData`, vs `PlayerYSpdData $FC,$FC,$FC,$FB,$FB,$FE,$FF`; `fallForce = [0,0,0,0]` vs
   `FallMForceData $70,$70,$60,$90,$90,$0a,$09`.)
2. **A6 in the §7 shape**: 24-frame vertical prefix + `y`-free cap-phase recurrence. Reuse the
   room-4 worktree's "dominating `Run` from local machine bounds" template and `Dilation.lean`'s
   frozen-pad deletion.
3. **A1**: discharge from `Entrance_GameTimerSetup` (§3) + note 61's 96-frame rise; the only data
   needed is the area header's page/entrance bytes.
4. **A4 as the single local fact** of §5: "no standable cell 16 px above the pipe top in the
   spawn column" — needs the room loader for one column, not the whole floor table.
5. **A5**: reconcile `Frontier.axeGateX24 = 1229824` (x ≥ 196) with `Room279`'s x ≥ 195; one gate,
   two constants.

## 10. Reproduce

```bash
python notes/scratch/floor_real.py                     # surface map -> .cache/endgame/floor_real.json
python notes/scratch/floor_vs_attested.py              # attested vs real
python notes/scratch/floor_lab.py attested real both any16   # DP per floor model (0.6 s/run)
python notes/scratch/terrain_robustness.py             # real + one height everywhere
python notes/scratch/window_scan.py                    # minimal window that buys 278
python notes/scratch/mechanism_track.py                # argmax-state DP, divergence to the TAS
python notes/scratch/probe_pipe_entry.py               # the pipe -> room -> axe frame ledger
```
