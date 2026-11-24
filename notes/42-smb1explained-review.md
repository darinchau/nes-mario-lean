# smb1explained (negative-seven) — relevance to this project

Source: https://negative-seven.github.io/smb1explained/ (read 2026-11; variable names = doppelganger SMBDIS, same as
our `decompiled.html`). Addresses below were checked against `.cache/smb.asm` (stripped `decompiled.html`).

## Summary of the article and what it means here

| mechanic | mechanism (article) | relevance |
|---|---|---|
| **VRAM buffer corruption** | `VRAM_Buffer1_Offset $0300`, `VRAM_Buffer1 $0301-$033F` (63 B), `VRAM_Buffer2_Offset $0340`, `VRAM_Buffer2 $0341-$0362` (35 B), then `$0363..` (Bowser vars, `BowserGfxFlag $036A`, `FirebarSpinSpeed $0388`, vine vars `$0398..`, relative positions `$03AD..`, `AttributeBuffer $03F9`, move-force `$0400..`). Only one buffer is flushed per NMI (`$80B6`/`$80C8`: `VRAM_Buffer_AddrCtrl $0773`); Buffer2 has priority, so Buffer1 can accumulate across frames → its 1-byte offset wraps through `$FF`, and `VRAM_Buffer1+y` then lands on `$0301+$FF = $0400` (= player `SprObject_X_MoveForce`, see verification section). Article's `$0363-$0444` figure overstates the buffer-1 path (real ceiling `$0408`); `$0444` is only the buffer-2 `+4,y` store at y=`$FF`. | A whitebox "memory corruption primitive" exactly of the kind AGENTS.md asks for. Best case: arbitrary-ish writes to `$0363-$0444` (article). Freeze variant: corrupting the HUD coin tile kills sprite-0 hit → infinite `Sprite0Hit` loop (`$8150`) — our model reproduces this because sprite-0 is modelled from VRAM. |
| Fireballing at wrong position | new Piranha / Bullet Bill / Bowser flame inherit stale `EnemyBoundingBoxCoord` / `EnemyOffscrBitsMasked $03D8` for 1 frame | kill timing only; not a time-save for any%. |
| **Left + right** | `PlayerFacingDir` gets 3 (L+R on ground) or 0 (L+R on vine) → OOB table indexing; vine teleport (4-2 vine is in first column of a page → teleports left), speed 1 at standstill, alternating ±1 deceleration, fireballs | The HappyLee TAS holds L+R on **85 frames** (first at movie frame 196, then 1048, 1282, ...), and `PlayerFacingDir $0033` takes all values {0,1,2,3} in the TAS. The search alphabet must include L+R (T4's `full` alphabet does, `tas` alphabet only what the TAS uses). The physics lower bound (R1) must not assume facing ∈ {1,2}. |
| Broken warp-zone scroll stop | ScrollLock unlock check uses `Player_Y_Position AND Player_Y_HighPos == 0` | 1-2/4-2 camera only; may matter for warp-zone entry timing (scroll affects when objects load). |
| Enemy change bug | `ChkToStunEnemies` run twice for block hits, second time compares X pixel to IDs | irrelevant to any%. |
| Small fire Mario | axe + damage same frame → `PlayerStatus`/`PlayerSize` desync | changes hitbox (small hitbox with fire) — irrelevant in any% (no powerups held at 8-4 axe; check). |
| **Powerup jump** | collecting a powerup sets `Player_State = 0` for one frame → mid-air jump / turn (buffered during grow animation) | Possible movement option; a lower-bound proof must allow mid-air jumps after powerups. |
| Inside vines/flags | climb collision only when `x & 0xF ∈ {6..9}` | flagpole grab is position-quantised; relevant to the flagpole timing in R1/R3. |
| RNG | 7-byte LFSR `PseudoRandomBitReg $07A7`, seeded `$A5` at `$8039`, updated each frame (`$811F-$8131`), period 32767 after 39 steps | The LFSR advances every frame independently of input → enemy behaviour (Bowser hammers/fire in 8-4, Bullet Bills, Lakitu, Cheep Cheeps) is a function of the frame number; frame-rule arrival also selects the RNG phase. Search can't "manipulate" RNG except by timing. |
| Walljump | landing on a block corner while clipped 2 px into a wall (needs `Player_X_Speed ≥ 17`) | known TAS movement option; exclusion lists in R1 must account for it. |

## Measured in the HappyLee TAS (cynes RAM, `.cache/cynes_ram_17868.npy`)

* `VRAM_Buffer1_Offset` exceeds 63 on **two frames**: movie frame **5553** (4-1) and **12480** (8-2), both with
  `GameEngineSubroutine = 5` (`PlayerEndLevel`, the end-of-level timer→score tally). Offset 67 > 63: the 64th byte
  overwrites `VRAM_Buffer2_Offset` (becomes `$02` resp. `$07`), i.e. the TAS *does* trigger VRAM buffer overflow, but at
  a point where no further columns are rendered before the next area load (Buffer2 offset stays 2 / 7 until the
  transition), so it has no gameplay effect. Same 4-coin-counter/score/timer update pattern both times
  (`buf1` = `207a03...` timer digits + `206206...` score digits + palette `3f0c04...`).
* `BowserGfxFlag` is never non-zero during gameplay (OperMode=1, ges=8) in the TAS.
* No U+D inputs; L+R on 85 frames.

Command:
```
PYTHONUTF8=1 python -c "import numpy as np; a=np.load('.cache/cynes_ram_17868.npy'); print(np.nonzero(a[:,0x300]>0x3f)[0])"
```

## Verification of the `$0400` / `$0444` claims

Script: `notes/scratch/subpixel_check.py`, over `.cache/cynes_ram_17868.npy` (HappyLee RAM, 17868 frames).

**`$0400` = Mario's horizontal sub-pixel: CONFIRMED.** `SprObject_X_MoveForce .eq $0400`
(`decompiled.html:287`); `MoveObjectHorizontally` (`$BF2E`/`$BF34`) adds the speed nibble into `$0400,x`
and carries into the position; `MovePlayerHorizontally` runs with x=0 (player slot). RAM test, model
`dx(t+1) = s8(Player_X_Speed>>4) + carry(($0400 + ((speed&$0F)<<4)) > $FF)`:
* 16,915 / 17,825 moving frames match (94.9 %);
* on the 6,186 frames where using `$0705` (`Player_X_MoveForce`, the friction dummy, `decompiled.html:372`)
as the carry source predicts *differently*, `$0400` wins 5,904 vs 208 (95.4 %).

So `$0400` is the real accumulator; `$0705` is only the friction scratch value.

**Mario's vertical sub-pixel = `$0433`: CONFIRMED.** `SprObject_Y_MoveForce .eq $0433`
(`decompiled.html:298`), used by `MovePlayerVertically` (`$BF4D`, `ldx #$00`) through
`MoveObjectVertically` (`$B5xx`: `ADC SprObject_Y_MoveForce,x`). RAM test: on airborne frames
(`Vertical_Speed & $F0 != 0`) `$0433` advances by exactly `$0709` (the gravity force) in
4,316 / 4,627 frames (93.3 %). Position step = signed speed byte **plus** carry from `$0433`.

**Reach of the write primitive: `$0444` is not the right number for the *observed* overflow.**
* `VRAM_Buffer1 .eq $0301 {addr/63}` (`decompiled.html:234`), offset `$0300` is a single byte, so a store
`VRAM_Buffer1+y` tops out at `$0301+$FF = $0400` — `$0400` is exactly the first byte past the buffer and
is Mario's horizontal sub-pixel. That is the cleanest way to touch it.
* Routines that write *past* the offset (`GetPlayerColors` `$85F1-$863F`: `sta VRAM_Buffer1+3,x` … `+7,x`,
`+0..+6` also at `$8662-$8686`) push the ceiling to `$0301+$FF+8 = $0408`. `$0433` is **not** reachable
from buffer1 (would need offset `$132`).
* The two TAS overflows only reach `$0343`: at f5553/f12480 offset goes 52 -> 67 and the last byte written is
`$0301+66`; the 3 bytes clobbered are `VRAM_Buffer2`'s first entry (`$0341-$0343`). Max offset seen in the
whole movie: 67 (69 bytes short of `$0400`).
* `$0444` is a *buffer-2* figure: `RenderAreaGraphics` `sta VRAM_Buffer2+4,y` (`$8903`) with y=`$FF` gives
`$0345+$FF = $0444`. `VRAM_Buffer2_Offset` grows +27 (`RenderAreaGraphics`) / +28 (`RenderAttributeTables`)
per `DrawMario` cycle and is not reset inside `DrawMario` (only at area load, `$AF8C`), so ~9 render cycles
in one frame would be needed; nothing observed comes near that.
* Side note: `ClearBuffersDrawIcon` -> `TScrClear` (`$8739-$8740`, OperMode=0) already zeroes
`$0300-$03FF` **and** `$0400-$04FF` on the title screen, i.e. Mario's sub-pixels start each game as 0.

Search target that follows: keep `VRAM_Buffer1` un-flushed (Buffer2 has NMI priority) while an
offset-relative writer keeps appending, until the byte offset wraps through `$F8-$FF` in a *gameplay* frame;
then `$0400` (and `$0401..$0408`) get written by whichever writer is appending.

## Ideas for the project (open)

1. **Buffer-overflow write primitive as an any% shortcut?** The writable range (`$0301+$FF…+8` = `$0400-$0408` on the buffer-1 path, see verification section) contains no
   OperMode/level/area variables (those are `$0770/$075F/$0760/$075C`), so a direct level skip via this bug looks
   impossible; but bytes there feed control flow (`VineFlagOffset/VineHeight $0398/$0399`, `Player_Rel_XPos $03AD`,
   `AttributeBuffer $03F9`, move-forces `$0400-$0444` = sub-pixel accumulators for player/enemies — **`Player_X_MoveForce
   $0400` is the player's horizontal subpixel!** (frames 5553/12480 above even show `$0400` changing). Hypothesis worth a
   targeted search: an overflow during gameplay could set the player's subpixel/Y-move-force favourably (saves ≤1 frame
   per occurrence, only useful if it crosses a frame rule). (Checked: `MoveObjectHorizontally` at `$BF0F-$BF40` adds
   `X_Speed<<4` into `SprObject_X_MoveForce,x` = `$0400+x` and carries into `Player_X_Position`; x=0 is the player, so
   `$0400` is the player's horizontal sub-pixel. `Player_X_MoveForce $0705` is a different, friction accumulator.) Needs: model the reachable write set as a function of
   buffered entries (block hits, coins, score, timer, palette), cf. the article's examples.
2. Lower-bound proofs (R1) must treat: L+R facing values 0/3, powerup jump, walljump, inside-flag positions.
3. RNG = function of frame count → for 8-4 (Bowser) the frame-rule arrival determines Bowser's behaviour; the route
   search (R3) must evaluate 8-4 by arrival phase.
