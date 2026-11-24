# smb1explained (negative-seven) — relevance to this project

Source: https://negative-seven.github.io/smb1explained/ (read 2026-11; variable names = doppelganger SMBDIS, same as
our `decompiled.html`). Addresses below were checked against `.cache/smb.asm` (stripped `decompiled.html`).

## Summary of the article and what it means here

| mechanic | mechanism (article) | relevance |
|---|---|---|
| **VRAM buffer corruption** | `VRAM_Buffer1_Offset $0300`, `VRAM_Buffer1 $0301-$033F` (63 B), `VRAM_Buffer2_Offset $0340`, `VRAM_Buffer2 $0341-$0362` (35 B), then `$0363..` (Bowser vars, `BowserGfxFlag $036A`, `FirebarSpinSpeed $0388`, vine vars `$0398..`, relative positions `$03AD..`, `AttributeBuffer $03F9`, move-force `$0400..`). Only one buffer is flushed per NMI (`$80B6`/`$80C8`: `VRAM_Buffer_AddrCtrl $0773`); Buffer2 has priority, so Buffer1 can accumulate > 63 B across frames → overwrites `VRAM_Buffer2_Offset`, then `RenderAreaGraphics` (`$88AE`, `ldy VRAM_Buffer2_Offset` at `$88B5`, stores at `VRAM_Buffer2+..,y`) / `RenderAttributeTables` (`$896A`) write column data at the wrong offset → out-of-bounds writes into `$0363..$0444`. | A whitebox "memory corruption primitive" exactly of the kind AGENTS.md asks for. Best case: arbitrary-ish writes to `$0363-$0444` (article). Freeze variant: corrupting the HUD coin tile kills sprite-0 hit → infinite `Sprite0Hit` loop (`$8150`) — our model reproduces this because sprite-0 is modelled from VRAM. |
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

## Ideas for the project (open)

1. **Buffer-overflow write primitive as an any% shortcut?** The writable range `$0363-$0444` contains no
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
