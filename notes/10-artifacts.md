# 10 — Provided artifacts (verified inventory)

Facts below were computed locally, not copied from memory.

## `super-mario.nes` — the object under verification

| Property | Value |
|---|---|
| Size | 40,976 bytes |
| SHA-256 | `f61548fdf1670cffefcc4f0b7bdcdd9eaba0c226e3b74f8666071496988248de` |
| MD5 | `811b027eaf99c2def7b933c5208636de` |
| CRC32 | `3337ec46` |
| iNES header | `4e 45 53 1a 02 01 01 00` … → mapper **0 (NROM)**, 2×16 KiB PRG (32 KiB), 1×8 KiB CHR ROM, **vertical** mirroring, no battery, no trainer |
| Identity | Super Mario Bros. (JU) `[!]` — matches the FM2's `romFilename` |

Consequence for the formalization: **no bank switching, no WRAM banking, one
fixed 32 KiB PRG image**. Memory map is the classic `$0000-$07FF` RAM,
`$2000-$2007` PPU regs, `$4000-$4017` APU/joypad, `$8000-$FFFF` PRG. The entire
game state therefore lives in ≤ 2 KiB of RAM plus PPU/APU registers — small
enough to model as an explicit Lean structure.

## `decompiled.html` — source of truth for transitions

1.56 MB annotated 6502 disassembly. Use it for:

- routine boundaries (`$8xxx`-`$Fxxx`) and the RAM symbol names (e.g.
  `Player_X_Position`, `Player_Y_Position`, `Player_X_Speed`, `AreaData`,
  `GameEngineSubroutine`, `PlayerChangeSizeFlag`) so Lean model fields can cite
  the same names as the ROM.
- frame-level control flow: `NMI` → engine subroutines → PPU update, which is
  the natural unit for a Lean `step : State → Input → State` relation.
- the ACE/game-end path (`SMB_GameEndGlitch_ACE_TAS.bk2`) — the glitch class
  worth targeting with whitebox analysis.

## `happylee_4m54_032_official.fm2` — the time to beat

| Property | Value |
|---|---|
| Format | FCEUX FM2 v3, `palFlag 0` (NTSC), `rerecordCount 9739` |
| Author | HappyLee (`comment author`) |
| Movie frames | **17,868** frame lines (first at file line 13) |
| Wall time at 60.0988 Hz | 297.31 s (movie includes trailing idle frames after the flagpole) |
| Target | **4:54.032** (294.032 s ≈ frame 17,672) — the 196-frame tail is post-completion filler |
| Buttons | `|0|` = 2 ports; fields per port are `UDLR Start Select B A` |
| ROM line | `romFilename Super Mario Bros. (JU) [!]`, `romChecksum base64:jjYwGG411HcjG/j9UOVM3Q==` |

Use it as (a) the concrete goal state for a "beat 4:54.032" search objective and
(b) a regression fixture: a faithful Lean model must replay this input stream
to the same frame-level state trajectory.

Caveat: the FM2 `romChecksum` is FCEUX's own checksum field, **not** the MD5 of
`super-mario.nes` (`8e363018…` ≠ `811b027e…`); match the ROM by
`romFilename` + local MD5/CRC, not by that field.

## `SMB_GameEndGlitch_ACE_TAS.bk2` — the ACE reference

| Property | Value |
|---|---|
| Container | BizHawk zip (`.bk2`) with `Header.txt`, `SyncSettings.json`, `Input Log.txt`, `Subtitles.txt`, `Comments.txt` |
| Input frames | 19,833 lines in `Input Log.txt` (≈ 5:30) — longer than the 4:54 run |
| LogKey | `#Reset|Power|#P1 Up|P1 Down|P1 Left|P1 Right|P1 Start|P1 Select|P1 B|P1 A|…` |
| Extra fields vs FM2 | explicit `#Reset`/`Power` columns (frame-0 power-on), plus P2 columns |

This is the exotic path (arbitrary code execution reached via the game-end
glitch). For a Lean formalization it is the adversarial counterpart to the
speedrun objective: the state-machine model should be able to express *both*
"reach the flagpole in N frames" and "reach an arbitrary-code-execution
precondition", which is exactly the soundness question a verified model must answer.
