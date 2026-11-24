# 46 — Timing rulesets and the formal end state

User definitions (2026-11, m01156/m01177/m01227) plus measurements. This note fixes **what we optimise**.

## Rulesets

| ruleset | start | end | inputs | notes |
|---|---|---|---|---|
| **TAS (TASVideos)** | power-on | last input frame | anything (L+R allowed) | HappyLee 4:57.31 |
| **SDA/speedrun.com RTA** | frame "400" appears top-right after selecting 1P (1-1) | frame all sprites become invisible after Mario touches the axe in 8-4 | L+R **banned** | Maru 4:54.265 = "RTA-rules TAS" limit (hidary note, https://note.com/hidary_peer/n/nefee70cd4a46) |
| **This project's objective ("RTA timing + L+R, otherwise unrestricted")** | first frame `OperMode=1 ∧ OperMode_Task=3 ∧ GameEngineSubroutine=8` in 1-1 (movie frame 195) | first frame `OperMode=2` (axe touched; movie frame 17866) | any pad byte incl. L+R | 17671 frames = 4:54.032 (17671 / 60.0988 = 294.032 s). The user's framing: 4:54.032 is RTA-*timed* but not RTA-*legal* (L+R). |

Consequences:
* **Title-screen waiting is free.** It is outside the timed window but changes the RNG (`PseudoRandomBitReg $07A7-$07AD`).
  Measured (cynes, prefix `k` zero frames before the movie): the control frame moves in steps of 21 (k=1..21 → ctl 216,
  k=22..40 → 237), and the RAM at the control frame differs from k=0 **only in $07A7-$07AD**. So the set of legal start
  states is {TAS start with RNG phase shifted}; it is a free parameter of the run (bounded by the 32767-cycle LFSR).
  Shifted runs desync at TAS frame 11585 (8-1/8-2 area; j=1,2) resp. 12073 (j=3): RNG affects enemies on the route.
* **The end is not subject to the frame rule.** `HandleAxeMetatile` (`$DE0E`) sets `OperMode=2` the frame Mario's
  foot touches metatile `$C5` (`$DD26`, only while `Player_Y_Speed` ≥ 0). Any frame saved in the last segment
  (8-4 after the last control start, frame 17588 → 17866 = **278 frames**) is a real saving. The prime search target.
* The RTA "sprites invisible" end lies a fixed number of frames after the axe touch in the TAS
  (measured: OAM visible count 1 at 17866, then 21 …); our objective uses the axe frame, which matches 4:54.032.

## Formal end state

Static facts (`.cache/smb.asm`): `OperMode` (`$0770`) is written by exactly 7 `sta OperMode` sites:
`$8031` (cold/warm boot, 0), `$82CB` (ResetTitle, 0), `$8483` (next world, 1), `$91E5` (game over, 3),
`$9260` (title, 0), `$927E` (continue, 1), **`$DE15` (axe, 2)**. Only `$DE15` stores 2. Hence, for any execution that
only runs ROM code at instruction boundaries of the disassembly (no ACE / wild jump), `OperMode=2` ⇔ the axe was touched.
`axeReached g := g.ram[$0770] = 2` is the goal predicate (`NesMario/Smb.lean`). Bytes other than OperMode are
unconstrained at the goal.

Alternative "game end without the axe": the victory sequence (`VictoryModeValue=2` tasks → `PlayerEndWorld $8461`,
world-8 branch `EndChkBButton`, `WorldSelectEnableFlag $07FC`) is only reachable through OperMode=2, so without ACE
there is none. With ACE (cartridge: wild `JumpEngine` dispatch, note 37) any state is a candidate; out of scope for now.
