# 46 — Timing rulesets and the formal end state

User definitions (2026-11, m01156/m01177/m01227) plus measurements. This note fixes **what we optimise**.

## Rulesets

| ruleset | start | end | inputs | notes |
|---|---|---|---|---|
| **TAS (TASVideos)** | power-on | last input frame | anything (L+R allowed) | HappyLee 4:57.31 |
| **SDA/speedrun.com RTA** | frame "400" appears top-right after selecting 1P (1-1) | frame all sprites become invisible after Mario touches the axe in 8-4 | L+R **banned** | Maru 4:54.265 = "RTA-rules TAS" limit (hidary note, https://note.com/hidary_peer/n/nefee70cd4a46) |
| **This project's objective ("RTA timing + L+R, otherwise unrestricted")** | first frame `OperMode=1 ∧ OperMode_Task=3 ∧ GameEngineSubroutine=8` in 1-1 (movie frame 195) | first frame `OperMode=2` (axe touched; movie frame 17866) | any pad byte incl. L+R | 17671 frames = 4:54.032 (17671 / 60.0988 = 294.032 s). The user's framing: 4:54.032 is RTA-*timed* but not RTA-*legal* (L+R). |

Input caveats (user, m01246): **U+D is allowed** (like L+R; no community knowledge of what it achieves), and
**sub-frame input changes are allowed** (several controller states within one frame, as used by ACE setups that poll
the pad every few CPU cycles). Both controllers may be used. So the input alphabet is: any (P1, P2) byte pair, as an
arbitrary function of CPU cycle.

What sub-frame inputs mean for the stock game (no ACE): SMB reads the pads once per NMI, `ReadJoypads $8E5C`
(`sta JOY1` #1 then #0 at `$8E63`, then 8 × `lda JOY1,x` per pad at `$8E6D`). The shift register is loaded from the
buttons when the strobe goes low (cynes `write_cpu $4016`: `if !(v&1)` copy status into the shifters; our
`NesMario/Cpu.lean:42`), and the 8 reads only shift. Hence, as long as the code only strobes once per frame, the frame's
behaviour depends on the controller only through its state at that one strobe cycle, and a per-frame pad byte is
complete. (Formal version, TODO: the step function with a cycle-indexed input stream equals `step (input at strobe
cycle)` whenever exactly one $4016 0-write occurs in the frame.) Sub-frame inputs matter only for code that strobes
or reads `$4016` more than once — i.e. ACE payloads, or a wild jump into `ReadJoypads`. Modelling needed for ACE:
`Nes.step` with a pad stream indexed by CPU cycle (`cyc`); note cynes itself only takes one pad per `step`.
`SavedJoypad2Bits $06FD` is read only at `$824A` (title start) and `$848A` (world-8 B press for world select), so P2
has no gameplay effect without ACE.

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
