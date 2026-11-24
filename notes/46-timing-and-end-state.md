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

Static facts (`.cache/smb.asm`): **[CORRECTED, see "Correction: OperMode writers" at the end: there is an 8th direct writer, `inc OperMode` at `$82F2`, and one indirect store does reach `$0770`.]** `OperMode` (`$0770`) is written by 7 `sta OperMode` sites:
`$8031` (cold/warm boot, 0), `$82CB` (ResetTitle, 0), `$8483` (next world, 1), `$91E5` (game over, 3),
`$9260` (title, 0), `$927E` (continue, 1), **`$DE15` (axe, 2)**. Only `$DE15` stores 2. Hence, for any execution that
only runs ROM code at instruction boundaries of the disassembly (no ACE / wild jump), `OperMode=2` ⇔ the axe was touched.
`axeReached g := g.ram[$0770] = 2` is the goal predicate (`NesMario/Smb.lean`). Bytes other than OperMode are
unconstrained at the goal.

Alternative "game end without the axe": the victory sequence (`VictoryModeValue=2` tasks → `PlayerEndWorld $8461`,
world-8 branch `EndChkBButton`, `WorldSelectEnableFlag $07FC`) is only reachable through OperMode=2, so without ACE
there is none. With ACE (cartridge: wild `JumpEngine` dispatch, note 37) any state is a candidate; out of scope for now.

## Experiments: is `OperMode=2` the right end-state definition? (tools/endstate/, user m01262)

Scripts: `tools/endstate/probe.py` (single pokes at movie frame 400), `probe2.py` (batch; output saved in
`.cache/endstate_probe2.txt`), `probe3.py` (PC redirect), `necessity.py` (TAS scan + fuzz). The outcome classifier
holds B from +900 frames (the 8-4 world-select unlock reads B) and reports one of: END (`WorldSelectEnableFlag $07FC`=1,
i.e. the real post-8-4 ending: lives := $FF, TerminateGame), NEXTWORLD, STUCK, or CRASH.

### Sufficiency: poke the RAM into a TAS state at a frame boundary
* **A. `OperMode_Task:=0, OperMode:=2`** (exactly what `HandleAxeMetatile` writes), on 26 random TAS frames:
  the victory sequence runs (bridge collapse → victory walk → messages → `PlayerEndWorld`) everywhere it can.
  In worlds 1/4 that means NEXTWORLD (W2/W5 start about 550-770 frames later). In world 8 it gives END. The poke at
  1-1 frame 400 plays "thank you Mario" and moves on to 2-1.
* **B. Same poke plus `WorldNumber:=7`:** END in 18/26. The other 8 are STUCK in `OperMode_Task=2`
  (`PlayerVictoryWalk`): the walk only ends once Mario reaches page `DestinationPageLoc` (= screen-right page + 1) at
  x ≥ $60. In those states a wall blocks him (`Player_X_Speed` 0 at a wall, e.g. movie frame 13240), or he is in a
  pipe/entrance state (ges 0/7), so the walk never finishes.
* **C. Sweep of `OperMode_Task` over all 256 values** (with `OperMode=2`, world 8, frame 1195): END for
  {0,1,3,4,128,129,131,132,146}, STUCK for 212 values, CRASH for 35 values (wild `JumpEngine` dispatch).
  END for t ∈ {0,1,3,4} matches the 5-entry jump table (task 2 got stuck at the wall). The bit-7 values work
  because `JumpEngine` does `asl` (×2), which drops bit 7. 146 lands on a stray table entry that happens to work.

**Conclusion (sufficiency):** `OperMode=2` alone is *not* sufficient for "the game ends". Ending also needs
(i) a valid task (Task ∈ {0..4} mod 128, normally 0 from `$DE10`), (ii) world 8 (`WorldNumber ≥ 7`, checked at
`$8469`, otherwise the game simply goes on to the next world), and (iii) a victory walk that can finish (no wall
between Mario and page `ScreenRight_PageLoc+1`, x $60). With the real axe all three hold by construction. The RTA end
is the axe-touch frame, so for the RTA definition the right goal predicate is the *event*: "OperMode becomes 2 via
`HandleAxeMetatile` in world 8", not the end of the ending sequence.

### "Jump the PC to $DE15" (ACE-style)
`probe3.py` sets the CPU PC (cynes savestate bytes 6-7) at a frame boundary (the CPU is then in the NMI or in
`EndlessLoop`):
* PC=$DE15 with A=2 (the `sta OperMode` instruction itself), world 8: END at movie frames 9877, 15624 and 17865
  (S=$FC, i.e. inside the NMI handler). CRASH at 17099 and 1195 (S=$FF: interrupted in `EndlessLoop`, so the closing
  `rts`/`rti` pulls garbage).
* PC=$DE13 (`lda #2; sta OperMode`): same results. PC=$DE0E (whole routine, also Task:=0): mostly STUCK or CRASH,
  because the trailing `jmp RemoveCoin_Axe` → `rts` returns through a stack frame that isn't there.
* In worlds 1/4 it is STUCK (task 3) or NEXTWORLD, never END.

**Answer:** yes. If ACE can make the CPU execute `lda #2 / sta $0770` (or just `sta $0770` with A=2) and then return
cleanly to the frame loop, with world 8 and a Task value from the allowed set, the ending plays out exactly as after
the axe. It doesn't need to be at $DE15: any write of 2 to $0770 does the same. The traps: the stack has to be
consistent for the final `rts`/`rti`, and the victory walk must not be blocked by a wall. In the ACE case the end
condition is therefore "OperMode=2 ∧ Task valid ∧ World=8 ∧ walk can finish". In practice ACE TASes end the game with
their own payload (e.g. jumping straight into the ending), so that is a separate end predicate from the axe.

### Necessity (does anything other than the axe ever produce OperMode=2?)
* **Static [PARTLY WRONG, see the correction at the end]:** the ROM has 7 direct `sta OperMode` sites; only `$DE15` stores 2 (A loaded by `lda #$02` at `$DE13`).
  The other 6 store 0/1/3 from immediates (`$8031` is A after InitializeMemory = 0). No indexed or indirect store in
  the ROM has an effective-address range that can reach $0770: a scan of all `sta/stx/sty/inc/dec/asl/lsr/rol/ror
  abs,X/Y` whose base lies within 255 bytes below $0770 finds 39 sites, all with small bounded indices (joypad x∈{0,1},
  sprite/metatile buffers x≤12, AreaObjectLength x≤2, ...). There are no `(zp),y` stores to page 7 targets, since the
  `($06),y` block-buffer pointer is always $05xx/$06xx. A machine-checked version of this argument is TODO; it amounts
  to the absence of OOB writes, which is exactly what ACE breaks (note 37: the `DuplicateEnemyObj` OOB write).
* **Empirical:** TAS: OperMode enters 2 exactly once (movie frame 17866, axe). Fuzz (`necessity.py 7`): 40 random
  TAS snapshots × 3 × 1500 random-pad frames = 180,000 frames, 0 entries into OperMode=2.
* `HandleAxeMetatile` is reached only via `jmp` at `$DD2A` (metatile $C5 = axe, during the player's BG collision).
  The axe metatile appears only in castle levels, and world 8 is only reachable via `PlayerEndWorld` (world+1) or
  world select. So without ACE: axe touch ⇔ OperMode becomes 2, and the game ends ⇔ that happens in world 8 (8-4).

### Resulting formal definitions (to be added to `NesMario/Smb.lean`)
* `rtaEnd g g'` (frame transition): `g.ram[$770] ≠ 2 ∧ g'.ram[$770] = 2 ∧ g'.ram[$75F] = 7`. This is the RTA end
  event; the TAS hits it at 17866.
* `gameEnds` (trace property, for the ACE/no-axe variant): eventually `ram[$7FC] = 1` (world select unlocked), with the
  `PlayerEndWorld` path as the canonical witness.

## Correction: OperMode writers

The scans above looked for `sta OperMode` plus abs,X/Y stores, and missed two things:

1. **`$82F2 inc OperMode`** (title screen, `StartWorld1`) is an 8th direct writer. This is the 0 -> 1 transition at movie
   frame 41. It could produce 2 if executed with OperMode=1. By reading the code: `$82F2` is reached from
   `GameMenuRoutine` (`$8245`, via `$8255 jmp ChkContinue`), which is only dispatched from `TitleScreenMode`, i.e. with
   OperMode=0. That argument needs control-flow integrity, so it is an obligation, not a fact about the instruction.
2. **`$90DC sta ($06),y`** (`InitializeMemory`) does reach `$0770` on cold boot (it clears pages 7..0 from Y down). It
   writes 0. So "no indexed or indirect store can reach `$0770`" and "no `(zp),y` store to page 7" are false as stated.

The 39 abs,X/Y stores/RMWs whose 256-byte window covers `$0770` (or a mirror) were judged safe by eye from expected
index ranges. That is not proved. "OperMode=2 only via `$DE15`" is therefore a conjecture under two hypotheses:
control-flow integrity AND index bounds on those stores. PC-only no-ACE does not imply it, because an out-of-bounds
data write can corrupt `$0770` while the PC stays on legal code. The empirical results (TAS: one entry; fuzz: 0 entries
in 180,000 frames) are unaffected.
