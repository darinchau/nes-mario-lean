/-
  Smb — Super Mario Bros. (JU) game-state vocabulary, milestones, and the formal objective.

  Everything here is a *pure function of a 2 KiB RAM snapshot* (`$0000-$07FF`), so the same
  definitions apply to cynes RAM, to the Lean NES model's RAM (`NesMario.Nes`), or to any
  other faithful snapshot. No emulator dependency: this module has no `IO` and no `NesMario.Nes`
  import, which keeps the proofs in later tasks independent of the machine model.

  Address citations. Every address below is the `equate` in the annotated disassembly
  (`decompiled.html`, doppelganger's SMBDIS); the comment gives the disassembly's own label and
  the instruction site when the *behaviour* (not just the name) matters. Time is in frames:
  one frame = one NMI, and `NesMario.Nes.step` produces exactly one such frame.

  Frame rule (`IntervalTimerControl`). The NMI handler does, at `$8100`:

      8100: a2 14        DecTimers   ldx #$14                    ; end offset for frame timers
      8102: ce 7f 07                 dec IntervalTimerControl
      8105: 10 07                    bpl DecTimersLoop           ; not expired -> frame timers only
      8107: a9 14                    lda #$14
      8109: 8d 7f 07                 sta IntervalTimerControl    ; reload: period = $14 + 1 = 21
      810c: a2 23                    ldx #$23                    ; ...and the interval timers too
      810e: bd 80 07     DecTimersLoop lda SelectTimer,x
      8111: f0 03                    beq SkipExpTimer
      8113: de 80 07                 dec SelectTimer,x
      8116: ca           SkipExpTimer dex
      8117: 10 f5                    bpl DecTimersLoop

  So `IntervalTimerControl` (`$077f`) decrements once per non-paused frame and reloads to `$14`
  (decimal 20) when it goes negative: a 21-frame cycle. `SelectTimer` is `$0780` and the loop
  index is `x`, so index `x` is address `$0780 + x`:

  * frame timers  = indices `$00..$14` = `$0780..$0794` — decremented *every* frame;
  * interval timers = indices `$15..$23` = `$0795..$07a3` — decremented only on the reload
    frame, i.e. once per 21 frames.

  `ScreenTimer` (`$07a0`), `WorldEndTimer` (`$07a1`), `ScrollIntervalTimer` (`$0795`),
  `EnemyIntervalTimer` (`$0796`) and `StarInvincibleTimer` (`$079f`) are all interval timers,
  which is why level transitions are quantized to 21 frames (see `notes/35`).
-/
namespace Smb

/-- A 2 KiB SMB RAM snapshot (`$0000-$07FF`). -/
abbrev Ram := ByteArray

/-! ## Raw reads -/

/-- `r8 ram a` = the byte at RAM address `a`, or `0` if `a` is outside the snapshot.

Out-of-range reads cannot happen for the addresses used below (all `< 0x800`); returning `0`
keeps the accessors total, which matters when they are used inside proofs. -/
def r8 (ram : Ram) (a : Nat) : Nat :=
  if h : a < ram.size then (ram[a]'h).toNat else 0

/-- Little-endian 16-bit read at `lo`/`lo+1`. -/
def r16 (ram : Ram) (lo : Nat) : Nat := r8 ram lo + 256 * r8 ram (lo + 1)

/-! ## Address table

Cited from the disassembly equates. The ROM's label is the `String`; the Lean accessor with the
same meaning is named after it in lowerCamelCase. -/

/-- All addresses used in this file, with the disassembly label, as `(label, address)`.
Printed by `smbtool addresses` so the note's table and the code cannot drift apart. -/
def addressTable : List (String × Nat) :=
  [ ("FrameCounter",           0x0009)  -- FrameCounter .eq $09
  , ("A_B_Buttons",            0x000a)  -- A_B_Buttons .eq $0a
  , ("GameEngineSubroutine",   0x000e)  -- GameEngineSubroutine .eq $0e
  , ("Player_State",           0x001d)  -- Player_State .eq $1d
  , ("PlayerFacingDir",        0x0033)  -- PlayerFacingDir .eq $33
  , ("Player_MovingDir",       0x0045)  -- Player_MovingDir .eq $45
  , ("Player_X_Speed",         0x0057)  -- Player_X_Speed .eq $57
  , ("Player_PageLoc",         0x006d)  -- Player_PageLoc .eq $6d
  , ("Player_X_Position",      0x0086)  -- Player_X_Position .eq $86
  , ("Player_Y_Speed",         0x009f)  -- Player_Y_Speed .eq $9f
  , ("Player_Y_HighPos",       0x00b5)  -- Player_Y_HighPos .eq $b5
  , ("Player_Y_Position",      0x00ce)  -- Player_Y_Position .eq $ce
  , ("Player_Y_MoveForce",     0x0433)  -- Player_Y_MoveForce .eq $0433
  , ("Player_CollisionBits",   0x0490)  -- Player_CollisionBits .eq $0490
  , ("WarpZoneControl",        0x06d6)  -- WarpZoneControl .eq $06d6
  , ("ChangeAreaTimer",        0x06de)  -- ChangeAreaTimer .eq $06de
  , ("SavedJoypad1Bits",       0x06fc)  -- SavedJoypad1Bits .eq $06fc
  , ("Player_X_Scroll",        0x06ff)  -- Player_X_Scroll .eq $06ff
  , ("Player_XSpeedAbsolute",  0x0700)  -- Player_XSpeedAbsolute .eq $0700
  , ("Player_X_MoveForce",     0x0705)  -- Player_X_MoveForce .eq $0705  (x subpixel)
  , ("VerticalForce",          0x0709)  -- VerticalForce .eq $0709
  , ("PlayerChangeSizeFlag",   0x070b)  -- PlayerChangeSizeFlag .eq $070b
  , ("FlagpoleCollisionYPos",  0x070f)  -- FlagpoleCollisionYPos .eq $070f
  , ("PlayerEntranceCtrl",     0x0710)  -- PlayerEntranceCtrl .eq $0710
  , ("CrouchingFlag",          0x0714)  -- CrouchingFlag .eq $0714
  , ("GameTimerSetting",       0x0715)  -- GameTimerSetting .eq $0715
  , ("Sprite0HitDetectFlag",   0x0722)  -- Sprite0HitDetectFlag .eq $0722
  , ("ScrollLock",             0x0723)  -- ScrollLock .eq $0723
  , ("ScreenRoutineTask",      0x073c)  -- ScreenRoutineTask .eq $073c
  , ("StarFlagTaskControl",    0x0746)  -- StarFlagTaskControl .eq $0746
  , ("TimerControl",           0x0747)  -- TimerControl .eq $0747
  , ("AreaType",               0x074e)  -- AreaType .eq $074e
  , ("AltEntranceControl",     0x0752)  -- AltEntranceControl .eq $0752
  , ("FetchNewGameTimerFlag",  0x0757)  -- FetchNewGameTimerFlag .eq $0757
  , ("NumberOfLives",          0x075a)  -- NumberOfLives .eq $075a
  , ("HalfwayPage",            0x075b)  -- HalfwayPage .eq $075b
  , ("LevelNumber",            0x075c)  -- LevelNumber .eq $075c
  , ("WorldNumber",            0x075f)  -- WorldNumber .eq $075f
  , ("AreaNumber",             0x0760)  -- AreaNumber .eq $0760
  , ("OperMode",               0x0770)  -- OperMode .eq $0770
  , ("OperMode_Task",          0x0772)  -- OperMode_Task .eq $0772
  , ("GamePauseStatus",        0x0776)  -- GamePauseStatus .eq $0776
  , ("IntervalTimerControl",   0x077f)  -- IntervalTimerControl .eq $077f
  , ("Timers",                 0x0780)  -- Timers .eq $0780 {addr/36}
  , ("GameTimerCtrlTimer",     0x0787)  -- GameTimerCtrlTimer .eq $0787
  , ("ScrollIntervalTimer",    0x0795)  -- ScrollIntervalTimer .eq $0795  (interval)
  , ("EnemyIntervalTimer",     0x0796)  -- EnemyIntervalTimer .eq $0796  (interval)
  , ("StarInvincibleTimer",    0x079f)  -- StarInvincibleTimer .eq $079f  (interval)
  , ("ScreenTimer",            0x07a0)  -- ScreenTimer .eq $07a0        (interval)
  , ("WorldEndTimer",          0x07a1)  -- WorldEndTimer .eq $07a1      (interval)
  , ("GameTimerDisplay",       0x07f8)  -- GameTimerDisplay .eq $07f8 {addr/3}
  ]

/-! ## Game mode -/

/-- `OperMode` `$0770`: 0 = title screen, 1 = game mode, 2 = victory, 3 = game over.
Equates: `GameModeValue .eq 1`, `VictoryModeValue .eq 2`, `GameOverModeValue .eq 3`. -/
def operMode (ram : Ram) : Nat := r8 ram 0x0770

/-- `OperMode_Task` `$0772`: task selector inside the current mode. -/
def operModeTask (ram : Ram) : Nat := r8 ram 0x0772

/-- `GameEngineSubroutine` `$0e`: index into the dispatch table at `$b04a`. -/
def gameEngineSubroutine (ram : Ram) : Nat := r8 ram 0x000e

/-- `0x02` — `VictoryModeValue`: `HandleAxeMetatile` (`$de0e`) sets `OperMode` to this when the
player touches the axe in 8-4. This is the terminating event of the run. -/
def operModeVictory : Nat := 0x02

/-! ## Level identity -/

/-- `WorldNumber` `$075f`, zero-based (world 1 = 0). -/
def worldNumber (ram : Ram) : Nat := r8 ram 0x075f
/-- `LevelNumber` `$075c`, zero-based dash number (1-1 = 0). -/
def levelNumber (ram : Ram) : Nat := r8 ram 0x075c
/-- `AreaNumber` `$0760`, the internal area index used by the area loader. -/
def areaNumber (ram : Ram) : Nat := r8 ram 0x0760
/-- `AreaType` `$074e`: 0 water, 1 ground, 2 underground, 3 castle. -/
def areaType (ram : Ram) : Nat := r8 ram 0x074e
/-- `HalfwayPage` `$075b`: page of the checkpoint. -/
def halfwayPage (ram : Ram) : Nat := r8 ram 0x075b
/-- `AltEntranceControl` `$0752`: nonzero when entering an area by pipe/vine (set at `$b210`). -/
def altEntranceControl (ram : Ram) : Nat := r8 ram 0x0752

/-! ## Player motion state -/

/-- `Player_PageLoc` `$6d`: high byte of the player's 16-bit x coordinate. -/
def playerPageLoc (ram : Ram) : Nat := r8 ram 0x006d
/-- `Player_X_Position` `$86`: low byte of the player's x coordinate. -/
def playerXPosition (ram : Ram) : Nat := r8 ram 0x0086
/-- `Player_X_MoveForce` `$0705`: the x subpixel accumulator (`PlayerXSpeed` is `$0700`'s
neighbour; `$0705` is added to the position as the fractional part). -/
def playerXSubpixel (ram : Ram) : Nat := r8 ram 0x0705
/-- Absolute player x in pixels: `PageLoc * 256 + X_Position`. -/
def playerX (ram : Ram) : Nat := playerPageLoc ram * 256 + playerXPosition ram
/-- Player x in 1/256-pixel units (24-bit): `playerX * 256 + subpixel`. Two frames of vertical
progress can be compared exactly with this, without losing the subpixel accumulator. -/
def playerX24 (ram : Ram) : Nat := playerX ram * 256 + playerXSubpixel ram
/-- `Player_X_Speed` `$57`, signed 8-bit; `0x28` (40) is the walking/running maximum. -/
def playerXSpeed (ram : Ram) : Nat := r8 ram 0x0057
/-- `Player_XSpeedAbsolute` `$0700`: unsigned speed used by the animation code. -/
def playerXSpeedAbsolute (ram : Ram) : Nat := r8 ram 0x0700
/-- `Player_Y_HighPos` `$b5`: 0 = on screen, 1 = above, 2 = below. -/
def playerYHighPos (ram : Ram) : Nat := r8 ram 0x00b5
/-- `Player_Y_Position` `$ce`: low byte of the player's y coordinate. -/
def playerYPosition (ram : Ram) : Nat := r8 ram 0x00ce
/-- Absolute player y in pixels: `Y_HighPos * 256 + Y_Position`. -/
def playerY (ram : Ram) : Nat := playerYHighPos ram * 256 + playerYPosition ram
/-- `Player_Y_Speed` `$9f`, signed 8-bit (positive = up). -/
def playerYSpeed (ram : Ram) : Nat := r8 ram 0x009f
/-- `Player_Y_MoveForce` `$0433`: the y subpixel accumulator. -/
def playerYSubpixel (ram : Ram) : Nat := r8 ram 0x0433
/-- `Player_State` `$1d`: 0 = on ground, 1 = jumping/swimming, 2 = falling into pipe area,
3 = climbing the flagpole. -/
def playerState (ram : Ram) : Nat := r8 ram 0x001d
/-- `PlayerFacingDir` `$33`: 1 = left, 2 = right, 3 = right with power-up drawn mirrored. -/
def playerFacingDir (ram : Ram) : Nat := r8 ram 0x0033
/-- `Player_MovingDir` `$45`: 1 = left, 2 = right, 0 = not moving. -/
def playerMovingDir (ram : Ram) : Nat := r8 ram 0x0045
/-- `VerticalForce` `$0709`: current jump force. -/
def verticalForce (ram : Ram) : Nat := r8 ram 0x0709
/-- `Player_CollisionBits` `$0490`: bit 0 = foot collision. -/
def playerCollisionBits (ram : Ram) : Nat := r8 ram 0x0490
/-- `CrouchingFlag` `$0714`. -/
def crouchingFlag (ram : Ram) : Nat := r8 ram 0x0714
/-- `PlayerEntranceCtrl` `$0710`: entry animation selector from the level header. -/
def playerEntranceCtrl (ram : Ram) : Nat := r8 ram 0x0710

/-! ## Timers, including the 21-frame frame rule -/

/-- `IntervalTimerControl` `$077f`: counts 20, 19, … 0 and reloads to 20 (`$8102-$8109`). -/
def intervalTimerControl (ram : Ram) : Nat := r8 ram 0x077f

/-- The frame-rule period, from `lda #$14` / `sta IntervalTimerControl` at `$8107-$8109`:
the counter takes the values `20 … 0`, so a full rule is 21 frames. -/
def frameRulePeriod : Nat := 0x14 + 1

/-- `SelectTimer,x` base address `$0780` (`Timers .eq $0780 {addr/36}`). -/
def timersBase : Nat := 0x0780

/-- Highest timer index that is decremented *every* frame: `ldx #$14` at `$8100`. -/
def lastFrameTimerIndex : Nat := 0x14

/-- Highest timer index: `ldx #$23` at `$810c`. -/
def lastTimerIndex : Nat := 0x23

/-- Is the timer at RAM address `a` an *interval* timer (decremented once per 21 frames)? -/
def isIntervalTimer (a : Nat) : Bool :=
  decide (timersBase + lastFrameTimerIndex < a) && decide (a ≤ timersBase + lastTimerIndex)

/-- Is the timer at RAM address `a` a *frame* timer (decremented every frame)? -/
def isFrameTimer (a : Nat) : Bool :=
  decide (timersBase ≤ a) && decide (a ≤ timersBase + lastFrameTimerIndex)

/-- `ScreenTimer` `$07a0` (interval timer): counts to 0 in 21-frame steps, then
`ScreenRoutineTask` advances (`$889d-$88ad`). -/
def screenTimer (ram : Ram) : Nat := r8 ram 0x07a0
/-- `WorldEndTimer` `$07a1` (interval timer): `$8458` sets it to 6 and `PlayerEndWorld`
(`$8461`) waits for it to reach 0 — 6 frame rules. -/
def worldEndTimer (ram : Ram) : Nat := r8 ram 0x07a1
/-- `EnemyIntervalTimer` `$0796` (interval timer). The star-flag task sets the object-5 copy
(`$079b`, `$d399: sta EnemyIntervalTimer,x` with `x = ObjectOffset = 5`) to 6 when the flag is
down, and `DelayToAreaEnd` (`$d3a2`) waits for it — 6 frame rules before the area ends. -/
def enemyIntervalTimer (ram : Ram) : Nat := r8 ram 0x0796
/-- `StarFlagTaskControl` `$0746`: 0 fireworks, 1 timer points, 2 raise flag, 3 delay, ≥ 4 done.
`PlayerEndLevel` (`$b2f6`) tests it against `#5` before moving to the next area. -/
def starFlagTaskControl (ram : Ram) : Nat := r8 ram 0x0746
/-- `ChangeAreaTimer` `$06de`, a *frame* timer (decremented explicitly at `$b090`/`$b20b`), so
pipe animations are frame-exact, not frame-rule quantized. -/
def changeAreaTimer (ram : Ram) : Nat := r8 ram 0x06de
/-- `GameTimerCtrlTimer` `$0787` (frame timer): drives the game-timer countdown. -/
def gameTimerCtrlTimer (ram : Ram) : Nat := r8 ram 0x0787
/-- `GameTimerDisplay` `$07f8-$07fa`, three BCD digits of the on-screen timer. -/
def gameTimerDisplay (ram : Ram) : Nat := r16 ram 0x07f8
/-- `GameTimerSetting` `$0715`: the header's initial time. -/
def gameTimerSetting (ram : Ram) : Nat := r8 ram 0x0715
/-- `FrameCounter` `$09`: incremented once per non-lagging frame at `$8119`. -/
def frameCounter (ram : Ram) : Nat := r8 ram 0x0009
/-- `StarInvincibleTimer` `$079f` (interval timer). -/
def starInvincibleTimer (ram : Ram) : Nat := r8 ram 0x079f

/-! ## The objective

`notes/30` fixes the measurable objective:

`frames = (first frame with OperMode=1, OperMode_Task=3, GameEngineSubroutine=8 in 1-1)`
`       .. (first frame with OperMode=2)`

i.e. from the first frame on which the player has control in 1-1 to the frame on which the axe
is touched. For the HappyLee TAS that is movie frame 195 to movie frame 17866, 17671 frames.
-/

/-- First frame on which the player controls Mario in a level: `OperMode = 1`,
`OperMode_Task = 3`, `GameEngineSubroutine = 8` (`PlayerCtrlRoutine`, `$b0e9`). -/
def isControl (ram : Ram) : Bool :=
  operMode ram == 0x01 && operModeTask ram == 0x03 && gameEngineSubroutine ram == 0x08

/-- First frame of victory mode: the axe has been touched (`$de0e`). -/
def isAxe (ram : Ram) : Bool := operMode ram == operModeVictory

/-- Index of the first element satisfying `p`. -/
def firstIndex (p : Ram → Bool) : List Ram → Option Nat
  | [] => none
  | x :: xs => if p x then some 0 else (firstIndex p xs).map (· + 1)

/-- `objective frames` = the number of frames from the first control frame to the first
`OperMode = 2` frame (both inclusive, so it is `axeFrame - controlFrame`).
`none` if the run never gets control or never reaches the axe. -/
def objective (frames : List Ram) : Option Nat :=
  match firstIndex isControl frames with
  | none => none
  | some c => firstIndex isAxe (List.drop c frames)

/-- The control frame (absolute movie frame), if any. -/
def controlFrame (frames : List Ram) : Option Nat := firstIndex isControl frames

/-- The axe frame (absolute movie frame), if any. -/
def axeFrame (frames : List Ram) : Option Nat := firstIndex isAxe frames

/-! ### Aliases used by the game plan (`notes/20-game-plan.md`)

The predicates above are the two boundary conditions the plan calls `controlStart` and
`axeReached`; both names are kept so downstream statements can use either. -/

/-- `controlStart` = `isControl`: the frame Mario is first controllable in a level. -/
def controlStart : Ram → Bool := isControl

/-- `axeReached` = `isAxe`: the frame victory mode is entered (axe touched). -/
def axeReached : Ram → Bool := isAxe

@[simp] theorem controlStart_eq_isControl (ram : Ram) : controlStart ram = isControl ram := rfl
@[simp] theorem axeReached_eq_isAxe (ram : Ram) : axeReached ram = isAxe ram := rfl

/-! ## Sanity lemmas about the frame rule

These are the facts the 21-frame quantization argument rests on; they are `decide`-checked, so
no `sorry` and no axioms.
-/

/-- The frame rule is 21 frames: `IntervalTimerControl` counts `20 … 0` (`$8107-$8109`). -/
theorem frameRulePeriod_eq : frameRulePeriod = 21 := rfl

/-- `$0795 ScrollIntervalTimer` is an interval timer (ticks once per 21 frames). -/
theorem scrollIntervalTimer_isInterval : isIntervalTimer 0x0795 = true := by decide

/-- `$0796 EnemyIntervalTimer` is an interval timer. -/
theorem enemyIntervalTimer_isInterval : isIntervalTimer 0x0796 = true := by decide

/-- `$079f StarInvincibleTimer` is an interval timer. -/
theorem starInvincibleTimer_isInterval : isIntervalTimer 0x079f = true := by decide

/-- `$07a0 ScreenTimer` is an interval timer. -/
theorem screenTimer_isInterval : isIntervalTimer 0x07a0 = true := by decide

/-- `$07a1 WorldEndTimer` is an interval timer. -/
theorem worldEndTimer_isInterval : isIntervalTimer 0x07a1 = true := by decide

/-- `$0794` (the last entry of the `ldx #$14` range) is still a frame timer. -/
theorem lastFrameTimer_isFrame : isFrameTimer 0x0794 = true := by decide

/-- `$0795` is *not* a frame timer — it is the first interval timer. -/
theorem scrollIntervalTimer_notFrame : isFrameTimer 0x0795 = false := by decide

/-- `$0787 GameTimerCtrlTimer` is a frame timer: the in-level game-timer countdown is frame-exact. -/
theorem gameTimerCtrlTimer_isFrame : isFrameTimer 0x0787 = true := by decide

/-- `$06de ChangeAreaTimer` is not part of the `Timers` array at all: pipe animations are
frame-exact (`dec ChangeAreaTimer` at `$b090` / `$b20b` runs every frame). -/
theorem changeAreaTimer_notFrame : isFrameTimer 0x06de = false := by decide

/-- `isControl` is exactly the `notes/30` predicate. -/
theorem isControl_iff (ram : Ram) :
    isControl ram = true ↔ operMode ram = 1 ∧ operModeTask ram = 3 ∧ gameEngineSubroutine ram = 8 := by
  simp [isControl, Bool.and_eq_true, and_assoc]

/-- `isAxe` is exactly `OperMode = 2`. -/
theorem isAxe_iff (ram : Ram) : isAxe ram = true ↔ operMode ram = 2 := by
  simp [isAxe, operModeVictory]

/-! ## Milestone rows

A *milestone* is a frame on which the 6-tuple
`(WorldNumber, LevelNumber, AreaNumber, OperMode, OperMode_Task, GameEngineSubroutine)`
changes. That is the coarse progress signal a search needs: it names every level load, pipe
entry/exit, flagpole slide, end-of-level wait and control hand-over, together with the player's
position and the frame-rule phase at that instant.

`Tools/Smb.lean` prints these rows as CSV; `tools/smb_ram.py` produces the same table from
cynes RAM (cross-check G3), so the field order and the `event` rules below are part of the
interface. -/

/-- The 6-tuple whose change defines a milestone. -/
def milestoneTuple (ram : Ram) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (worldNumber ram, levelNumber ram, areaNumber ram, operMode ram, operModeTask ram,
   gameEngineSubroutine ram)

/-- Event label: a pure function of `(OperMode, OperMode_Task, GameEngineSubroutine)`.
Named after the dispatch table at `$b04a`. -/
def eventOf (oper task ges : Nat) : String :=
  if oper == 0x02 then "axe"                                  -- HandleAxeMetatile, $de0e
  else if oper == 0x01 && task == 0x03 && ges == 0x08 then "control"
  else if oper == 0x00 then "load"                            -- OperMode 0: level-load screens
  else if oper == 0x03 then "gameover"                        -- GameOverModeValue
  else if oper == 0x01 then
    if ges == 0x03 then "pipe"            -- VerticalPipeEntry, $b1e5
    else if ges == 0x02 then "pipeexit"   -- SideExitPipeEntry, $b206
    else if ges == 0x04 then "slide"      -- FlagpoleSlide, $b2a4
    else if ges == 0x05 then "endlevel"   -- PlayerEndLevel, $b2ca
    else if ges == 0x07 then "entrance"   -- PlayerEntrance, $b069
    else if ges == 0x08 then "ctrl"       -- PlayerCtrlRoutine, $b0e9
    else if ges == 0x00 then "timerinit"  -- Entrance_GameTimerSetup, $9141
    else if ges == 0x06 then "lose"       -- PlayerLoseLife, $91cd
    else if ges == 0x0b then "death"      -- PlayerDeath, $b269
    else ""
  else ""

/-- One milestone row. `frame` is the 0-based movie frame of the RAM snapshot. -/
structure Row where
  frame : Nat
  world : Nat
  level : Nat
  area : Nat
  oper : Nat
  task : Nat
  ges : Nat
  itc : Nat
  px : Nat
  py : Nat
  state : Nat
  event : String
deriving Repr, Inhabited

/-- Build a row from a RAM snapshot. -/
def rowOf (frame : Nat) (ram : Ram) : Row :=
  { frame := frame, world := worldNumber ram, level := levelNumber ram, area := areaNumber ram
    oper := operMode ram, task := operModeTask ram, ges := gameEngineSubroutine ram
    itc := intervalTimerControl ram, px := playerX ram, py := playerY ram
    state := playerState ram, event := eventOf (operMode ram) (operModeTask ram)
      (gameEngineSubroutine ram) }

/-- The header line of the CSV milestone table. -/
def rowHeader : String := "frame,world,level,area,oper,task,ges,itc,px,py,state,event"

/-- Comma-separated rendering of a row (matches `tools/smb_ram.py`). -/
def Row.csv (r : Row) : String :=
  s!"{r.frame},{r.world},{r.level},{r.area},{r.oper},{r.task},{r.ges},{r.itc},{r.px},{r.py},{r.state},{r.event}"

/-- Milestone rows of a run: one row per frame whose `milestoneTuple` differs from the previous
frame's (the first frame always produces a row). -/
def milestones (frames : List Ram) : List Row :=
  let rec go (prev : Option (Nat × Nat × Nat × Nat × Nat × Nat)) (i : Nat) (acc : List Row) :
      List Ram → List Row
    | [] => acc.reverse
    | x :: xs =>
      let t := milestoneTuple x
      if prev == some t then go prev (i + 1) acc xs
      else go (some t) (i + 1) (rowOf i x :: acc) xs
  go none 0 [] frames

end Smb
