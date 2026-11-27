# 104 — The ROM horizontal-speed law of 8-4 room 4, in Lean and against the emulator

Route (a) of the two arms closing premises 2–4 of
[103](103-room4-distance-to-entry-only.md). Three new files:

| file | status |
|---|---|
| `NesMario/Endgame/Room4SpeedLaw.lean` | green (`lake env lean`), 0 `sorry`, 0 errors, 6 deprecation warnings |
| `tools/endgame/room4_speedlaw_check.py` | model == emulator on all 696 room-4 frames |
| `notes/104-room4-speed-law.md` | this file |

Nothing existing was modified; nothing was committed.

## 1. The ROM blocks, with the instructions that matter

`.cache/smb.txt`, player horizontal control. Four blocks, in execution order within one
frame.

### 1.1 `$b0e9 PlayerCtrlRoutine` — the pad byte is gated before anything else

```
b0e9 PlayerCtrlRoutine:
b0ef  lda GameEngineSubroutine
b0f2  cmp #$0b / beq LeaveCtrl
b0f6  dey                     ; Y = 1
b0f7  cpy AreaType
b0f9  beq LeaveCtrl           ; not the water area: pass the pad through
b0fb  lda Player_Y_HighPos
b0fd  cmp #$01 / bne DisJoyp  ; off the top of the screen: pad = 0
b101  lda Player_Pos_ForScroll
b104  cmp #$d0 / bcs DisJoyp  ; below $d0: pad = 0
b107  lda SavedJoypadBits    ; (the surviving path)
b10a  and #%11000000 / sta A_B_Buttons
b10e  and #%00000011 / sta Left_Right_Buttons
b115  and #%00001100 / sta Up_Down_Buttons
```

Consequence for room 4: `AreaType = 0` at every frame (all 696, verified by the checker's
`inv` readout), so the gate is open and `Left_Right_Buttons = pad & 3`,
`A_B_Buttons = pad & $c0`. The water band only closes if `Player_Y_HighPos ≠ 1` or
`Player_Pos_ForScroll ≥ $d0`.

`$b119`–`$b129`: `Down` + on ground + L/R held ⇒ both button bytes are zeroed (crouch).

### 1.2 `$b479 CheckForJumping` / `$b4a0 InitJS` — this is what ends the walk

```
b479 CheckForJumping:
b47d  lda JumpspringAnimCtrl / b480 cmp #$01 / b483 bcs NoJump
b485  lda A_B_Buttons / b489 and #A_Button
b48b  beq NoJump                  ; no A: nothing
b48d  lda PreviousA_B_Buttons / b491 and #%10000000 / b495 beq InitJS
b497  lda JumpSwimTimer / b49b bne InitJS
b49d  lda Player_Y_Speed / b4a1 bpl InitJS
b4a3  inc JumpSwimTimer / ...
b4a9 InitJS: lda #$01 / sta Player_State        ; <-- state 0 -> 1
```

On the movie: A is pressed at frame 28 of room 4 (`pad = $83`) and `$001d` goes
`0 → 1` in that same frame, `$009f` (Y speed) `0 → −$18` at t = 29 and stays frozen at
`−$18` for the remainder (`$0705` frozen at `$48`, `$0045 = 1`). So `cap` is *not* a
subtle claim in the movie — the whole post-jump walk is a frozen `$57` — but the law
must hold for every pad byte, which is what the Lean statement quantifies over.

### 1.3 `$b51c X_Physics` — the two table rows, and nothing else

Full transcription with the branch structure (this is what `Room4SpeedLaw.sel` encodes):

```
b51c  ldy #$00            ; y = cap row
b51e  sty $00             ; $00 = friction row
b520  lda Player_State / b522 beq ProcPRun
b524  lda Player_XSpeedAbsolute
b527  cmp #$19 / b529 bcs GetXPhy      ; airborne, |speed| >= 25:  y=0, $00=0
b52b  bcc ChkRFast                     ; airborne, |speed| <  25
b52d ProcPRun  iny                     ; on ground: y = 1
b52e  lda AreaType / b531 beq ChkRFast ; WATER: y = 2, $00 = 1
b533  dey                              ; non-water: y = 0
b534  lda Left_Right_Buttons / b536 cmp Player_MovingDir / b538 bne ChkRFast
b53a  lda A_B_Buttons / b53c and #B_Button / b53e bne SetRTmr
b540  lda RunningTimer / b543 bne GetXPhy
b545 ChkRFast  iny / b546 inc $00
b548  lda RunningSpeed / b54b bne FastXSp
b54d  lda Player_XSpeedAbsolute / b550 cmp #$21 / b552 bcc GetXPhy
b554 FastXSp   inc $00
b556  jmp GetXPhy
b559 SetRTmr   lda #$0a / b55b sta RunningTimer   ; y=0, $00=0
b55e GetXPhy   lda MaxLeftXSpdData,y              ; $b440 = d8 e8 f0
b564  lda GameEngineSubroutine / b566 cmp #$07 / b56a ldy #$03
b56c GetXPhy2  lda MaxRightXSpdData,y             ; $b443 = 28 18 10, $b446 = 0c
b572  ldy $00 / b574 lda FrictionData,y           ; $b447 = e4 98 d0
b57f  lda PlayerFacingDir / b581 cmp Player_MovingDir / b583 beq ExitPhy
b585  asl FrictionAdderLow / b588 rol FrictionAdderHigh
```

Two facts that matter and that neither `Room4WaterStep` nor `Room4XPhysics` carried:

* **Both** clamps come out of the same row: `MaxLeftXSpdData,y` and `MaxRightXSpdData,y`.
  `Room4XPhysics.capOf` keeps only the right one; the left one is what makes the
  *reverse* direction (`$b60d/b610 bpl / $b612 lda MaximumLeftSpeed`) bounded by `232`.
* The adder is **doubled, as a 16-bit value with the carry into `$0701`**, when
  `PlayerFacingDir ≠ Player_MovingDir`: `asl` of `$98` is `$130`, i.e.
  `(lo, hi) = ($30, $01)`, a total adder of **304**, not 152. That is precisely
  `Room4Simulation.credit = 152` being unequal to 0: `gain`'s `+ credit` term *is* this
  `asl`/`rol`.

`$b51c`–`$b58b` contains no store to `$57`/`$705`/`$700`: it only selects.

### 1.4 `ImposeFriction $b5cc` — the single adder per frame

```
b5cc  and Player_CollisionBits / b5d1 bne JoypFrict   ; no enemy/offscreen mask -> $b5d3
b5d3  lda Player_X_Speed / b5d6 beq ExitFriction
b5d7  bpl RghtFrict                                  ; sign of $57 picks the direction
b5db JoypFrict  lsr A / b5dc bcc LeftFrict           ; bit 0 of (L/R & collbits)
b5e2 LeftFrict   adc FrictionAdderLow / b5e5 sta Player_X_MoveForce
b5ea  adc FrictionAdderHigh / b5ed sta Player_X_Speed
b5ef  cmp MaximumRightSpeed / b5f2 bmi ExitFriction
b5f4  lda MaximumRightSpeed / b5f7 sta Player_X_Speed
b600 RghtFrict   sbc FrictionAdderLow / b603 sta Player_X_MoveForce
b608  sbc FrictionAdderHigh / b60b sta Player_X_Speed
b60d  cmp MaximumLeftSpeed / b610 bpl ExitFriction
b612  lda MaximumLeftSpeed / b615 sta Player_X_Speed
b617 ExitFriction:
b617  lda Player_X_Speed / b61a bpl XSpdSign
b61b  eor #$ff / b61d adc #$01
b620 SetAbsSpd  sta Player_XSpeedAbsolute
```

It is entered from exactly two places, and **at most once per frame**:
`$b363` (`OnGroundStateSub`, unconditional) and `$b3b0` (`LRAir`, only when
`Left_Right_Buttons ≠ 0`); `$b398` (`ProcSwim`) is guarded by `SwimmingFlag`, which is 0 in
room 4. So `$57`/`$705` get one `adc`/`sbc` per frame — that is `gain`. There is no
`inc $57`, no `asl $57`, anywhere in the horizontal path.

> Correction to the brief: the swim/tap-jump speed adder is not a separate
> `$57`-incrementer — jump distance in this game is horizontal *velocity carried into the
> jump*, and in water the `ProcSwim` path exists but is gated off
> (`SwimmingFlag $0704 = 0`). Grepping for `inc Player_X_Speed` returns nothing; the only
> writers of `$57` in the whole player path are `$b5ed`, `$b5f7`, `$b60b`, `$b615`, plus
> `GetPlayerAnimSpeed`'s `$b5c0/b5c2 lda #$00` skid nullification (already modelled in
> `Room4WaterStep.update` as the `abs < 11` skid rule).

## 2. The model (`Room4SpeedLaw.lean`)

```
romB440 : List Nat := [0xD8, 0xE8, 0xF0, 0x28, 0x18, 0x10, 0x0C, 0xE4, 0x98, 0xD0]
romB440_layout : romB440 = maxLeftTable ++ maxRightTable ++ [maxRightEntrance] ++ fricTable
romB440_entries : maxLeftTable.getD 1 0 = 232 ∧ … ∧ fricTable.getD 1 0 = 152 ∧ …
```

`Ctl` is the ten bytes `$b51c` reads (`state abs area lr mdir ab rtm run ges face`), and

```
sel      : Ctl → Nat × Nat        -- `$b51c`-`$b556`: (cap row in y, friction row in $00)
maxLeftOf / maxRightOf : Ctl → Nat -- `$b55e` / `$b56c`, with the `ldy #$03` entrance clamp
fricRaw  : Ctl → Nat              -- `$b574`
fricLoOf / fricHiOf : Ctl → Nat   -- `$b5e2` low byte, `$b5ea` high byte (the `asl`/`rol`)
adderOf  : Ctl → Nat              -- 256 * hi + lo  == 152 aligned, 304 on a facing mismatch
```

`Guarded c` is the room invariant on those bytes (`area = 0`, `abs ≤ 24`, `run = 0`,
`ges = 8`), and the row lemmas are:

| theorem | statement | ROM site |
|---|---|---|
| `sel_water_ground` | `state = 0 → (sel c).1 = 2` | `b52d`/`b52e`/`b545` |
| `sel_water_air` | `state ≠ 0 → (sel c).1 = 1` | `b524`–`b52b` |
| `sel_fric_water` | `(sel c).2 = 1` on every guarded path | `b546`/`b54d` |
| `maxRight_le_24` | `maxRightOf c ≤ 24` | `b56c` |
| `maxRight_ge_16` | `16 ≤ maxRightOf c` | `b56c` |
| `maxLeft_ge_232` / `maxLeft_le_240` | `232 ≤ maxLeftOf c ≤ 240` | `b55e` |
| `adder_aligned` | `face = mdir → adderOf c = 152` | `b583 beq ExitPhy` |
| `adder_mismatch` | `face ≠ mdir → adderOf c = 304` | `b585 asl` / `b588 rol` |
| `fricHi_le_one`, `fricLo_lt_256` | the byte-splitting side conditions | `$0701`/`$0702` |

The numeric theorem, which is the one that consumes them:

```lean
theorem impose_water {c : Ctl} (h : Guarded c) (s f mask : Nat)
    (hs : s ≤ 24 ∨ 232 ≤ s ∧ s < 256) (hf : f < 256) :
    Room4Simulation.forward
        (Bounds.imposeFriction s f mask (fricLoOf c) (fricHiOf c) (maxLeftOf c) (maxRightOf c)).1
        (Bounds.imposeFriction s f mask (fricLoOf c) (fricHiOf c) (maxLeftOf c) (maxRightOf c)).2.1
        ≤ Room4Simulation.forward s f + adderOf c ∧
      … / 256 ≤ 24
```

proved by instantiating `Room4Simulation.water_friction` with the *ROM-selected*
`(lo, hi, left, right)`. The controller byte (`mask`) and the speed signs are arbitrary, so
this covers every pad byte and both directions; `cap`, `gain` and `skid` are then the three
`FrameBounds` fields extracted by `cap_holds` / `gain_holds` / `skid_holds`.

## 3. The three `FrameBounds` fields: which are theorems now

| field | status | from |
|---|---|---|
| `cap` | **theorem** `cap_holds` | `frameBounds_of_romLaw` + `impose_water` (rows) |
| `gain` | **theorem** `gain_holds` | same; the `+152 credit` term is `adder_mismatch` |
| `skid` | **theorem** `skid_holds` | `Room4WaterStep.bounds_of_paths` (trajectory) |
| `rest` | **theorem** `rest_holds` | `AtEntry` |

Nothing in `Room4SpeedLaw.lean` is a hypothesis except the two framing structures:

```lean
structure Step (m : Nat → Nes) (n : Nat) : Prop where
  frame : ∀ t < n, ∃ u, Room4WaterStep.project (m (t + 1)) =
    Room4WaterStep.update (Room4WaterStep.project (m t)) u

def AtEntry (m : Nat → Nes) : Prop := Room4WaterStep.project (m 0) = Room4WaterStep.entry
```

and

```lean
theorem frameBounds_of_romLaw {m : Nat → Nes} {n : Nat} (he : AtEntry m) (h : Step m n) :
    Room4Simulation.FrameBounds m n
```

So `Step.frame` — "every frame of the real machine is one `update` step" — is the *whole*
remaining premise. It is a path-coverage statement (group 5 of `notes/103`), not a
numeric one; `impose_water` makes the numeric half unconditional.

## 4. Model vs emulator, 696 frames

```
PYTHONUTF8=1 python tools/endgame/room4_speedlaw_check.py
frames replayed: 696   mismatching frames: 0
model == emulator on $0057, $0705, $0700, $0033, $0045, $0703 for all 696 frames
  spd:  model range [1..24]      ($57)
  mf:   model range {0, 8, …, 248} ($0705, multiples of 8 — the `$98` row plus `asl`)
  absr: model range [1..24]      ($0700)
```

The checker replays the movie from `.cache/r4_entry.npy` (`entry_emu()`), and each frame
compares the model's bit-exact prediction of six bytes against the emulator. It is
strictly stronger than needed: `face`, `mdir` and `RunningSpeed` are also required to
match, and they do. Frame-by-frame output: `--verbose`.

### 4.1 Off-path: every pad byte, not just the movie's

`--fuzz 40` takes the movie's frame-start state for the first 40 frames and, from each,
runs all 256 pad bytes through the emulator, comparing the model's prediction:

```
fuzz: 10240 (frame, pad) pairs from the first 40 movie states, 4112 mismatches
  by pad bits (Start 0x10 / Select 0x20 / Up-Down 0x0c):
    Start|Select set:      7680 pairs,  4112 mismatching
    Start|Select clear:    2560 pairs,     0 mismatching
```

**Every mismatch has Start or Select set**, i.e. the `PauseRoutine`, which is not part of
the horizontal control path (`$b0e9` never sees those bits differently — pause returns
before it). On the 64 pads the law actually governs, the model is exact on all 40 states.
That is the strongest off-path evidence available without symbolic search over states, and
it is what `Step.frame` needs for its `u`-quantified claim on the movie's reachable set.

## 5. Axiom audit (important)

The repo convention (`notes/84`) is kernel `decide`, **not** `native_decide`. My new file
honours it:

```
impose_water      -> [propext, Classical.choice, Quot.sound]
adder_mismatch    -> [propext, Quot.sound]
adder_aligned     -> [propext, Quot.sound]
sel_fric_water    -> [propext, Quot.sound]
maxRight_le_24    -> [propext, Quot.sound]
romB440_entries   -> [propext]
```

But the assembled `FrameBounds` is **not** axiom-clean, and the reason is upstream:

```
frameBounds_of_romLaw -> [propext, Classical.choice, Quot.sound,
  Room4WaterStep.closed._native.bv_decide.ax_1_10, Room4WaterStep.second._native.bv_decide.ax_1_{12,17,22},
  Room4WaterStep.gainSkid._native.bv_decide.ax_1_{12,17}, Room4WaterStep.localBounds._native.bv_decide.ax_1_9,
  Room4WaterStep.valPair._native.bv_decide.ax_1_{5,10}]
```

`Room4WaterStep.lean` uses `bv_decide` at six sites (lines 70, 76, 82, 92, 156, 159), and
`bv_decide` compiles a decision procedure to native code, emitting `Lean.ofReduceBool`-style
axioms. Replacing them by `decide`/`omega` is the remaining hygiene task for a fully
kernel-checked `FrameBounds`; it is orthogonal to the speed law.

## 6. Remaining obligations

1. **`Step.frame`** — the path-coverage obligation, exact goal text:

   ```
   ∀ t < n, ∃ u, NesMario.Room4WaterStep.project (m (t + 1)) =
     NesMario.Room4WaterStep.update (NesMario.Room4WaterStep.project (m t)) u
   ```

   `Room4Dispatch`/`Room4XPhysics` supply the writer walk and the row selection; what is
   still open is the *bus* half (`$57`/`$705`/`$700` are written only by the sites modelled
   in `update`, on every frame, in that order) — the same shape as `Bounds/RamPc` for the
   rest of the program.
2. **`AtEntry m`** — `project (m 0) = ⟨0,0,0,1,0⟩`. Route (b)'s entry-state file; the
   checker confirms it for the movie (t = 0 reads `$57 = $705 = $700 = 0`, `$33 = 1`,
   `$45 = 0`).
3. **The `bv_decide` axioms** in `Room4WaterStep.lean` (§5).
4. **Widen the off-path run**: `--fuzz N` now exists (§4.1) and is exact for `N = 40`;
   raising `N` to 696 costs ≈ 30 min of emulator time and would cover every state the movie
   visits. The residual is Start/Select, which belong to `PauseRoutine`, not to `$b0e9`.

## 7. Reproduce

```bash
cd C:/Users/User/Documents/Repository/nes-mario-lean-worktrees/8-4-room-4-scan
PYTHONUTF8=1 python tools/endgame/room4_speedlaw_check.py          # 696/696
lake env lean NesMario/Endgame/Room4SpeedLaw.lean                   # green, no sorry
```
