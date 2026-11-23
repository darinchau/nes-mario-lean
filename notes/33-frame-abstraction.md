# 33 — Frame-level state abstraction and the lag-frame predicate

**Status: in progress (T1).** Goals: (a) identify the minimal machine state at a frame boundary
that determines the future, (b) define `abs : Nes → GameState` + `concretize : GameState → Nes`
and show `step` commutes with them (diff-tested), (c) give a precise lag-frame predicate and
verify it against an independent emulator.

Code: `NesMario/Frame.lean` (`GameState`, `abs`, `concretize`, `stepState`, `isLag`,
`abs_concretize`), `tools/Frame.lean` (`frametool frames`, `frametool abscheck`),
`tools/frame_{util,analyze,lag,abscheck}.py`.

## 1. What a frame boundary is

`Nes.step` runs instructions until the PPU reaches dot `(dy,dx) = (241,1)` — the first dot of the
vblank line, where cynes sets `_frame_ready` (`NesMario/Ppu.lean`, `Ppu.tick`, branch
`x == 1 && y == 241`). The frame boundary is therefore always *between instructions*, with
`(dx,dy) ∈ {(1,241),(2,241),(3,241)}` and `dx = 4` on an odd-frame skip (see §4), `vblank = true`,
`preventVbl = false`, `frameReady = false`.

`frameReady` is not state: it is *defined* by `(dx,dy)`, and `Frame.lean` sets it from
`(dx,dy)` in `concretize` (`frameReady := (dx == 1 && dy == 241)`).

## 2. Why lag frames happen (disassembly)

Per-frame mechanism, from `.cache/smb.asm` / `decompiled.html` (all addresses verified by reading the
listing, not from memory):

| address | code | meaning |
|---|---|---|
| `$8082`-`$808c` | `lda Mirror_PPU_CTRL_REG1; and #%01111111; sta Mirror_PPU_CTRL_REG1; and #%01111110; sta PPUCTRL` | handler entry: **NMI disabled in `$2000`** for the whole handler body |
| `$80a6` | `ldx PPUSTATUS` | clear vblank flag / address latch |
| `$80ab`, `$80b3` | `jsr InitScroll`, `sta OAMDMA` | reset scroll, sprite DMA |
| `$80e7`, `$80ea` | `jsr ReadJoypads`, `jsr PauseRoutine` | input |
| `$8119` | `inc FrameCounter` (`$09`) | frame counter — **skipped while paused** (`$80f4 bcs PauseSkip` → `$811b`) |
| `$8138`-`$8142` | `lda Sprite0HitDetectFlag; beq SkipSprite0`; `Sprite0Clr lda PPUSTATUS; and #$40; bne` | sprite-0 wait 1: wait for the flag to *clear* (i.e. vblank to end) |
| `$8150`-`$8155` | `Sprite0Hit lda PPUSTATUS; and #$40; beq` | sprite-0 wait 2: wait for the **sprite-0 hit dot** in the visible area |
| `$8157` | `HBlankDelay dey/bne` (20 iterations) | delay into horizontal blank |
| `$8175` | `jsr OperModeExecutionTree` | the only game logic; once per handler body |
| `$8178` | `lda PPUSTATUS` | clear the vblank flag (this is what makes the later `$2000` write safe) |
| `$817c`-`$817e` | `pla; ora #%10000000; sta PPUCTRL` | handler exit: **NMI re-enabled** |
| `$8181` | `rti` | back to the main loop, which parks in `EndlessLoop` (`$8057`) |

Emulator-side latches (`NesMario/`): `Cpu.poll` (`NesMario/Cpu.lean:19-20`) computes
`nmiShould := nmiShould || (!nmiEdge && nmiLine)`, then `nmiDelay := old nmiShould`, `nmiEdge := nmiLine`;
`Cpu.tick` ends with `if nmiDelay then interrupt` (`Cpu.lean:384`), and `interrupt` vectors through
`$FFFA` when `nmiShould` is set else `$FFFE` (`Cpu.lean:351`).  The PPU raises the line at dot
(x=1, y=241), `nmiLine := nmiLine || nmiEnable` (`Ppu.lean:244`) — note it only rises if `$2000`
bit 7 is set **at that dot** — and drops it at (x=1, y=261) (`Ppu.lean:233`).

So NMI is armed only for the tail of each frame: from `$817e` to the next `$8087`.  Three things can
happen, and they are the whole story of lag in SMB:

1. **Normal frame** — the handler is still running at dot (227,240) when vblank would end, so by the
time `$8168`-`$817e` re-arms the NMI the vblank flag is already clear; `nmiLine` does not rise, and
the next dispatch waits for the next frame's dot (1,241).  One handler body, one `inc $09`, one
`jsr OperModeExecutionTree` per frame.
2. **Late NMI** — if `Sprite0HitDetectFlag` (`$0722`) is 0, the `beq SkipSprite0` at `$813b` skips
   *both* sprite-0 waits, so the handler finishes inside vblank.  The `$817e` write then loads
   `$2000` bit 7 = 1 while `vblank` is still set, `regWrite` sets `nmiLine := true`, `poll` latches
   the rising edge, and the interrupt fires at the end of that same tick: a **second handler body in
   the same frame** → `$09` advances twice, and the next frame has nothing to do (a lag frame by the
   RAM criterion).  This is the mechanism TAS authors use to shift/absorb lag.
3. **Lost vblank** — the `$813d`/`$8150` loops read `$2002` every ~9 cycles.  A read that lands
   exactly on dot (x=0, y=241) sets `preventVbl` (`Ppu.lean:265`:
   `preventVbl := preventVbl || (dy == 241 && dx == 0)`), and `Ppu.tick` then skips
   `vblank := true; nmiLine := nmiLine || nmiEnable` for that frame (`Ppu.lean:243`, `if !n.preventVbl`).
   The frame gets **no vblank and no NMI at all** — a lag frame produced by *timing*, not by
   overrunning the handler.

The game logic (`OperModeExecutionTree`, `$8175`) runs exactly once per handler body, and
`FrameCounter` `$09` is incremented once per handler body (`$8119`), so:

* `$09` did not advance during a frame ⇒ the handler body did not run during that frame (lag),
* `$09` advanced by 2 ⇒ two handler bodies ran in one frame (case 2 above).

`isLag` is therefore defined on RAM as “`FrameCounter` ($09) is unchanged”, and cross-checked against
the direct “an NMI was taken from `$8082` during this frame” flag from the step trace (§3, §6).

## 3. Instrumentation (step 1)

`frametool frames ROM PADS CSV` records, at every one of the 17,868 boundaries of the HappyLee TAS,
the CPU registers, the PPU dot, all PPU registers/latches, the NMI latch, and the frame's step trace
(`nInsn`, `nInNmi`, `nEndless`, `nmiTaken`, `nEntry`); `tools/frame_analyze.py` summarises it.

```
frametool frames super-mario.nes .cache/pads.bin .cache/frames2.csv   # 5.5 min
python tools/frame_analyze.py                                          # tables below
```

17,868 boundaries over 17,868 frames of the HappyLee TAS, 532,143,058 CPU cycles total → mean
**29,782** cycles/frame, i.e. one NTSC PPU frame (29,780.5 CPU cycles = 89,341.5 dots) plus the tick
at which the boundary predicate fires.  ~9,590 CPU instructions run per frame, 47 % of them in
`EndlessLoop`, 7 % in the handler body.

### CPU / interrupt state at the boundary

| field | distinct | values (count) |
|---|---|---|
| `pc` | 12 | `$8082` **11 918** (66.7 %), `$8057` **5 927** (33.2 %), `$90d4`–`$90e1` 22 (level load: `InitByteLoop`/`InitByte`), `$800d`–`$8012` 3 (boot `VBlank2`) |
| `s` | 4 | `$fc` 11 918, `$ff` 5 930, `$f7` 19, `$fd` 1 |
| `p` | 5 | `$85` 17 845, `$84` 7, `$07` 7, `$04` 6, `$05` 3 |
| `a` | 7 | `$90` 8 031, `$91` 5 804, `$94` 2 147, `$95` 1 863, `$00`, `$10`, `$b0` |
| `x` | 18 | `$05` 9 145, `$07` 2 192, `$00` 1 070, … |
| `y` | 59 | broad (`$1d` 18 %, `$00` 12 %, `$d0` 9 %) |
| `nmiLine`, `nmiEdge`, `nmiEnable` (`$2000` bit 7) | 2 | 1 in 17 845 frames, 0 in the first 23 (boot) |
| `nmiShould` | 2 | 1 in **5 927**, 0 in 11 941 — *exactly* the `pc = $8057` set |
| `nmiDelay` | 1 | always 0 |

**The expected picture does not hold exactly.**  The boundary is the tick at which the PPU reaches dot
(x=1, y=241), i.e. the tick that raises the NMI line (`Ppu.lean:244`) and sets `frameReady`.  Two
micro-states occur, in a 2:1 ratio, and `pc = $8057 ⇔ nmiShould = 1` (5 927 = 5 927):

* `pc = $8082`, `s = $fc`, `nmiShould = 0` (66.7 %) — the interrupt was **already taken** in the
  boundary tick: `poll` latched the edge, the dispatch fired at the end of the tick, and the
  interrupt sequence (7 cycles, 3 pushes) has started, so `p`/`s` are already written and `s` is
  `$fc`.  The handler *body* runs in the **next** frame.
* `pc = $8057`, `s = $ff`, `nmiShould = 1` (33.2 %) — the interrupt is **pending**: the line rose
  during the boundary tick, `poll` latched `nmiShould`, and the dispatch happens on the next tick
  (the first tick of the next frame).

Both are “one handler body per frame”, observed on either side of the dispatch.  Neither is
“mid-handler body”: `pc` never lands between `$8083` and `$817b` at a boundary in this movie.  The
25 remaining frames are those whose boundary falls in code that does not wait for vblank — the
level-initialisation RAM-clearing loop (`$90d4`–`$90e1`, 22 frames, exactly the level transitions)
and the boot vblank wait (`$800d`–`$8012`, 3 frames).

So the CPU is indeed spinning in `EndlessLoop` (`$8057`) or has just entered the handler at the
boundary, but the *interrupt pipeline* (`pc`, `s`, `p`, `nmiShould`, `nmiEdge`) is **not** constant:
it has to be part of the abstract state (§4), and G4 confirms that each of those fields is needed.

### PPU state at the boundary

Constant over all 17,868 boundaries (18 fields): `dy = 241`, `preventVbl = 0`, `w = 0`,
`rdDelay = 0`, `wrDelay = 0`, `oamPtr = 0`, `dmaPending = 0`, `fgDp = 0`, `fgCount = 0`,
`evalStep = 0`, `sh1 = 0`, `sh2 = 0`, `gray = 0`, `emph = 0`, `fgTable = 0`, `fgLarge = 0`,
`bgTable = 1`, `nmiDelay = 0`.

Few-valued: `dx` **17 distinct, in [1, 30]** (peaks: 26 → 14.6 %, 2 → 14.5 %, 29 → 14.4 % — the
boundary dot is determined by where the last instruction of the frame ends), `dv` 3, `fineX` 8,
`dc0` 3, `dc1` 3, `dc2` 4, `decay` 7, `bd0` 3, `bs0` 3, `openBus` 12, `t` 65, `v` 69.
Two-valued: `vblank` (1 except 2 frames), `zeroHit` (1 in 16 315, **0 in 1 553** — it is *not*
cleared at the frame boundary), `overflow` (1 in 240), `oddLatch` (8 934/8 934 — the odd-frame skip),
`rend`/`rendDelayed`/`bgOn`/`fgOn` (1 in 17 420, 0 in 448), `bgLeft`/`fgLeft` (1 in 17 836, 0 in 32),
`incMode` (4 010/13 858), `buf` (`$ff`/`$00`), `apuLatch` (9 071/8 797), `dmaPage` (`$02`/`$00`).

Note `zeroHit` is 1 at the boundary in 91 % of frames: the PPU clears it when rendering is
re-enabled, not at the frame boundary, so it survives into the next frame's state.


## 4. `GameState`

`NesMario/Frame.lean`:

```lean
structure GameState where            -- 58 fields = 53 machine-state + 5 trace counters
  ram   : ByteArray := zeros 0x800   -- 2 KiB main RAM          (the game's entire logical state)
  oam   : ByteArray := zeros 0x100   -- OAM (sprite RAM)        (read by the sprite-0 pipeline, $2003/$2004 via DMA)
  vram  : ByteArray := zeros 0x800   -- 2 KiB nametables        (rendering; also $2007 reads during the scroll split)
  pal   : ByteArray := palBoot       -- 32 B palette
  a x y : UInt8 ; s p : UInt8 ; pc : UInt16   -- CPU registers (6 fields)
  nmiLine nmiEdge nmiDelay nmiShould : Bool   -- NMI latch / dispatch pipeline
  openBus : UInt8 ; sh1 sh2 : UInt8 ; apuLatch : Bool   -- bus + joypad shift registers
  dmaPending : Bool ; dmaPage : UInt8   -- mid-frame OAM DMA ($4014)
  dx dy : UInt16                     -- PPU dot position (frame boundary: dy = 241)
  vblank zeroHit overflow preventVbl nmiEnable : Bool
  rend rendDelayed oddLatch incMode : Bool
  fgTable bgTable fgLarge gray bgLeft fgLeft bgOn fgOn : Bool
  emph w t v dv fineX wrDelay rdDelay buf decay dc0 dc1 dc2 oamPtr : ...

def abs (n : Nes) : GameState          -- field-for-field projection
@[simp] def concretize : ByteArray → GameState → Except String Nes
  -- builds a `Nes` by `Nes.ofINes rom`, then overwrites every field from the GameState.
  -- `frameReady` is *defined* as `(dx,dy) = (1,241)`, not carried.
theorem abs_concretize (rom : ByteArray) (n : Nes) : concretize rom (abs n) = .ok n

def stepState (rom : ByteArray) (g : GameState) (pad1 pad2 : UInt8) : Except String GameState :=
  (concretize rom g).map fun n => abs (step n pad1 pad2)   -- one frame of the game

def isLag (g g' : GameState) : Bool := g'.ram.get! 0x09 == g.ram.get! 0x09
```

`abs`/`concretize` are inverses on states that `concretize` can produce
(`abs_concretize`, proved by `split`/`simp`, no `sorry`). Every field of `Nes` that `abs` does
*not* carry is either derived (`frameReady`), immutable (`rom`, `prg`), a pure counter that cannot
influence the future (`cycles`, `totalCycles` — used only for bookkeeping and by code we never
reach), or the dead `fault` message field.

Design rationale (fewest fields that still give an *exact* frame-level model): the fields are
grouped by the failure they were introduced to fix — (i) the CPU/console are needed *exactly as the
emulator has them at a boundary* (`pc`, `s`, `p`, `nmiShould`, `nmiEdge`) because the boundary can
fall on either side of the vblank interrupt; (ii) PPU dot phase (`dx`, `dy`) because cycles are not
frame-quantized; (iii) everything the CPU can read back through the bus (OAM via `$2004`, VRAM via
`$2007`, palette, `zeroHit`/`overflow`/`vblank` latches, joypad shift registers); (iv) the
rendering pipeline shift registers, which only matter through `zeroHit` (G4 below shows which of
these actually matter).

## 5. G1 build

```
lake build && lake build frametool     # zero errors, zero sorry
```

## 6. G2 lag agreement

```
python tools/frame_lag.py            # frames.csv x cynes RAM cache
```

Output (17,868 frames):

```
frames                : 17868
Lean  lag frames ($09): 5
cynes lag frames ($09): 5
AGREEMENT Lean vs cynes: PASS
lag frame list (Lean, $09): [1, 2, 3, 4, 7]
lag frame list (cynes, $09): [1, 2, 3, 4, 7]
$09 delta histogram (frame k vs k-1): {-255: 60, -249: 1, -242: 2, -225: 2, -180: 1,
  -179: 1, -166: 1, -108: 1, -101: 1, -94: 1, -90: 1, -57: 2, -52: 1, -38: 1, -35: 1,
  -1: 1, 0: 5, 1: 17784}
```

**G2: PASS** — 5 lag frames, identical lists, all 17,868 frames agree.  The two lists come from two
independent replays (Lean `Nes.step` and cynes `nes.step()` through `tools/replay.py:boot`), each
reduced to its own `$09`-delta computation.

Caveats worth stating:

* *All five lag frames are in the power-on window* (frames 1–4 are the reset/init code with NMI
  disabled, frame 7 has the handler entered in the last ~5 instructions of the frame).  The
  HappyLee TAS has **no lag frame during gameplay** — the sprite-0 wait never overruns in this
  movie.  So the lag predicate matters for *robustness* of the model and for search over
  alternative inputs, not for replaying this TAS.
* `$09` is not a pure counter: 60 frames show `Δ = −255` (the byte wraps 255→0, every 256 frames),
  and the init code writes `$09` (frames 2, 3, 4, 6, 7 show Δ = −249…−35).  Hence the predicate must
  be `$09[k] == $09[k−1]` (wrap-safe), not `$09` “advanced by exactly 1”.  There is **no** frame
  with Δ = 2, i.e. the late-NMI double-increment mechanism of §2.2 never fires in this TAS.
* `inc FrameCounter` (`$8119`) is *not* unconditional in the code: the `bcs PauseSkip` at `$80F4`
  jumps over it when `GamePauseStatus` bit 0 is set, so a paused frame also has `Δ$09 = 0`.  The
  HappyLee TAS never pauses, but a search that presses Start must treat paused frames as “lag” by
  this definition (the game logic does not step, which is the property we actually want).

The mechanistic cross-check (does the handler *body* actually run in each frame?) uses the
`nInNmi`/`nEntry` columns of the second instrumentation run, which count handler-body instructions and
`pc → $8082` transitions in the step trace:

```
python tools/frame_lag.py .cache/frames2.csv
...
AGREEMENT Lean (nInNmi == 0) vs cynes lag: differs at [0, 6, 7]
```



From `.cache/frames2.csv` (the second instrumentation run, which adds a per-tick NMI-dispatch counter
`nEntry` = “a tick ended with `pc = $8082`”, and `nInNmi` = handler-body instructions per frame):

| frame statistic | value |
|---|---|
| `nInNmi == 0` (handler body did not run) | **exactly frames 0, 1, 2, 3, 4, 6** |
| `$09` lag frames | 1, 2, 3, 4, 7 |
| `nInNmi` on the lag frames `(k, nInNmi, nInsn)` | (1,0,8508) (2,0,8509) (3,0,10144) (4,0,10118) **(7, 5, 10271)** |
| `nEntry` distribution | 0 × 3971, 1 × 9950, 2 × 3947 (total 17,844 dispatches ≈ 1/frame) |
| median `nInNmi` | 760 instructions per frame |

Reading: frames 1–4 are the reset/init frames in which the NMI is masked (`sei`, and the handler's own
`sta PPUCTRL` write with bit 7 = 0) so the handler body never runs — those are genuine lag frames by
the mechanism, not artefacts. Frame 7's handler is entered with only ~5 instructions left in the
frame (its `inc FrameCounter` at `$8119` executes in frame 8), which is why `$09` stalls there.
Frames 0 and 6 are the two false negatives of the RAM criterion: no handler runs, but the init code
*writes* `$09` (frame 6: 1 → 0), so the byte “advances”. Conversely `nEntry` is not 1-per-frame: the
dispatch is fused with the previous instruction's tick (`CPU::tick` ends with
`if nmiDelay then interrupt`, and `poll` latches `nmiDelay` from `nmiShould`), so a dispatch that
happens at the very end of a frame is attributed to that frame while the handler body — and the
`inc FrameCounter` — lands in the next one. Hence ≈ 1 dispatch per frame in aggregate but a 0/1/2
distribution per frame.

## 7. G3 abstraction soundness

```
python tools/frame_abscheck.py select          # writes .cache/samples.txt  (deterministic)
python tools/frame_abscheck.py run --horizon=30 --seqs=6 --shards=20 --samples=.cache/samples.txt \
    --out=.cache/ga.csv
python tools/frame_abscheck.py report .cache/ga.csv
```

**Sample set (`.cache/samples.txt`, 341 boundaries, deterministic seed 20241124):** 150 evenly spaced
(`k * (n-40) / 151`), *all 5* lag frames plus `k±1, k+2`, every game-state change point ±1
(72 tagged; a change point is any frame where `OperMode/OperMode_Task/AreaPointer/AreaData` or the
player's world/level position changes) and 20 uniformly random ones.  This includes the level
transitions, the pipe entries and the flagpole sequence of the movie.

**Method.** For each boundary `k`: `ref := s_k` (the true Lean state after the TAS prefix), `cand :=
concretize (abs s_k)`; then for `j = 0..29` both are stepped with the *same* input byte
(`j = 0`: the TAS byte `pads[k]`; `j > 0`: pseudo-random, `RandomGen` seeded from `(k, seq)`), and RAM
is compared after every frame (2048 bytes, all of them, not just the game's hot fields).  The
comparison also fails on `FAULTREF`/`FAULTCAND`/`FAULTBOTH` — i.e. if the reconstructed machine
reaches an unmodelled opcode (or the reference does) the run counts as a failure, not as “no
difference”.


**G3: PASS.**  The completed run (`.cache/ga.csv`, 20 shards, `lake build` at 530a7fe plus the
`tools/Frame.lean` of this branch — the exe root is `tools.Frame`, not `Tools.Frame`, because the
repository already has a tracked lowercase `tools/` directory and the Windows checkout is
case-insensitive, so a separate `Tools/` cannot exist; the Lean module path matches the committed
path exactly, which is what Lake needs on a case-sensitive filesystem):

```
samples: 341   variants: 1   sequences: 6
## G3 (no ablation): 2046/2046 runs identical
  -> G3 PASS
```

| quantity | value |
|---|---|
| frame boundaries tested | 341 (264 evenly-spaced/random, 72 transition-adjacent, 5 lag — every lag frame in the movie) |
| input sequences per boundary | 6 (1 TAS, 5 pseudo-random) |
| horizon | 30 frames |
| runs | 2,046 |
| frame-steps compared | 61,380 |
| RAM bytes compared | 2,048 per frame-step (125 M byte comparisons) |
| run statuses | `OK` × 2046 — no `DIFF`, no `FAULTREF`/`FAULTCAND`, no `ERR` |
| agreement | **100 %** |

The random sequences are not “more of the same”: they include frames where the player walks into
pits, dies, triggers the death/`OperMode` reset, and where the level scrolls backwards.  Because
*no* field had to be added after the first smoke tests (see §8), the `GameState` of §4 is exactly
the field list that was used for this run.

## 8. G4 negative control / minimality

The negative control is built into `frametool abscheck`: `--ablate=NAME` replaces one field of the
*reconstructed* machine by a fixed canonical value (e.g. `pc := $8057`, `oam := 0`, `dx := 1`),
which is exactly “the abstract state does not carry this field”.  Each variant is run over the same
sample set and sequences as G3; a field is *needed* if some run then diverges.

```
python tools/frame_abscheck.py run --horizon=30 --seqs=6 --shards=22 \
    --samples=.cache/samples_g4.txt --out=.cache/ab.csv \
    --ablate=oam,vram,pal,a,x,y,s,p,pc,nmiLine,nmiEdge,nmiShould,openBus,apuLatch,dmaPage,dx,\
             vblank,zeroHit,overflow,nmiEnable,rend,rendDelayed,oddLatch,incMode,bgTable,bgLeft,\
             fgLeft,bgOn,fgOn,t,v,dv,fineX,buf,decay,dc0,dc1,dc2
python tools/frame_abscheck.py report .cache/ab.csv
```

The sweep uses `.cache/samples_g4.txt` — 49 boundaries concentrated on the interesting cases (all 5
lag frames, the boot/init window, every `OperMode`/area change, the pipe entries and the flagpole),
because that is where a dropped field can plausibly matter; the 341-boundary set would cost ~7×
more for the same answer.


**G4: PASS.**  290/290 baseline runs in this sweep were also identical (the other 4 of the 49×6 were
lost to an interleaved-write glitch on one shard file — see the note in §10 — and are reported as
*missing*, not as passes).  Dropping a single field, 30 frames, 6 sequences, 49 boundaries:

| field dropped | failing runs | first counterexample |
|---|---|---|
| `s` | 284/290 | sample 1 seq 0: DIFF at +2 addr `$01fc` ref=0 cand=45 |
| `pc` | 216/290 | sample 1 seq 0: DIFF at +2 addr `$0007` ref=1 cand=0 |
| `nmiEdge` | 162/290 | sample 5 seq 0: DIFF at +0 addr `$01f5` ref=0 cand=211 |
| `nmiShould` | 74/290 | sample 200 seq 0: DIFF at +0 addr `$0002` ref=193 cand=196 |
| `p` | 74/290 | sample 200 seq 0: DIFF at +0 addr `$01fd` ref=165 cand=36 |
| `x` | 36/290 | sample 4 seq 0: DIFF at +0 addr `$0007` ref=0 cand=1 |
| `y` | 24/290 | sample 6 seq 0: DIFF at +0 addr `$0007` ref=2 cand=1 |
| `nmiEnable` | 24/290 | sample 1 seq 0: DIFF at +2 addr `$0001` ref=0 cand=3 |
| `dx` | 12/290 | sample 1 seq 0: DIFF at +1 addr `$0007` ref=0 cand=1 |
| `vblank` | 12/290 | sample 1 seq 0: DIFF at +0 addr `$0007` ref=0 cand=1 |
| `a` | 0/290 | — |
| `nmiLine`, `zeroHit`, `overflow`, `rend`, `rendDelayed`, `incMode` | 0/290 | — |
| `oam`, `vram`, `pal` | 0/290 | — |
| `bgLeft`, `fgLeft`, `bgOn`, `fgOn`, `bgTable`, `fineX`, `t`, `v`, `dv`, `buf`, `decay`, `dc0`, `dc1`, `dc2` | 0/289–290 | — |

Full list of the 28 fields that no single ablation broke: `a`, `apuLatch`, `bgLeft`, `bgOn`, `bgTable`,
`buf`, `dc0`, `dc1`, `dc2`, `decay`, `dmaPage`, `dv`, `fgLeft`, `fgOn`, `fineX`, `incMode`, `nmiLine`,
`oam`, `oddLatch`, `openBus`, `overflow`, `pal`, `rend`, `rendDelayed`, `t`, `v`, `vram`, `zeroHit`
(plus 13 whose ablation is the identity map — see below: `dmaPending`, `dy`, `emph`, `fgLarge`,
`fgTable`, `gray`, `nmiDelay`, `preventVbl`, `rdDelay`, `sh1`, `sh2`, `w`, `wrDelay`).

The ten fields that are **demonstrably necessary** form the minimal set:

```
GameState = RAM (2 KiB)  +  { pc, s, p, x, y, dx, vblank, nmiEdge, nmiShould, nmiEnable }
          = 2048 + 12 bytes (2+1+1+1+1+2+1+1+1+1)
```

Readings of the counterexamples (each says *why* the field is live):

* `s`, `pc` — the boundary sits on one side or the other of the vblank dispatch: in 66.7 % of frames
  the interrupt was *already taken* (`pc = $8082`, `s = $fc`, pushes done, handler prologue not yet
  run), in 33.2 % it is *pending* (`pc = $8057`, `s = $ff`, `nmiShould = 1`).  Canonicalising `pc` to
  `$8057` leaves a machine that does not enter the handler in this frame while the real one does /
  did — the dispatch is shifted by a frame, and the frame's first handler writes land one frame late;
  canonicalising `s` alone keeps `pc = $8082` but breaks the pushed interrupt frame, so the handler's
  `rti` (`$8181`) pops from the wrong stack slot — the very first diverging byte is `$01fc` (a pushed
  byte of the interrupt frame), at +2 frames in the shallowest case and at +0 in most.
* `x`, `y`, `a`, `p` — the CPU register file that the boundary carries into the handler body (or into
  the pending dispatch, where `p` is what gets pushed).  `a` is dead at the boundary (the prologue
  reloads it from `Mirror_PPU_CTRL_REG1` and `PPUSTATUS`), so ablating it never diverges — 0/290.
  `p` shows up first at `$01fd` (the pushed flags byte, ref=165 cand=36) and `x`/`y` at page-zero
  counters that the first handler instructions write.
* `nmiEdge` — ablating it removes the pending “rising edge seen, dispatch on the next tick” flag, so
  the reconstructed machine either dispatches an extra time or misses the dispatch by one frame.
* `nmiShould` — “an NMI is latched and must be dispatched”.  It is exactly the 5 927 boundary frames
  that sit at `pc = $8057`; ablating it to `false` loses that pending dispatch, so those frames run
  the handler body one frame later than the real machine.
* `nmiEnable` — `$2000` bit 7 mirror: ablating it changes when `nmiShould` latches after the
  handler's own `sta $2000` (`$817e`), i.e. whether the *late* NMI case of §2.2 happens at all.
* `vblank` — the latch is 1 at the boundary in 17 866 of 17 868 frames; ablating it makes the
  candidate take one extra dispatch (`$2002` never reports vblank) and shift the handler body by a
  frame.
* `dx` — the dot phase.  The frame boundary is defined by `dx == 241 ∧ dy == 1`, but the *first tick*
  of the next frame starts from the actual `dx`/`dy` and the pre-tick `dy := frameY` rewrite; starting
  from a different dot changes whether the pending NMI tick of `CPU::tick` fires before or after the
  PPU reaches the next boundary, i.e. shifts the dispatch.

**What “not needed” means here, precisely.**  For 13 of the 52 tracked fields the canonical value used
by the ablation equals their value at *every one of the 17,868 boundaries*, so the ablation is the
identity map and the sweep can neither pass nor fail it: `dmaPending`, `dy`, `emph`, `fgLarge`,
`fgTable`, `gray`, `nmiDelay`, `preventVbl`, `rdDelay`, `sh1`, `sh2`, `w`, `wrDelay` (verified by
checking each column of `.cache/frames2.csv` against `ablate1`'s constant).  Those fields are not
“proven irrelevant”, they are *constant* on this trajectory.  Keeping them in `GameState` is
unnecessary **if** the target is only TAS-reachable states — and that is exactly the claim made above:
`RAM + 10 fields` suffices for the states this movie visits.  For arbitrary reachable states they
should stay.  (The other 39 fields do change at boundaries, so their ablations are real tests.)

### The combined drop (all 42 fields at once)

The strongest form of the negative control: canonicalise *every* field that G3 found unnecessary,
simultaneously, in one candidate, and run it on **all 341** boundaries × 6 sequences × 30 frames.

```
python tools/frame_abscheck.py run --horizon=30 --seqs=6 --shards=26 \
    --samples=.cache/samples.txt --out=.cache/drop.csv \
    --ablate="drop:oam,vram,pal,a,nmiLine,nmiDelay,openBus,sh1,sh2,apuLatch,dmaPending,dmaPage,dy,zeroHit,overflow,preventVbl,rend,rendDelayed,oddLatch,incMode,fgTable,bgTable,fgLarge,gray,bgLeft,fgLeft,bgOn,fgOn,emph,w,t,v,dv,fineX,wrDelay,rdDelay,buf,decay,dc0,dc1,dc2,oamPtr"
# 26 shards on 8 cores; every shard first replays the full 17,868-frame TAS (~6-13 min),
# then checks its slice: "17868 frames replayed ... roundtrip mismatches 0" in all 26 shard logs.
python tools/frame_abscheck.py report .cache/drop.csv
```

```
samples: 341   variants: 2   sequences: 6
## G3 (no ablation): 2046/2046 runs identical -> G3 PASS
## combined drop:    0/2046 failures   (4092/4092 rows OK)
```
**Result: dropping all 42 non-kept fields *simultaneously* does not change a single RAM byte in
2046/2046 runs** — so, w.r.t. the RAM criterion, the sufficient state really is

```
RAM (2 KiB) + { pc, s, p, x, y, dx, vblank, nmiEdge, nmiShould, nmiEnable }      (2 KiB + 12 B)
```

and the other 42 fields of `GameState` are *redundant information*: the machine re-derives them from
RAM inside the next handler body.  Three reasons, all visible in the disassembly:

* **OAM** is re-uploaded every handler body by `sta OAMDMA` (`$80b3`) from the sprite page
  `$0200-$02FF` in RAM, so the 256 bytes at the boundary are overwritten before the game ever reads
  `$2004`.  (`oam := zeros` still leaves sprite 0 at (0,0), which still produces a sprite-0 hit, so
  even the wait loops at `$8138`-`$8155` terminate.)
* **PPU ctrl/mask/scroll/address** (`nmiEnable` excepted) are rewritten from the page-zero mirror
  bytes by the handler prologue `$8082`-`$80b3`, so their boundary values only affect the *rendering*
  of the last few dots of the frame, not anything the CPU can read back into RAM.
* **`zeroHit`, `overflow`, `rend`, `oddLatch`, `incMode`, `bgTable`, …** are latch/pipeline bits whose
  only CPU-visible effect is `$2002` bit polls in the handler; canonicalising `zeroHit := false`
  makes the first wait (`$813d`) a no-op and the second (`$8150`) still terminates when the PPU sets
  the flag, so the handler body still runs, a few cycles earlier.

Note also that several canonical values coincide with the majority boundary value
(`vblank := true` 99.99 %, `rend := true` 97.5 %, `nmiLine := false` boot-only, `dx := 241`…), which
makes those ablations near-identity; that does not weaken the *positive* result for the ten kept
fields, whose ablation all fail loudly (§8 table).  **G4b: PASS (sensitivity).**

Caveat, stated plainly: **RAM-identical is not machine-identical.**  A `concretize` that carries only
those 10 fields would produce a machine whose *RAM* history agrees with the real one for 30 frames on
every sampled boundary, but whose PPU/timing internals can differ (dot phase within the handler, the
sprite-0 wait duration, when exactly the next NMI lands).  Since lag — and therefore the game's own
future *inputs* — depends on exactly those timings (§2), the 58-field `GameState` of §4 is the right
object to carry into search/proof work, and the 10-field version is the right object for a *proof
statement* of the form “RAM(t+30) is determined by RAM(t) + 12 bytes”.  Turning that observation into
a Lean theorem (rather than an empirical sweep) is the natural next step (§9).


## 9. Open questions

1. **Is the reduction beyond `RAM + 10` possible?**  2 KiB of RAM is still the whole state, and the
game only reads a fraction of it.  A tile/pixel-level abstraction (`Player_X_Position` quantised to
sub-pixels, object slots `$06..$0F` compacted, name tables reduced to collision-relevant tiles) would
be the next step, but it must be *justified by* a Lean theorem about which addresses the engine
actually reads — `decompiled.html` gives the labels for that (e.g. `Player_X_Position`,
`BlockBuffer_*`, `AreaData`).  G3's harness generalises directly: any `reduce : Nes → S` with a
matching `lift : S → Nes` can be tested the same way.
2. **`oam`/`vram`/`pal` were not needed in 30 frames — but 30 frames is not “forever”.**  The
vertical-scroll split of §2.3 reads `$2007` mid-frame, and `$2002` sprite-0 is needed for the timing
lock; our horizon never produced a divergence, but the horizon in which they *could* matter is the
one where a mid-frame scroll/`$2007` read happens (the vertically scrolling underground areas and
the castle intermission of the movie).  A longer horizon (60–120 frames) at those samples is the
cheap next check.
3. **Two boot frames are misclassified by the `$09` criterion** (frames 0 and 6; §6).  A
non-RAM-observable definition (`nInNmi > 0`, which is available from the trace but not from RAM) is
strictly better for the boot window; if a lag predicate is needed only for gameplay, `$09` is fine.
4. **Can a lag frame be *created*?**  The mechanism of §2.1 says yes, and it is a 5-instruction
window: the handler clears the vblank flag by reading `$2002` at `$8186`, and only reaches the
re-enable `sta $2000` at `$817C` if the rest of the frame's work — including the sprite writes and
the OAM DMA — finished before dot 227 of line 240.  Whether that happens depends on how much game
logic ran in the frame, which depends on the *inputs*.  A search over inputs that pushes the frame's
work later (more sprites moved, `$2007` writes still in flight, an extra PPU read) should be able to
create `nmiShould ∧ ¬vblank` at `$2002`.  That is the natural next whitebox target: it changes `$09`
and therefore the in-level timer, which is exactly what the 4:54.032 objective measures.
5. **Faults.**  None of the 2,046 G3 runs nor the 290 G4 runs reached `Nes.fault` — the unmodelled
opcodes (`fault`) and the unmodelled bus reads never fired on TAS-reachable states with random
inputs 30 frames deep.  That is evidence the model is *behaviourally* adequate along this
neighbourhood, not a proof; a longer random walk (and inputs chosen adversarially to reach
`$4xxx`/undocumented opcodes, e.g. via the ACE TAS) is the right stress test before trusting the
model for `∀ input` claims.
