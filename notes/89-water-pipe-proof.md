# 89 — Water room: from a live pipe-bottom read to a 696-frame bound

**Scope.** Fixed 8-4 water-room entry, first movement frame 16719 to the ordinary side-pipe trigger. Not power-on route optimality. This supersedes the threshold inference in note 85, not its timing measurements.

**Where the pipe actually is.** `Bounds.decodeArea 2` reads the embedded `$aec0` stream. Its only small object 9 is `45 09` on page 4: column 4, row 5. `$96a5` selects `WaterPipe $986f`, which stores `$6b` at this row and `$6c` one row down. `water_pipe_layout` checks the decoded list of water-pipe bottoms is `[(68,6)]`. World column **68**, not 67, starts at pixel 1088. The `$dddc` test of the low X nibble controls the timer write, not eligibility to enter; it is not the position threshold. The side probes use offsets 3–6 of three adder sets (`$dd5e..$dd99`); even the longest reaches only 13 px. Consequently contact with that column needs Mario's integer X ≥ 1075 (`x24 ≥ 275200`), regardless of height, fraction, or which side probe hit. This is a necessary condition, not a promise of entry at exactly X=1075.

**Time argument in `NesMario/Endgame/WaterRoom.lean`.** `Run` quantifies over every finite direction sequence of the `L4DP.step` abstraction. `ramp_bound` proves the existing dynamic program covers each such run: keeping only the best score for the same four-byte state cannot decrease the available bound on a successor's score. The computed 30-frame maximum 341 therefore applies to arbitrary model runs. `envelope` combines it with the 24-unit per-step cap and also handles times shorter than the ramp. From `x24=14336`, by frame 695 the upper bound is `14336 + 16*(341 + 665*24) = 275152`. That is **48 units of 1/256 px (3 subpixel units of 1/16 px, i.e. 3/16 px) short**. Contact requires at least 16304 travel units, not the TAS's full 16325. `frames_to_pipe` composes these inequalities. The replay first enters at 696, `x24=275536`.

**From the world cell to the live read.** `probe_address` connects the actual `Bounds.metatile` address calculation to a world column and row in the rolling buffer. `frames_to_live_bottom` applies to **either** qualifying byte (`$1f` or `$6c`), with explicit hypotheses: a position-dominating abstract run, an in-range side-probe row, retention of the probed column, and correct pipe-bottom provenance in the retained window. It does not assume a particular approach height or that the player follows the movie's pads.

**Do not include the current write slot in the retained window.** If `cursor` is the world column being drawn, use `cursor-32 < col < cursor` (equivalently `col < cursor ∧ cursor < col + 32` over naturals). The current slot can already hold the incoming column before the cursor increments. On states before frames **17263–17265**, erroneously including column **36** reports a second `$6c`: it is actually the newly drawn column **68** in the same physical slot. The two player probe columns were 12–21 columns behind the cursor throughout this movie segment. `stable_slot_unique` checks the strict-window modular arithmetic; it doesn't assert Mario remains in that window on other paths.

**Gates.** `lake build` (207 jobs); `python tools/endgame/water_pipe_gate.py` (the full `tools/difftest.py` post-step RAM dump). 697 snapshots, 271427 stable cells, zero classification mismatches; all 696 displacements match `16*$57` on the movie. The dump is at frame boundaries, not at instruction-level collision checks. `#print axioms` on `frames_to_live_bottom` reports only `propext, Classical.choice, Quot.sound`; no native decision or custom axiom.

**Subpixel phase is not the missing 3/16 px.** `$0400` slot 0 is the player's horizontal accumulator, and the ROM shows both of its writers: `ImposeFriction $b5e2` adds `FrictionAdderLow`, `MoveObjectHorizontally $bf32` adds `($57 & 0x0f) << 4`, and each carry is added into `Player_X_Position` at `$bf3e`. X is exactly `start + 16·Σ$57` with the residue live in the accumulator. All 256 phases are reachable by ordinary braking or turning, but `L4DP.St` already carries `f : Nat` over `0..255` and `ramp_bound` maximises over every phase trajectory, so no phase choice recovers the shortfall. Closing it needs a displacement source outside accumulator integration.

**The VRAM-buffer overflow is a read, not a write.** `WriteBufferToScreen $8e92` issues only `lda ($00),y` and `sta PPUDATA`, and `$8ec1..$8ecb` advances the pointer with a proper carry, so the walk can run past `$0300..$03ff` and read the live accumulator into VRAM, but never stores there. The store side is the appenders, `sta VRAM_Buffer1,x` at `$8f28` and siblings (`$0301,x`, which does carry across the page into `$0400` at `x = $ff`). Hitting the player's subpixel therefore needs 255 bytes queued in one frame; note 49 measured a maximum of 67 on the route and 44 in gameplay, and 8227 hill-climb evaluations found nothing. The primitive is real but roughly four times the required queue length away.

**No double horizontal integration.** `MovePlayerHorizontally $bf09` has exactly two call sites, `$b366` (`OnGroundStateSub`) and `$b3b3` (`JSMove`), both inside mutually exclusive arms of the `JumpEngine` dispatch on `Player_State` at `$b34e`, and both abort when `JumpspringAnimCtrl` is non-zero. The other `MoveObjectHorizontally` callers move a fireball (`$b6d0`), a hammer (`$baeb`) or block-buffer objects (`$be83`, `$be8e`), never slot 0. The single-integration-per-frame premise behind `L4DP.step` therefore holds structurally, not just on the movie.

**What to prove next.** On ordinary room-4 machine executions, connect the parser's writes/scroll and probe guards to the window, row and provenance hypotheses **at the collision instruction**. Separately, show actual displacement up to that instruction is bounded by some abstract run from this entry state (including collision pushes or other non-speed displacement). One-frame comparisons on the movie are not a simulation proof. A room-wide result allowing other exit mechanisms must also justify reducing successful exits to this side-pipe event. Until those bridges exist, 696 is a proved conditional lower bound with a concrete witness, not an unconditional cartridge theorem.

## Correction (after reading smb1explained "VRAM buffer corruption")

The paragraph above about the overflow being "a read, not a write" is **wrong about the route to `$0400`**: it only
considered the buffer-1 appenders (`$0301,x`, needs 255 bytes). The article's mechanism is the *buffer-2 offset* path:

1. Buffer 1 overflows (>= 64 bytes queued) so the 64th byte lands on `VRAM_Buffer2_Offset $0340`.
2. The next column sweep (`RenderAreaGraphics $88ae` / `RenderAttributeTables $896a`, 8-bit `ldy $0340`) writes
   `$0341+b .. $0341+b+143`, so it touches `$0400` iff **b >= 48** (up to `$0440`, 8-bit ceiling).
3. Forced-offset probe, frame 620 (`tools/vram/exp.py render`): b = 56/62/63/64 writes `$0400 <= 23/e0/23/01`,
   i.e. the value is whatever the column writer emits (tile/attribute bytes such as `$23,$e0,$f0,$d0,$01`).

What fixes b: byte 63 of the queued data. The route's two overflows (frames 5553, 12480) put a score digit there
(b = 2 / 7). Bytes that would be >= 48: `$3f` (palette headers; `GetPlayerColors $85f1` has no bounds check; the blink
palette `ColorRotation $89e1` refuses at offset >= 48 so cannot land there), and tile ids inside long PPU rows.

**Open, not refuted:** (a) in 8-4 room 4 buffer 1 peaks at 21, so reaching 64 needs ~43 extra queued bytes in the
same drain window (up to 12 frames while a column render is pending), at a time cost not yet priced against the
3-subtick gap; (b) `$0400` persists only within the area (cleared at `InitializeArea $8fe4`), so it has to be hit
inside room 4; (c) naive pokes of `$0400` at 17300/17413 changed nothing or froze Mario (>= `$80` stops the pipe
entry, probably side-collision with the pipe rim), so a gain is not simply "more sub-pixel".
