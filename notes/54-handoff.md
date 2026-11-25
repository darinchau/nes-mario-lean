# Handoff — state, leads, and where to resume
> **L7 line closed** (see `59-assembled-bound.md`): the travel bound `routeLowerBoundRamp84` (11,735)
> and the end-of-level rung `endLevelBound` (530) are now composed into `headline_bound = 12,265`
> (gap 5,406), with the four pipe hand-offs discharged by `Handoff.handoffFrames_ge` and the
> end-of-level `DelayToAreaEnd` refund by `EndLevel.flagTaskDelay_ge`. The leads below stay open:
> L1 (final-room acceleration), L5 (trajectory facts), B2 (level-load reload).


Written at user request (m01550) to park the project so work can continue in a separate worktree.
HEAD = `ff1c170`, working tree clean, `origin/main` up to date. Nothing here is a live instruction: it is a
ranked shortlist with the facts already gathered, so the next session does not re-derive them.

## 0. Status in one paragraph

Phase 1 (executable model) is done and proven faithful on the TAS and on fuzz: `NesMario/` has three models —
exact (cycle-accurate vs cynes), generated (5.2× faster, RAM+cycles identical), fast (frame-abstract, 10×) — with
`smbtool objective` = **17671** frames (4:54.032), control start at movie frame 195, axe at 17866. No search has
found anything faster: 30,508 route mutations, 70,890 final-room mutations, an assumption-free backward BFS of the
last 3–4 frames, and 256-pad beams over 4-2 and 8-4. The remaining work is (a) tightening the proofs that the
remaining slack does not exist, (b) the last few unmeasured segments.

## 1. Leads, ranked by expected value

### L1 — Acceleration abstraction for the final room (best lead; started, unfinished)
The final room (movie frames 17588–17866) currently has these lower bounds on the number of frames from the room
entrance `x24 = 1062912, speed 0` to the axe (`x24 ≥ 1229824`):

| assumption | frames | status |
|---|---|---|
| speed ≤ 40 | 258 | proven (`Axe.lean §3`, `finalRoom_frames_ge`) |
| speed rises ≤ 2/frame, cap 40 | 271 | proven (`Bounds/Physics.lean`, `accel_step`) |
| ROM friction adders (`$e4` while abs < 25, `$1c8` above) | 277 | **unproven envelope, Python only** |
| HappyLee TAS | 278 | measured |

So the whole remaining question for the final room is 271 → 277/278, i.e. **at most 7 frames**, and the TAS is never
more than 0.75 frame behind the 277 row on any frame (`notes/47-endgame-8-4.md` §6). If 277 is proven, the final
room is optimal up to ≤ 1 frame *without any search*; a small exhaustive search over the abstract acceleration
state then settles 277 vs 278.

Why it is the best lead: tiny state space (no collision resolution needed — see the "uninterrupted" check below),
one Lean lemma, and it converts the largest unproven slack in the endgame into a proof.

### L2 — 8-4 room 4 (B2 died at 402; WIP branch)
B2's audit, before it died: room 4 is **water**, so the correct cap is 24, not 40 — the "336 frames of slack" was
mostly a wrong cap. Corrected bound: 681 frames (or 691 with a 20-frame spin-up) against the TAS's 696, so **≤ 5
frames** remain. Open: (a) does a frame saved in room 4 carry 1:1 to the axe frame, or is it absorbed by the room
transition? B2's first test (freeze a few frames at room start) died / went to the wrong room, so it proved nothing;
(b) if ≤5 frames remain, is a beam over room 4 worth it? WIP: `tools/endgame/room4.py` (541 lines, unverified).

### L3 — 4-2 frame rule (B3 died at 402; WIP branch)
The community claim (speedrun.com thread `ftyuh`, video `4a36nWISWdE`) of a whole 4-2 frame-rule save. Our own
measurement: the TAS reaches the 8-1 warp pipe **8 frames before the rule boundary**, so a 4-2 gain of ≤ 8 frames
changes nothing and ≥ 13 frames is needed to move the boundary. That matches the user's expectation ("should already
be in the TAS"), but the forum claim is not yet disproven. WIP: `tools/route/fr42.py` (406 lines, unverified).
Next: finish the source hunt (TASVideos submission text, video description), count bumps from RAM, and state the
8-frame margin as the reason the claim cannot help unless it exceeds 13.

### L4 — Sound 4-frame BFS and the pad-sufficiency lemma (S9 died at 402; WIP branch)
The BFS `M=4` result rests on a masked key that zeroes `$06FC`, `$06FD`, `$074A`. That is unsound as stated:
`ReadJoypads` (`$8E7B`/`$8E81`, `.cache/smb.asm`) reads `JoypadBitMask $074A` **before** rewriting it, i.e. it
implements Start/Select edge detection, so bits 4–5 are live across frames. Fix: keep `$074A & 0x30` in the key and
re-run M=4; then M=5 needs a sound projection (exact-key M=5 ≈ 47M expansions ≈ 4 h with 16 jobs, checkpointed).
Also worth doing: the static dataflow check that every gameplay read of `$06FC`/`$06FD` is preceded by
`ReadJoypads`, which makes the rest of the mask sound. WIP: `tools/endgame/{bfs2,padcheck}.py` (890 lines,
unverified). Note L1 makes M≥5 search largely moot for the *final room*, but the same technique applies to other
segments.

### L5 — Finish the frame-abstraction proof (S8 died at 402; WIP branch)
`next_correct_reachable` is proven conditional on stage 1 (`step_respects_abs`). Track A is mechanical: add the 20
PPU pipeline fields to `GameState` (`NesMario/Frame.lean` `abs`/`concretize`) so only fields never read by `step`
remain dead, then close with the `junky` congruence tactic. WIP: `NesMario/Proofs/{Basic,Reach}.lean` (+269 lines,
unverified). Gate: the note-33 frametool ablations and `tools/difftest.py`.

### L6 — Formalise "no ACE" (designed, not written)
Two run hypotheses, stated separately (`notes/46` §4, sketch in `.cache/NoAce.lean`, not committed):
`EdgeOk edge n := edge n.pc (tick n).pc` (needs a disassembly-generated edge table **plus the call site** for the 18
`jsr JumpEngine` sites, plus a shadow stack for RTS/RTI/JumpEngine) and a store-bounds predicate. With those,
`OperMode = 2 ⟹ axe touched` becomes a theorem. Until then it is a script-scanned conjecture (corrected: `$DE15` is
not the only writer — `inc OperMode $82F2` and the indirect store in `InitializeMemory $90DC` also reach it).
Payoff: turns every "objective ≥ B" result from "for this route, assuming no ACE" into a statement about the ROM.
An inductive invariant is the endgame; a mod-2^8 check on **all 256 bytes** of page 7 would kill most wild stores
cheaply (`(r - init) mod 256 ∈ {0,1,2}` written as a byte-level bound), and the NMI's own
`lda #$00; sta $00-$076F` sweep bounds page 7 from above at `$076F`.

### L7 — Lower-bound rungs (S5/S2 leftovers)
`routeLowerBound` = 11735 (measured rungs) with gap 5936. Open: the 8-4 water-leg trigger (approximate), the
`hadv`/`hcover` route hypotheses, and the ~+500 frames from a per-leg ramp (partly done by `accel_step`).
Lowest priority of the leads: it improves a bound that is still 6000 frames short.

## 2. Horizontal physics facts for L1 (gathered, not yet in a note)
All from `.cache/smb.asm` (stripped `decompiled.html`). Player slot x = 0 ⇒ `SprObject_X_Speed,x = $0057`,
`SprObject_X_MoveForce,x = $0400`, `Player_X_Position,x = $0086`, `Player_PageLoc,x = $006D`.

* `X_Physics` (`$b51c`) writes four global "physics constants" and is called from `PlayerPhysicsSub` (`$b33b`) on
  every frame Mario is not growing/shrinking, plus directly from the jump/swim paths (`$b488`, `$b49d`, `$b50e`):
  - tables: `MaxLeftXSpdData $b440 = d8 e8 f0`, `MaxRightXSpdData $b443 = 28 18 10` (i.e. 40, 24, 16),
    `FrictionData $b447 = e4 98 d0` (228, 152, 208), and `$b446 = 0c` used instead when `GameEngineSubroutine = 7`
    (player entrance).
  - the index `y` into those tables and the temp `$00` (which selects the *friction* row) are set as:
    * **ground** (`Player_State = 0`) and `Left_Right_Buttons = Player_MovingDir` and (`B` held **or**
      `RunningTimer $0783 ≠ 0`) ⇒ `y = 0`, `$00 = 0` ⇒ `MaxRight = 40`, friction `$00e4`;
    * otherwise, if `RunningSpeed $0703 ≠ 0` or `Player_XSpeedAbsolute $0700 ≥ $21` ⇒ `$00` up to 2;
    * **air** with `Player_XSpeedAbsolute ≥ $19` ⇒ `y = 0` (cap 40); air below 25 ⇒ cap 24.
    * holding `B` with `L/R = MovingDir` sets `RunningTimer = $0a` (`$b559`).
  - `ImposeFriction` (`$b5cc`): `and Player_CollisionBits $0490`; if zero and speed zero ⇒ no-op. Otherwise
    `lsr a` puts the **right** bit in carry; carry set ⇒ `LeftFrict $b5de` **adds** `(hi:lo)` to speed (moves right),
    carry clear ⇒ `RghtFrict $b5fc` subtracts. Then clamp to `MaximumRightSpeed $0456` / `MaximumLeftSpeed $0450`.
  - if `PlayerFacingDir $0033 ≠ Player_MovingDir $0045`, the 16-bit friction adder is **doubled** (`$b585`: `asl`
    low, `rol` high) — so with `L+R` held, facing = 3 ≠ moving dir and the rightward adder is `$01c8`.
  - `Player_XSpeedAbsolute $0700` is set at the end of `ImposeFriction` (`$b620`) from the signed speed.
* `MovePlayerHorizontally` (`$bf09` → `MoveObjectHorizontally $bf0f`): `x += speed>>4` (arithmetic, sign-extended),
  `moveforce += (speed&15)<<4` with its carry into `x`, and `pageloc` carries the sign byte.
* `Player_MovingDir` is refreshed after the move (`$b13e`): 1 if speed > 0, 2 if < 0, unchanged if 0.
* Other writers of the player's horizontal state in a castle room: `$b01a/$b021` (screen-boundary clamp),
  `$b81f/$b833/$b839` (wall push-back, and it can push **right** when Mario walks into a left wall),
  `$d619/$d628` (entrance/warp), `$d958` (`KillPlayer`). `$de1a` (axe: speed := 0) is after the goal.

## 3. What L1 needs next (concrete)
1. Replay the TAS final room and check the "uninterrupted" hypothesis: every frame has `Player_State = 0/1`,
   no wall push-back (`$b81f/$b833` never executed), `Left_Right_Buttons` ∈ {1}, no death, `CrouchingFlag = 0`,
   `AreaType = 1` (castle). If any of those fails, the abstraction must include that case.
2. Write the exact per-frame map `(speed, y-index, $00, facing vs moving, L/R, B, RunningTimer, ground/air) →
   (speed', maxRight)` from the ROM control flow above (not an envelope), and prove it in Lean as
   `speed' ≤ f(speed, …)` with `f` the max over the pad alphabet, for all 256 pad bytes.
3. Validate the abstract step against cynes on every frame of the final room (a divergence means the y-index
   derivation is wrong, not that the bound is false).
4. A* from the entrance state over the abstract state (or an exhaustive DP over `speed × subpixel`) to get the
   minimum frames to `x24 ≥ 1229824`; compare 277/278.
5. If it lands on 278, the final room is optimal and the TAS's remaining slack is elsewhere (L2, L3).

## 4. Unverified WIP branches (kept, not merged)
| branch | content |
|---|---|
| `pi-web-agent-433d7e7b-…` | `tools/endgame/{bfs2,padcheck}.py` (890 lines) — S9's sound-key BFS + pad dataflow |
| `pi-web-agent-4a7a8968-…` | `tools/endgame/room4.py` (541 lines) — 8-4 room 4 search |
| `pi-web-agent-38a589f5-…` | `tools/route/fr42.py` (406 lines) — 4-2 frame-rule margin |
| `pi-web-agent-60978f84-…` | `NesMario/Proofs/{Basic,Reach}.lean` (+269 lines) — S8 stage 1 |

Each is a single `WIP (subagent died: provider 402 insufficient balance)` commit. Review before use; three of the
four agents died before writing their notes, so the code has no accompanying argument.

## 5. Conventions that must be kept
* Gates after any model change: `source scripts/lean4-env.sh && lake build` (all targets incl. `smbtool`,
  `fasttool`, `gentool`, `boundstool`), `python tools/difftest.py` → 17868 frames identical,
  `python tools/ace_fuzz.py --seed 1234` → 200/200 + 20/20 wild. cynes source must exist at `.cache/cynes`
  (re-clone tag v0.1.2 if missing); `PYTHONUTF8=1` for Python IO on Windows.
* State is an `Except Nes Fate`; `safe` = `.ok`; faults are recorded, not thrown.
* Events in searches must name the exact destination (area key / warp-zone room), never "any area change" — a
  wrong warp to 7-1 was scored as success once (`notes/43` §4).
