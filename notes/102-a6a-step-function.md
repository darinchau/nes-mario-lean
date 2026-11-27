# Note 102 — A6a: the step function is landed; the DP run is one table away

Status: `NesMario/Endgame/Dp.lean` **compiles** (`lake build NesMario.Endgame.Dp` clean). No
`sorry`, no axiom added. A6a is *not* closed: the step function exists, the search has not run.

## What the step function is

`Dp.stepS (F : Nat → Nat → UInt8) (p : Nat) (s : S) : S`, one frame, in the ROM's order:

| step | ROM | Lean |
|---|---|---|
| pad + previous `Player_State` | `PlayerCtrlRoutine` | `{ s.h with state := s.v.state, lr := p &&& 3, ab := p &&& 0xf0 }` |
| horizontal | `latchRom` `$b51c` + `impose` `$b5cc` | `stepRom` (reused verbatim — one horizontal model, not two) |
| `RunningTimer` / `RunningSpeed` | `$0705` refresh on B + matching direction | `rtmr' := if h.lr = h.md ∧ p &&& 0x40 ≠ 0 then 8 else max 0 (s.h.rtmr - 1)` |
| `x24` advance | `MoveObjectHorizontally` `$bf0f` | `stepRom`'s third component `16 * speed'` |
| jump | `$b47a`: **newly pressed** A on the ground | `jump := s.v.state = 0 ∧ p &&& 0x80 ≠ 0 ∧ s.v.abPrev &&& 0x80 = 0` |
| jump frame does not move | RAM trace, note 97 | `if jump then initJump v0 else stepAir v0` |
| foot probe at the *new* `(x,y)` | `footCells` (`$e3a0` + `$e3cc`, adders `$03`/`$0c`, `$20`/`$20`) | `footOf F x' v1.y.toNat` |
| `PlayerBGCollision` default, then `DoFootCheck` | `bgDefault` (`state 0 → 2`) then `landTest`/`land` | `let v2 := bgDefault v1; match landTest … with \| .land => land v2 \| _ => v2` |

Two things this port had to get right, both of which were open in earlier rounds:

1. **The jump is an edge, not a level.**  `$b47a` tests `A_B_Buttons` *and* `PreviousA_B_Buttons`;
   a DP that lets `A` held re-trigger jumps every frame would leave the ground for free and
   trivially beat the envelope.  `abPrev` is carried in the state and updated at the end of
   `stepS`.
2. **The ground is re-probed every frame.**  `bgDefault` turns an empty foot cell into
   `state = 2` even for a grounded player, so the floor is load-bearing on *every* frame, not
   just on landing.  This is what makes A4 unavoidable in A6a (note 96 §27).

`entryS` is the note 96 §14 entry state (`x24 = roomEntryX24`, `speed = 0`, `mf = 0`, `y = 144`,
`state = 0`, `facing = 1`, `md = 0`, `collide = 3`), and `dpSpeed F p s` is `(stepS F p s).x - s.x`,
i.e. exactly the `speed` argument of `Envelope.hstep_of_dp`.

## What is left

1. **`F` — the floor table (A4).**  The only data the step function consumes.  `notes/96` §6 has
   it as 11 segments in `x24` (buffer-derived); `floor_real.json` has the 10 attested segments the
   DP actually used.  The two disagree on the boundary columns, and that disagreement is what A4
   has to settle — with the room loader, not by fitting the TAS.
2. **The run.**  `native_decide (dpCeil (stepS F) pads8 [entryS] dpSpeed velTab)` then
   `hstep_of_dp`, `hprof_of_step_le`, `finalRoom_frames_ge_279_of_step`.  Until that returns
   `true`, A6a is a hypothesis: `velTab`'s rows 21–33 are the discriminating segment (note 98), and
   the attested trajectory is the validation gate — 167184 at `t = 279`, not merely "≥ the TAS".
3. **A1/A5** after that, unchanged from note 99.

## Why not claim the closure

`maxDistY[t]` is *attained* at `t = 278` (166544) and the gate is 112 subpixels away.  A step
function that is one frame too permissive fails the check loudly; one that is too strict fails
silently — by *shrinking* the reachable set and passing with a smaller envelope.  So the run must be
preceded by the attested-trajectory comparison (note 101's gate), which is why this note stops at
"compiles".
