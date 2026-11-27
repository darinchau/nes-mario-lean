# 105 — 8-4 room 4: the write-set induction (route (b))

Companion note for `NesMario/Endgame/Room4DispatchInduction.lean` (362 lines, **no `sorry`**,
elaborates green in ≈1.2 s with `lake env lean`). This is the second of the two parallel routes
to closing room 4 conditionally on the entry state only; route (a) targets the *velocity* side
(`FrameBounds.gain`/`skid`), this note targets the **write-set / ledger** side.

Read with [97](97-room4-dispatch.md) (the 228-fact decode), [103](103-room4-distance-to-entry-only.md)
and `NesMario/Endgame/Room4Simulation.lean` (`FrameBounds`, `frames_to_pipe_of_bounds`).

## 1. What the headline theorem actually consumes

`Room4Simulation.frames_to_pipe_of_bounds` concludes `696 ≤ n` from **two** premises:

1. `bounds : FrameBounds (machine entry pad) n` — the scalar *velocity ramp* (`rest`, `cap`,
   `gain`, `skid` on `$57`/`$0705`), and
2. `ledger : pos ≤ 14336 + 16 * score (machine entry pad) n` — the **position** ledger.

Premise 2 is the "no other writer fires in room 4" side: it asserts the player's three X bytes
`$6d Player_PageLoc : $86 Player_X_Position : $0400 SprObject_X_MoveForce` move by exactly one
`MovePlayerHorizontally` application per frame, so `$57` is the only source of displacement.
Historically it was read off an emulator trace at a fixed frame count, which is what made the
room-4 claim look frame-count dependent.

## 2. What is now proved

The file replaces premise 2 by an induction whose per-frame input is a *state predicate*, so it
composes with any prefix length.

| declaration | statement |
|---|---|
| `FrameLaw m pad` (def, l.129) | `x24 (step pad m) = movePos ($57 (step pad m)) ($6d m) ($86 m) ($0400 m)` — the per-frame write-set law, an equation between **two consecutive frames**. No `n`. |
| `DispatchObligation m pad` (def, l.143) | `FrameLaw ∧ page' ≤ 254 ∧ 2048 ≤ x24' ∧ velocity' ≤ 24·256`. The ROM deliverable, per frame, `∀ pad`. |
| `Inv m X0 acc` (structure, l.162) | `page ≤ 254`, `2048 ≤ x24`, `x24 ≤ X0 + 16·acc`, `velocity ≤ 24·256`. |
| `Inv_step` (l.180) | `Inv m X0 acc → DispatchObligation m pad → Inv (step pad m) X0 (acc + velocity'/256)` — **for every `pad : UInt8`**, no frame count, no trace. |
| `inv_all` (l.233) | `∀ n, Inv (machine entry pad n) X0 (score (machine entry pad) n)` — induction with no bound on `n`. |
| `ledger_le` (l.243) | `x24 (machine entry pad n) ≤ X0 + 16 * score (machine entry pad) n` — premise 2, discharged. |
| `cap_of_dispatch` (l.254) | `FrameBounds.cap` is a corollary of `DispatchObligation`. |
| `bounds_of_dispatch` (l.265) | builds `FrameBounds` from `rest`, `gain`, `skid` + `DispatchObligation` — i.e. `cap` is no longer a `FrameBounds` obligation. |
| `frames_to_pipe_of_dispatch` (l.283) | `Inv entry X0 0 → (∀ t, DispatchObligation …) → FrameBounds → X0 ≤ 14336 → contact → 696 ≤ n`. The `ledger` argument of `frames_to_pipe_of_bounds` is gone. |
| `frameLedger_fwd`/`_bwd` (l.82/l.100) | the arithmetic split of the frame law on the sign of `$57`: forward gains exactly `16·σ`, backward gains `0` and loses at most `2048` subpixels (8 px). |
| `floor_step` (l.212) | a single frame can only *halve* the floor margin: `4096 ≤ x24 → 2048 ≤ x24'`. |

Axiom audit (`#print axioms` on all twelve): only `propext`, `Classical.choice`, `Quot.sound`.
No `sorryAx`, no `native_decide`. (`Inv`, `FrameLaw`, `DispatchObligation` are definitions, not
axioms — the ROM content lives in `DispatchObligation`, which is a *hypothesis* of every theorem
above, never assumed.)

### 2.1 Why the page and floor are *successor* predicates

Two facts cannot be maintained by pure per-frame arithmetic, and the file is explicit about it:

* **Page.** The page byte carries by `+1` on any frame, so no bound `page ≤ c` is preserved by
  the move alone (a bound `c` gives `c+1`). The file therefore re-reads the page bound from the
  *successor's own* `DispatchObligation` each frame, and takes `page ≤ 254` for the pre-frame
  from `Inv.page` (needed for `movePos_fwd`'s no-wrap hypothesis, via `headroom_of_page`: with
  `page ≤ 254` the head-room below `2^24` is `≥ 2048`).
* **Floor.** `2048 ≤ x24` is likewise not preserved: a maximal backward frame from exactly
  `2048` lands on `0`, and the water's 24 px/frame cap still lets a frame lose `640`. `floor_step`
  proves the stronger, honest statement that one frame from `4096` stays above `2048`, so the
  restoration has to come from the room (the `$b01a`/`$b021` offscreen clamp, which only moves the
  player *right*, and the room-4 entry position `X0 = 14336`). That is R3 below.

## 3. Residual obligations

Goal texts are verbatim from §9 of the Lean file. Cost estimates assume the existing
`Bounds/RamPc`, `Bounds/Dispatch`, `Proofs/CpuRam` machinery.

**R1 — `FrameLaw` per frame (the decode, lifted).** ≈ 4–6 h.

```
∀ (m : Nes) (pad : UInt8), Room4In m → FrameLaw m pad
```

Two halves, both already decoded fact-by-fact in `Room4Dispatch`:
*Exclusion* — of `sites86` (9), `sites6D` (9), `sites0400` (2), all but `$bf34`/`$bf40`/`$bf46`
must be unreachable in the frame; each sits behind a decoded branch (`wB000` offscreen clamp,
`wB3E0` vine snap, `w8732` `TScrClear` on `OperMode`, `wD92C` injury, `wDE7A`, `wDF59`), so each
is a RAM guard. *Inclusion* — `$bf34` then `$bf40`/`$bf46` fire exactly once with `wBF09`'s
operands (`scan_state_wBF09 = [0x2b, 0x37]`).

**R2 — the generic dispatch→write-set bridge.** ≈ 3–5 h; the largest item.

```
∀ (m : Nes) (pad : UInt8),
  (∀ a ∈ frameWrites m pad, a ∉ ({0x86, 0x6d, 0x0400} \ {0xbf34, 0xbf40, 0xbf46})) → FrameLaw m pad
```

An instruction whose opcode is outside `zpOps ∪ abOps`, or whose decoded operand is not a
tracked address, cannot store to the three bytes: one `decide` over 256 opcodes × the operand
family, plus the indexed case (`$9d`-style stores with `x = 0` land on the tracked byte, `x ≠ 0`
on `$0401..$04ff`, which `FrameLaw` ignores but `Inv.low` does not).

**R3 — the three local facts of `DispatchObligation`.** ≈ 2–3 h total.
* `page ≤ 254`: level width; the page changes only by carry and the room's scroll stops at
  `$071a ScreenRight_PageLoc ≤ 5`. Two-page argument.
* `2048 ≤ x24` (floor): entry `14336`, `$b01a` clamp only raises, `floor_step` bounds the decay
  to `2048`; hence `≥ 14336 - 640` on every frame.
* `velocity ≤ 24·256` (`$b5cc` clamp): `wB5CC`'s four `$57` stores + `Bounds.imposeFriction` +
  `Bounds.tables_le_40` (the byte-level half is already closed in `notes/89` §4); only the
  per-frame reachability of `$b5cc` (`wB0E9`'s `jsr PlayerMovementSubs`) is new.

**R4 — the `FrameBounds` remnant.** `gain` and `skid` only, i.e. the `$b5cc` adder/friction ramp.
Untouched here; route (a)'s target. Independent of the write set.

## 4. Is the induction frame-count independent?

Yes, on the ledger side — that is the whole claim and it is kernel-checked:

* `FrameLaw` and `DispatchObligation` are equations/predicates on a *pair of consecutive frames*;
  neither mentions `n`, `score`, or any trace index.
* `Inv_step` is `∀ pad : UInt8`, with no hypothesis about how many frames have elapsed.
* `inv_all` is `∀ n` with no bound, so `ledger_le` holds at `n = 696` and at `n = 10^6` alike.
* The only `n`-indexed object left in `frames_to_pipe_of_dispatch` is `FrameBounds`, and after
  `cap_of_dispatch` + `bounds_of_dispatch` that is exactly `{rest, gain, skid}` — the velocity
  ramp, which route (a) attacks by a different route.

So: **conditional optimality of room 4 on the entry state no longer needs the 696-frame bounded
search, only per-frame ROM facts.** The number `696` enters solely through
`frames_to_pipe`'s DP (`WaterRoom.envelope`), as it should.

## 5. Reproduction

```
# elaboration only — no lake build (the .lake dir is shared with another agent)
lake env lean NesMario/Endgame/Room4DispatchInduction.lean        # ≈1.2 s, no output = green

# axiom audit: append `#print axioms <name>` for the twelve declarations of §2 and re-elaborate
```

## 6. What would move the `16325` / `275536` numbers

Nothing in this file changes the DP: the ledger bound `X0 + 16·score` has the same shape the DP
already consumes, and `X0 = 14336` is untouched. The numbers would move only if a `$0400` writer
*other than* `$bf34` were reachable in room 4 (then `FrameLaw` is false and the ledger is gone —
the DP would need a genuinely different model), or if the `$b5cc` clamp turned out weaker than
`|$57| ≤ 24` (R3, third bullet), which would raise the travel ceiling and could lower `696`.
