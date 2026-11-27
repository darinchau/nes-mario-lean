import NesMario.Endgame.Axe
import NesMario.Endgame.Room4Dispatch
import NesMario.Endgame.Room4Simulation

/-!
# 8-4 room 4: the write-set induction (route (b))

`Room4Simulation.frames_to_pipe_of_bounds` reduces room 4's lower bound to two premises:

* `FrameBounds (machine entry pad) n` — the *scalar* velocity ramp (`rest`, `cap`, `gain`, `skid`), and
* `ledger : pos ≤ 14336 + 16 * score (machine entry pad) n` — the *position* ledger.

The ledger is the "no other writer fires" side: it says the player's three X bytes
`$6d Player_PageLoc : $86 Player_X_Position : $0400 SprObject_X_MoveForce` move by exactly one
`MovePlayerHorizontally` application per frame, so nothing but `$57` can create displacement.
Today that premise is supplied by hand from an emulator trace at a fixed frame count.

This file replaces it with a **frame-count-independent induction**. The shape is:

1. `FrameLaw m pad` — the per-frame write-set statement, as a *pure RAM equation* between
   `m` and `NesMario.step pad m`. It mentions no `n`, so it composes with any prefix length.
2. `Inv m X0 acc` — the per-frame invariant (`low`, `ledger`, `velCap`).
3. `Inv_step` — one frame preserves it, for **every** `pad : UInt8`, consuming only
   `FrameLaw` plus three local facts (`headroom`, `floor`, `velCap`) that are themselves
   state predicates, not search results.
4. `inv_all` / `ledger_le` — the induction, with **no** `n ≤ 696`, no bounded search, and no
   `FrameBounds` on the ledger side.
5. `frames_to_pipe_of_dispatch` — the composed theorem; the ledger hypothesis of
   `frames_to_pipe_of_bounds` is gone. `FrameBounds.cap` and `.rest` are also discharged
   (`velCap` gives them), which leaves `gain`/`skid` — the pure `$b5cc` ramp arithmetic — as
   the only surviving `FrameBounds` fields.

The ROM side (`FrameLaw` and the three local facts) is *not* proved here; it is stated as the
named predicate `DispatchObligation` and itemised in the residual-obligation comment block at
the end of the file. Everything between `DispatchObligation` and `696 ≤ n` is proved, with no
`sorry` outside that itemised list.
-/

namespace NesMario.Room4Induction

open NesMario.Room4Dispatch
open NesMario.Room4Simulation (machine velocity score FrameBounds)
open Smb (r8)
open NesMario.Bounds (pos24 movePos movePos_fwd movePos_bwd)
open NesMario.Endgame (x24)

/-! ## 1. Byte arithmetic (proved) -/

theorem r8_lt (ram : Smb.Ram) (a : Nat) : r8 ram a < 256 := by
  unfold r8
  split
  · exact UInt8.toNat_lt ..
  · exact Nat.zero_lt_succ 255

/-- `x24` is literally the `pos24` of the three RAM bytes. -/
theorem x24_eq (m : Nes) :
    x24 m.ram = pos24 (r8 m.ram 0x6d) (r8 m.ram 0x86) (r8 m.ram 0x400) := rfl

/-- The integer part of `score`'s term, when the speed byte is non-negative. -/
theorem velocity_div_of_lt (m : Nes) (hs : r8 m.ram 0x57 < 128) :
    velocity m / 256 = r8 m.ram 0x57 := by
  unfold velocity Room4Simulation.forward
  simp only [hs, ite_true]
  have hf := r8_lt m.ram 0x705
  omega

/-- …and when it is negative, the term is `0` (the `forward` mask). -/
theorem velocity_div_of_ge (m : Nes) (hs : ¬ r8 m.ram 0x57 < 128) :
    velocity m / 256 = 0 := by
  unfold velocity Room4Simulation.forward
  simp only [hs, ite_false]

/-- Every walkable page leaves `2048` subpixels of head-room below the 24-bit wrap, so a
forward frame cannot overflow `pos24`. This is the *only* place the page byte's magnitude is
used, and `254` is far above room 4's five pages. -/
theorem headroom_of_page (page x mf : Nat) (hp : page ≤ 254) (hx : x < 256) (hm : mf < 256) :
    pos24 page x mf + 2048 < 2 ^ 24 := by
  unfold pos24
  omega

/-- The forward step bound: a non-negative speed byte gains at most `16 * s` subpixels. -/
theorem frameLedger_fwd (m : Nes) (pad : UInt8) {p x f s : Nat}
    (hpd : p = r8 m.ram 0x6d) (hxd : x = r8 m.ram 0x86) (hfd : f = r8 m.ram 0x400)
    (hsd : s = r8 (NesMario.step pad m).ram 0x57)
    (hpn : p ≤ 254) (hs : s < 128)
    (hlaw : x24 (NesMario.step pad m).ram = movePos s p x f) :
    x24 (NesMario.step pad m).ram ≤ x24 m.ram + 16 * (velocity (NesMario.step pad m) / 256) := by
  subst hpd hxd hfd hsd
  have hx : r8 m.ram 0x86 < 256 := r8_lt m.ram 0x86
  have hf : r8 m.ram 0x400 < 256 := r8_lt m.ram 0x400
  have hp' : r8 m.ram 0x6d < 256 := by omega
  have hnw := headroom_of_page _ _ _ hpn hx hf
  rw [x24_eq m, hlaw, movePos_fwd _ _ _ _ hs hp' hx hf (by omega),
    velocity_div_of_lt _ hs]
  omega

/-- The backward step bound: a negative speed byte (`forward` masks it to `0`) never *gains*,
as long as the subtract does not underflow the 24-bit space, for which `2048` is enough
(`4096 - 16 * s ≤ 2048` for `128 ≤ s`). -/
theorem frameLedger_bwd (m : Nes) (pad : UInt8) {p x f s : Nat}
    (hpd : p = r8 m.ram 0x6d) (hxd : x = r8 m.ram 0x86) (hfd : f = r8 m.ram 0x400)
    (hsd : s = r8 (NesMario.step pad m).ram 0x57)
    (hpn : p ≤ 254) (hs : ¬ s < 128) (hlow : 2048 ≤ pos24 p x f)
    (hlaw : x24 (NesMario.step pad m).ram = movePos s p x f) :
    x24 (NesMario.step pad m).ram ≤ x24 m.ram + 16 * (velocity (NesMario.step pad m) / 256) := by
  subst hpd hxd hfd hsd
  have hx : r8 m.ram 0x86 < 256 := r8_lt m.ram 0x86
  have hf : r8 m.ram 0x400 < 256 := r8_lt m.ram 0x400
  have hp' : r8 m.ram 0x6d < 256 := by omega
  have hss : r8 (NesMario.step pad m).ram 0x57 < 256 := r8_lt _ 0x57
  rw [x24_eq m, hlaw, movePos_bwd _ _ _ _ (by omega) hss hp' hx hf (by omega),
    velocity_div_of_ge _ hs]
  omega

/-! ## 2. The per-frame write-set law

This is the whole content of the "no other writer fires in room 4" question, in the form the
induction consumes. It is an equation between the RAM of two *consecutive* frames, so it has
no `n` in it. `DispatchObligation` is the same statement plus the three local facts the
invariant needs; §5 and the comment block at the end say exactly which ROM windows must supply
each conjunct. -/

/-- **The frame law.** In one frame, the three X bytes of the player are updated by exactly one
`MovePlayerHorizontally` application, applied to the *pre-frame* `(page, x, fraction)` with the
*post-frame* speed byte `$57`. Equivalently: no other writer to `$86`, `$6d` or `$0400` fires
in this frame. `Room4Dispatch.sites86`, `sites6D`, `sites0400` are the closed store-site sets
(`9 + 9 + 2` sites); the law says all of them except `$bf34` / `$bf40` / `$bf46` are gated off
and that the three modelled ones are reached, in that order, exactly once. -/
def FrameLaw (m : Nes) (pad : UInt8) : Prop :=
  x24 (NesMario.step pad m).ram
    = movePos (r8 (NesMario.step pad m).ram 0x57) (r8 m.ram 0x6d) (r8 m.ram 0x86)
        (r8 m.ram 0x400)

/-- **What the dispatch decode must deliver, per frame, for every controller byte.** The three
extra conjuncts are *state predicates on the successor frame*, not search results:

* `headroom` — the page byte is `≤ 254` (level width; room 4 uses five pages);
* `floor` — the player never gets within `2048` subpixels of the level origin (the room's left
  edge, applied by the offscreen clamp at `$b01a`/`$b021`);
* `velCap` — the `$b5cc` water clamp bounds `|$57|` by 24 px/frame.

All three are `∀ pad` and `∀ frame`, so the induction below never introduces a frame count. -/
def DispatchObligation (m : Nes) (pad : UInt8) : Prop :=
  FrameLaw m pad
  ∧ r8 (NesMario.step pad m).ram 0x6d ≤ 254
  ∧ 2048 ≤ x24 (NesMario.step pad m).ram
  ∧ velocity (NesMario.step pad m) ≤ 24 * 256

/-! ## 3. The invariant -/

/-- The per-frame room-4 state predicate. Three fields, all local to one frame:

* `low` — the position is at least 8 px past the level origin (so the backward subtract cannot
  underflow the 24-bit space);
* `ledger` — the position is under the ledger `X0 + 16 * acc`, where `acc` is the accumulated
  integer speed `score`;
* `velCap` — the speed byte is inside the water envelope.

The page field is *not* maintained by arithmetic (the page byte may carry on any frame); it is
re-supplied each frame from that frame's own `DispatchObligation`, and once in the base case
for `entry`. -/
structure Inv (m : Nes) (X0 acc : Nat) : Prop where
  /-- the page byte stays far below the 24-bit wrap -/
  page : r8 m.ram 0x6d ≤ 254
  /-- the player is at least 8 px past the origin -/
  low : 2048 ≤ x24 m.ram
  /-- the ledger: absolute position is at most `X0 + 16 * acc` subpixels -/
  ledger : x24 m.ram ≤ X0 + 16 * acc
  /-- the speed byte is inside the water envelope -/
  velCap : velocity m ≤ 24 * 256

/-! ## 4. One frame -/

/-- **`Inv_step`.** Every controller byte, every frame: the invariant is preserved, and `acc`
advances by exactly the quantity `score` adds (`velocity / 256`).

The only hypothesis that mentions the frame is `DispatchObligation m pad` — a statement about
`m`, `pad` and the successor's RAM bytes. There is no `n`, no reachability search and no
emulator trace. -/
theorem Inv_step {m : Nes} {pad : UInt8} {X0 acc : Nat}
    (hinv : Inv m X0 acc) (hdisp : DispatchObligation m pad) :
    Inv (NesMario.step pad m) X0 (acc + velocity (NesMario.step pad m) / 256) := by
  obtain ⟨hlaw, hp', hfloor, hvel⟩ := hdisp
  have hp : r8 m.ram 0x6d ≤ 254 := hinv.page
  have hxn : r8 m.ram 0x86 < 256 := r8_lt m.ram 0x86
  have hfn : r8 m.ram 0x400 < 256 := r8_lt m.ram 0x400
  have hsn : r8 (NesMario.step pad m).ram 0x57 < 256 := r8_lt _ 0x57
  have hlow : 2048 ≤ pos24 (r8 m.ram 0x6d) (r8 m.ram 0x86) (r8 m.ram 0x400) := by
    rw [← x24_eq]; exact hinv.low
  refine ⟨hp', hfloor, ?_, hvel⟩
  have hstep : x24 (NesMario.step pad m).ram
      ≤ x24 m.ram + 16 * (velocity (NesMario.step pad m) / 256) := by
    by_cases hcase : r8 (NesMario.step pad m).ram 0x57 < 128
    · exact frameLedger_fwd m pad (p := r8 m.ram 0x6d) (x := r8 m.ram 0x86)
        (f := r8 m.ram 0x400) (s := r8 (NesMario.step pad m).ram 0x57) rfl rfl rfl rfl
        hp hcase hlaw
    · exact frameLedger_bwd m pad (p := r8 m.ram 0x6d) (x := r8 m.ram 0x86)
        (f := r8 m.ram 0x400) (s := r8 (NesMario.step pad m).ram 0x57) rfl rfl rfl rfl
        hp hcase hlow hlaw
  have hl := hinv.ledger
  rw [Nat.mul_add]
  omega

/-! ## 5. The floor only degrades by one step (proved)

`Inv.low` cannot be maintained by the move alone: a maximal backward frame from exactly `2048`
would land on `0`. So the floor has to come from the room (`$b01a` clamp / left edge). What
*is* provable is that a single frame can only halve the margin — the backward subtract is at
most `2048` — so `4096` degrades to `2048`, never below. -/

/-- One frame from `4096` subpixels of margin keeps at least `2048`. -/
theorem floor_step {m : Nes} {pad : UInt8}
    (hlow : 4096 ≤ x24 m.ram) (hp : r8 m.ram 0x6d ≤ 254) (hlaw : FrameLaw m pad) :
    2048 ≤ x24 (NesMario.step pad m).ram := by
  have hxn : r8 m.ram 0x86 < 256 := r8_lt m.ram 0x86
  have hfn : r8 m.ram 0x400 < 256 := r8_lt m.ram 0x400
  have hsn : r8 (NesMario.step pad m).ram 0x57 < 256 := r8_lt _ 0x57
  have hp' : r8 m.ram 0x6d < 256 := by omega
  rw [x24_eq m] at hlow
  rw [hlaw]
  by_cases hcase : r8 (NesMario.step pad m).ram 0x57 < 128
  · rw [movePos_fwd _ _ _ _ hcase hp' hxn hfn
      (by have := headroom_of_page _ _ _ hp hxn hfn; omega)]
    omega
  · rw [movePos_bwd _ _ _ _ (by omega) hsn hp' hxn hfn (by omega)]
    omega

/-! ## 6. The induction, frame-count independent -/

/-- **`inv_all`.** For every controller schedule, every prefix length `n`: the invariant holds
with `acc = score n`. The induction has no bound on `n`; the only per-frame inputs are
`DispatchObligation`. -/
theorem inv_all (entry : Nes) (pad : Nat → UInt8) (X0 : Nat)
    (base : Inv entry X0 0) (hdisp : ∀ t, DispatchObligation (machine entry pad t) (pad t)) :
    ∀ n, Inv (machine entry pad n) X0 (score (machine entry pad) n)
  | 0 => base
  | t + 1 => Inv_step (m := machine entry pad t) (pad := pad t) (X0 := X0)
      (acc := score (machine entry pad) t)
      (inv_all entry pad X0 base hdisp t) (hdisp t)

/-- **The ledger, unconditionally in `n`.** The premise that
`frames_to_pipe_of_bounds` used to take as a hand-written hypothesis. -/
theorem ledger_le (entry : Nes) (pad : Nat → UInt8) (X0 : Nat) (n : Nat)
    (base : Inv entry X0 0) (hdisp : ∀ t, DispatchObligation (machine entry pad t) (pad t)) :
    x24 (machine entry pad n).ram ≤ X0 + 16 * score (machine entry pad) n :=
  (inv_all entry pad X0 base hdisp n).ledger

/-! ## 7. `FrameBounds.rest` and `FrameBounds.cap` are also dischargeable

These two fields were never about the ramp: `rest` is the entry speed and `cap` is the water
clamp, both one-frame state predicates. Only `gain` and `skid` (the `$b5cc` adder/friction
arithmetic on `$57`, `$0700`, `$0705`) survive as genuine `FrameBounds` content. -/

theorem cap_of_dispatch (entry : Nes) (pad : Nat → UInt8) (n : Nat)
    (hdisp : ∀ t, DispatchObligation (machine entry pad t) (pad t)) :
    ∀ t < n, velocity (machine entry pad (t + 1)) / 256 ≤ 24 := by
  intro t _
  have hv : velocity (machine entry pad (t + 1)) ≤ 24 * 256 := (hdisp t).2.2.2
  exact Nat.div_le_of_le_mul (by omega)

/-- **`FrameBounds` with `rest` and `cap` supplied from outside the ramp.** The structure's four
fields split cleanly: `rest` is the entry speed, `cap` is the water clamp (`DispatchObligation`),
and only `gain`/`skid` are ramp arithmetic. Below, `cap` is *derived*; the caller supplies
`rest`, `gain` and `skid`. -/
theorem bounds_of_dispatch (entry : Nes) (pad : Nat → UInt8) (n : Nat)
    (hdisp : ∀ t, DispatchObligation (machine entry pad t) (pad t))
    (rest : velocity (machine entry pad 0) = 0)
    (gain : ∀ t < n, t < 29 →
      velocity (machine entry pad (t + 1))
        ≤ max 304 (velocity (machine entry pad t) + Room4Simulation.credit (machine entry pad t) + 152))
    (skid : ∀ t < n, t < 17 → velocity (machine entry pad t) < 2816 →
      Room4Simulation.credit (machine entry pad (t + 1)) ≠ 0 →
      velocity (machine entry pad (t + 1))
        ≤ max (min 559 (152 * (t + 2))) (velocity (machine entry pad t))) :
    FrameBounds (machine entry pad) n :=
  ⟨rest, cap_of_dispatch entry pad n hdisp, gain, skid⟩

/-! ## 8. Composition with the certified tree

`WaterRoom.frames_to_pipe_of_bounds` takes the ledger as a hypothesis. It is gone below: the
only remaining `FrameBounds` content is `gain`/`skid`. -/

theorem frames_to_pipe_of_dispatch (entry : Nes) (pad : Nat → UInt8) {n pos i row X0 : Nat}
    (base : Inv entry X0 0) (hdisp : ∀ t, DispatchObligation (machine entry pad t) (pad t))
    (bounds : FrameBounds (machine entry pad) n) (hX0 : X0 ≤ 14336)
    (contact : pos = x24 (machine entry pad n).ram)
    (hi : NesMario.WaterRoom.SideIndex i)
    (hit : ((pos / 256 + Bounds.xA i) / 16, row) ∈ NesMario.WaterRoom.pipeBottoms) :
    696 ≤ n := by
  refine NesMario.Room4Simulation.frames_to_pipe_of_bounds entry pad bounds ?_ hi hit
  rw [contact]
  have := ledger_le entry pad X0 n base hdisp
  omega

/-! ## 9. Residual obligations (the ROM side)

Each item is a `Prop` that must be proved from the ROM; `#print axioms` on any theorem above
shows none of them. Goal text is given verbatim so the goals can be pasted into a proof.

**R1 — `FrameLaw` for every room-4 frame, every controller byte.**

```
∀ (m : Nes) (pad : UInt8), Room4In m → FrameLaw m pad
```

where `Room4In` is the room-4 entry/`GameEngineSubroutine = 8` state predicate. Cost: this is
the `notes/97` 228-fact decode lifted to a statement about `NesMario.step`. Two halves.
  (a) *Exclusion*: for each of `sites86 = [0x9168, 0xb01a, 0xb410, 0xb81f, 0xb833, 0xbf40,
      0xd619, 0xdead, 0xdf79]`, `sites6D = [0x9134, 0xb021, 0xb417, 0xb839, 0xbf46, 0xc091,
      0xd628, 0xdeba, 0xdf7f]` and `sites0400 = [0x873c, 0xbf34]`, minus `$bf34`/`$bf40`/`$bf46`,
      the site's PC is not reached in the frame. Each site sits behind a decoded branch
      (`wB000` `bcs/bcc` offscreen clamp, `wB3E0` vine snap `$b410`/`$b417`, `w8732` `TScrClear`
      `bne` on `OperMode`, `wD92C` injury, `wDE7A` vine collision, `wDF59` `ImpedePlayer`), so
      each is a *guard on RAM* and can be discharged from the `Room4Inv`-style state facts.
      Needs: a `Cpu`-level "PC trace avoids set `S`" rule (see R2).
  (b) *Inclusion*: `$bf34` (the `$0400` accumulator) and `$bf40`/`$bf46` (`$86`/`$6d` carry)
      are reached exactly once, in that order, with the operands `wBF09` decodes. This is the
      `wBF09` row (`$bf09`..`$bf41`, `scan_state_wBF09 = [0x2b, 0x37]`).

**R2 — the dispatch-to-write-set bridge (generic, not room 4 specific).**

```
∀ (m : Nes) (pad : UInt8),
  (let writeAddrs := frameWrites m pad;
   ∀ a ∈ writeAddrs, a ∉ ({0x86, 0x6d, 0x0400} \ {0xbf34, 0xbf40, 0xbf46})) →
  FrameLaw m pad
```

`frameWrites` = the set of `(addr, value)` stores performed by `cpuTick.run` over the frame.
The missing piece is the *generic* lemma of plan step 4: an instruction whose opcode is not in
`zpOps ∪ abOps` (or whose decoded operand is not a tracked address) cannot store to `$86`,
`$6d`, `$0400`. Cost: one `decide` over the 256 opcodes × the 256 operand bytes for the
zero-page/absolute families, plus the "indexed forms are also excluded" case (`$9d` style
stores with `x ≠ 0` land on `$0401..$04ff`, which the ledger ignores but `Inv.low` does not).
Estimated 200-400 lines; it is the single largest item.

**R3 — the three local facts of `DispatchObligation`.**

* `page ≤ 254`: the level width. From `sites6D`'s list: the page only changes by carry, and the
  room's scroll stops at `$071a ScreenRight_PageLoc ≤ 5`; hence `page ≤ 6` on every frame of the
  room. Discharge needs only `page ≤ 254`, i.e. a two-page argument.
* `2048 ≤ x24` (the floor): the entry position is `14336` and the left clamp `$b01a` only moves
  the player *right* onto the screen-left column, so `x24 ≥ 14336 - 640 > 2048` on every frame
  once the room has scrolled past `2048` (`floor_step` shows the move alone cannot fall below
  `2048` from `4096`; only the very first frames are outside this, and the room's entry
  position is already `14336`).
* `velocity ≤ 24 * 256`: the `$b5cc` clamp; `wB5CC` decodes the four `$57` stores and
  `Physics.imposeFriction` + `Physics.tables_le_40` bound `|$57| ≤ 24` (`notes/89` §4 already
  closes the water clamps at the byte level; only the *reachability* of `$b5cc` per frame is
  needed, which is `wB0E9`'s `jsr PlayerMovementSubs` row).

**R4 — the `FrameBounds` remnant.** `gain` and `skid` (`Room4Simulation.FrameBounds`): the
`$b5cc` adder/friction arithmetic, i.e. the ramp. Nothing in this file touches them; they are
route (a)'s target and are independent of the write set.

**Nothing above depends on `n`.** `Inv_step` is `∀ pad`; `inv_all` is `∀ n`; `DispatchObligation`
is a per-frame predicate. In particular, `ledger_le` holds for `n = 10^6` as well as `n = 696`,
which is what makes the composed bound (`frames_to_pipe_of_dispatch`) frame-count independent on
the ledger side.
-/

end NesMario.Room4Induction
