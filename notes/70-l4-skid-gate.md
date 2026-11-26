# 70 — L4: the ramp is gated by the skid reset (why 690 was optimistic)

Target: **L4** from notes/69 — no input sequence from the TAS entry state at 16719 has
`x24 > 19792` at frame 16749. This note identifies the missing mechanism, states it as a lemma,
measures it exhaustively over the pad alphabet, and rebuilds the floor with it.

## 1. The mechanism: doubling needs a skid, a skid below 11 zeroes the speed

Doubled friction (`F = 2·$98/256 = 1.1875` per frame) needs `PlayerFacingDir != Player_MovingDir`
(`GetXPhy` $b55e: `cmp PlayerFacingDir` / `cmp Player_MovingDir` → 16-bit ASL of the adder).
In a water area `LRWater` ($b3aa) copies the pressed direction straight into `PlayerFacingDir`,
so `facing == movingdir` for every single-direction pad — the only way to double is to press a
*direction opposite to the motion* (a skid).

And a skid is exactly what `GetPlayerAnimSpeed` ($b58f) punishes:

```
b59e  lda SavedJoypad1Bits
b5a1  and #%01111111        ; ignore A
b5a3  beq SetAnimSpd        ; no buttons -> no effect
b5a5  and #$03              ; L/R
b5a7  cmp Player_MovingDir
b5a9  bne ProcSkid          ; pad direction != motion -> skid
b5b3 ProcSkid:
b5b6  cmp #$0b              ; |$0700| vs 11
b5b8  bcs SetAnimSpd
b5ba  lda PlayerFacingDir
b5bc  sta Player_MovingDir  ; movingdir := facing
b5be  lda #$00
b5c0  sta Player_X_Speed    ; <-- speed zeroed
b5c2  sta Player_X_MoveForce
```

So for `2.375 <= v < 11` the two cases are:

* single direction → `facing == movingdir` → no doubling, friction `$98` = **0.59375**;
* skid (0x03 / opposite) → `|$0700| < 11` → speed zeroed, and the reset also sets
  `movingdir := facing`, so the *same frame's* friction is single again: net gain ≤ 0.59375.

That is the gate. It is why pressing `L+R` from the entry **stalls**: measured, `0x03` from 16719
gives `v = 1.19` at 16729 (vs the TAS's 7.13) and stays at 1 for the rest of the room — every
frame is a skid, every frame zeroes `$57`, and no speed survives.

## 2. Exhaustive pad table (`tools/endgame/l4.py --table`)

One-frame gain `Δv` for **all 256 pads**, from every TAS-reachable ramp state (30 states), keeping
only successor states that are still alive in room 4 (`GES = 8`, `OperMode = 1`):

| v at start | frames | max Δv | pad |
|---|---|---|---|
| 0.000, 1.188 | 16719-16720 | **+1.1875** | `01` |
| 2.375 … 10.688 | 16721-16735 | **+0.59375** | `01` |
| 11.281, 11.875 | 16736-16737 | +0.59375 / +1.1875 | `01` |
| 13.06 … 23.75 | 16738-16747 | **+1.1875** | `01` |
| 24.938 | 16748-16749 | 0 (capped) | `--` |

7680 measured transitions, **0 violations** of

> **Lemma G (measured).** `Δv <= 1.1875` always; and `Δv <= 0.59375` whenever `2.375 <= v < 11`.

Lemma G's two-line proof is §1. Note the boundary really is at 2.375, not 0: from a standstill the
first two frames *do* double (the loader leaves `Player_MovingDir = 0`, so `facing(1) != 0`), and from
v = 2.375 on `movingdir` equals the pad and the gate closes.

## 3. The floor with the gate

`l4.py --bound`, fixed-point arithmetic in 1/256 px/frame, distance `16325` units (the room's
measured `Σs`), water cap 24:

| model | floor |
|---|---|
| ungated `F = 1.1875` from frame 0 (notes/68) | 690 |
| gate at `v=0` only, cap 24 | 697 |
| **gate `v < 2.375` or `v >= 11`, cap 24** | **697** |
| gate as measured, but `Δx24 = 16·v` (no carry bookkeeping) | 695 |
| TAS | **696** |

So the gate moves the certified floor from 690 to **695-697**, i.e. onto the TAS's 696: the
remaining error is one frame and it comes from bookkeeping, not physics —

* `Δx24 = 16·s` uses the *integer* speed, while the model charges the fractional part `$0705`
  every frame (`Δx24 = 16·v` overstates distance by the un-cashed fraction, ~0.5/frame);
* the doubled→single handover frame (16721) and the stroke frame (16741) each need their exact
  ruling: at 16721 the measured max is single (0.59375), at 16741 it is doubled (1.1875).

Closing L4 is now a matter of doing the recurrence with the *exact* `(s, $0705)` pair update
(`add F → $0705`, `adc $00 → $57`, clamp against `MaximumRightSpeed`) under Lemma G, which is a
small integer recurrence, not a search.

## 4. Status

* **Done**: the mechanism is identified and proved from the listing (skid reset $b5b3-$b5c5 +
  `LRWater` facing copy $b3aa); the gate is measured exhaustively over all 256 pads at all 30
  ramp states with no violation; the floor with the gate is 695-697 against the TAS's 696.
* **Remaining for L4**: (i) prove Lemma G for *all* reachable states, not just the 30 sampled
  ones — the case split in §1 covers it provided `v >= 11` is the only way to avoid both the
  reset and the single-direction case, which needs the `Player_MovingDir` write sites audited;
  (ii) redo the recurrence with exact integer carry semantics to pin 696 rather than 695-697.
* The 690 in notes/68 was not wrong, only slack in `F`: it assumed the doubled friction from
  frame 1, which the skid reset forbids for 15 of the TAS's 30 ramp frames.

## 5. Formalised: the room is TAS-tight and the scalar gate is refuted

`NesMario/Endgame/Ramp84.lean` (builds clean, `lake build NesMario.Endgame.Ramp84`).

Definitions follow the ROM in units of `$0700` (1/256 px per frame): `F1 = 152`, `F2 = 304`,
`Vstar = 11·256`, `Vmax = 24·256`, `gate v = if v ≤ 2F2 then F2 else if v < Vstar then F1 else F2`,
`step v = min Vmax (v + gate v)`.

| theorem | statement | how |
|---|---|---|
| `tas_sum` | the TAS's 30-frame ramp sums to **341** units | `decide` on the measured list |
| `gate_sum` | the same 30 frames under `gate` sum to **369** units | `decide` |
| `l4_tight` | `341 + (696-30)·24 = 16325` | `decide` |
| `l4_last_frame` | `s ≤ 341 → s + (695-30)·24 < 16325` | `omega` |

Consequences:

1. **The last frame is arithmetic, not physics.** Room 4 is `16325` units; with a 341-unit ramp
   and the cap, `696` is met with *zero* margin and `695` falls 24 units short. So L4 reduces
   entirely to "no 30-frame ramp carries more than 341 units".
2. **The scalar gate cannot prove that.** `gate_sum = 369 > 341`: a gate that sees only `$0700`
   promises 28 units more than the TAS can realise in those 30 frames. That is exactly why the
   `l4.py` recurrence hovered 1-2 frames above the TAS: it was allowed to double at `v = 11`
   where the real state cannot.
3. So the 341 needs the extra state — `(v, PlayerFacingDir, Player_MovingDir)`: a reset writes
   `movingdir := facing` (`$b5ba`), which is what makes the next skid a non-skid. The DP is then
   `2 × 24` states per frame, not a sequence in `v`, and `341` should come out of it exactly
   (the pad table's 7680 measured transitions are the evidence; `md` is the missing coordinate).

## 6. The DP, and why it is not closed yet

`tools/endgame/dp84.py` builds the gate table the DP needs by *forcing* the direction bytes and
measuring all 256 pads (`--build`), then runs the 30-frame DP (`--dp`).

Two corrections to §1 worth recording: `PlayerFacingDir` is **`$33`** and `Player_MovingDir` is
**`$45`** (`.cache/smb.asm:116,123`), and in the TAS's own ramp `PlayerFacingDir` stays `0` while
`Player_MovingDir` goes `0 -> 1` at 16720 — the ramp's first two doubled frames are `facing(0) !=
md(0/1)`, and the singles from 16722 on happen with *identical* `(facing, md)` to the doubled
frames, so the friction add alone does not explain them (the reset must land after the add, i.e.
`GetPlayerAnimSpeed` is called later in the frame than `ImposeFriction`).

Measured forced-state table: `Δv = 304` at **every** `s = 0..23`, `152` at `s = 24`. Sound as an
upper bound over direction states, but useless: the 30-frame DP then allows `480` units (TAS
`341`) and the floor collapses to the pure cap bound (`16464 ≥ 16325`).

So the DP cannot be closed with the state `(s, md, facing)` *freely quantised*: the pairs that
double every frame are not reachable, because `facing` is written only by `LRWater` (`$b3aa`) and
`md` only by `SetMoveDir` (`$b14a`) and the `RunningSpeed` crossing. Closing L4 needs that
pad-driven automaton (three writers plus the reset), i.e. transitions `(s, f, md, facing, pad)`
with the ROM's own order of operations — not a measured table with the direction bytes pinned.

Status of L4: **not closed.** Two candidate proofs failed for the same reason (the gate is not a
function of the speed, and the direction state is not free), and §5's arithmetic is ready for
either once the automaton is written.

## 7. Closed: the DP over the three-byte automaton (2026-11-25)

`tools/endgame/model84.py` reduces one room-4 frame to four bytes — `$57` (speed, clamped ≤ 24),
`$0705` (fraction), `$45` (moving dir), `$33` (facing) — with three rules, all measured:

1. a *real* skid (a held direction against the motion at speed < 11) zeroes the speed and the
   frame advances 0: W16720 pad `03` goes 1.1875 → 0;
2. friction is added only when a direction is held, and it is **doubled exactly when the
   frame-start facing differs from the moving direction** — W16720 pad `01` is doubled even
   though the pad *is* the moving direction, because `$33` still holds the previous frame's `3`;
3. the clamp touches `$57` only, so the pair can sit at 24 + f/256, but the level advances by
   `16·$57`.

Fidelity checks:
- `model84.py --check`: **0/30 mismatched frames** against the TAS ramp (pads, speed pair, `$45`,
  `$33` all reproduced);
- `bfs84.py --frames 30` (exhaustive over 8 pads, dedup on the motion state, 890 states at
  frame 30): max Σ`$57` = **341**, the TAS's own value — the ramp is optimal;
- `dp84.py` (all 256 pads from forced direction states) is uselessly loose (Δv = 304 at every
  speed), which is why the automaton, not the forced table, is the right abstraction.

`model84.py --dp`: the 30-frame optimum is **341** and

    695 frames: 16301 units vs room 16325 → SHORT
    696 frames: 16325 units vs room 16325 → OK

so the room-4 leg is 696 frames, exactly the TAS's spend: **L4 closed**.

**Superseded in part by notes/85**, which measures the pipe threshold (`275152 < T <= 275536`, constant `y = 368`) and shows the TAS sits exactly on the automaton's 695-frame maximum of 16301 units without triggering, so the room's requirement is `>= 16302` rather than the circular `16325`.

Machine check: `NesMario/Endgame/L4DP.lean` states the automaton and `dpMax 30 = 341` is proved
by `decide` (86 s build, kernel reduction, no `native_decide`).  Together with `l4_last_frame`
in `NesMario/Endgame/Ramp84.lean` this yields 696 frames for the leg.

Strengthening (same day): the exhaustive BFS was re-run over **all 256 pads** — 905 states at
frame 30, maximum Σ`$57` = **341** again, with a second maximiser ending `…010110`, so the
8-pad alphabet was not hiding anything.  Remaining caveat: the automaton's fidelity is
empirical (30/30 trajectory + single-step checks at W16719–W16737 + the two BFS runs), and the
entry state `(0, 0, md, face)` at 16719 rests on the pipe exit forcing `$57 = $0705 = 0`
(measured, and 95 frames of pipe animation with `s = 0`, but not proved from `EnterSidePipe`).
