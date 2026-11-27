# 101 — Room 4's 30-frame ramp constant `341`, machine-checked

Deliverable of the `$0400`-in-room-4 work package ([90](90-vram-0400-room4.md) framed it;
[85](85-room4-frame-closed.md) uses the constant; [70](70-l4-skid-gate.md) produced it).
Written 2026-… in the `8-4-room-4-scan` worktree.

**Verdict.** `Σ $57 ≤ 341` over *any* 30 frames starting from `entry`, in the
controller-independent model of `NesMario/Endgame/Room4WaterStep.lean`, over **all** inputs
(arbitrary pad byte, collision mask, ground/swim, L/R suppression, post-move arrest, idle).
`341` is also **attained**, so it cannot be lowered.  The bound is kernel-checked except for
two explicit escape hatches, both of which appear in `#print axioms`: one `native_decide`
(the table's numeric evaluation) and `bv_decide` (the 9-bit input quotient).  Horizons other
than 30 are Python-only (see §5).

File: **`NesMario/Endgame/Room4Ramp.lean`** (378 lines, namespace `NesMario.Room4Ramp`),
script: **`tools/endgame/room4_ramp.py`**.  `notes/README.md` untouched by me — the row was
added by the integrator.

## 1. Exact statements

```lean
-- the trajectory with the accumulated sum (a `Prefix` plus the Σ $57 it charges)
inductive Ramp : Nat → Motion → Nat → Prop
  | start : Ramp 0 entry 0
  | next  : Ramp n a s → (u : Input) → Ramp (n + 1) (update a u) (s + cost a u)

theorem ramp_toPrefix   {n a s} (h : Ramp n a s) : Prefix n a
theorem prefix_toRamp   {n a}   (h : Prefix n a) : ∃ s, Ramp n a s

-- the input quotient: pad matters through `pad &&& 3` and `pad &&& 127 != 0`, the collision
-- byte through `lr &&& collision`
def canon (u : Input) : Input :=
  ⟨(u.pad &&& 3) ||| (if (u.pad &&& 127) != 0 then 4 else 0),
   (u.pad &&& 3) &&& u.collision, u.ground, u.suppress, u.arrest, false⟩
theorem canon_spec (a : Motion) (u : Input) (h : u.idle = false) : update a (canon u) = update a u
theorem canon_mem  (u : Input) : canon u ∈ inputs          -- `inputs` = 256 canonical inputs
theorem exists_mem_inputs (a : Motion) (u : Input) :
    (u.idle = true ∧ cost a u = vint a) ∨
      ∃ k ∈ inputs, update a k = update a u ∧ cost a k = cost a u
theorem update_of_idle {u : Input} (h : u.idle = true) (x : Motion) : update x u = x

-- the table
def layer : Nat → List St                                   -- St = Motion × Nat
def layerMax (S : List St) : Nat
def rampBound (n : Nat) : Nat := layerMax (layer n)

theorem stepT_dom   (S : List St) : ∀ x ∈ S.flatMap succs, Dom (stepT S) x
theorem layer_dom   {n a s} (h : Ramp n a s) : ∃ q ∈ layer n, q.1 = a ∧ s ≤ q.2
theorem ramp_le_rampBound {n a s} (h : Ramp n a s) : s ≤ rampBound n

-- the two numbers
theorem rampBound_30 : rampBound 30 = 341                       -- native_decide
theorem ramp_30 {a : Motion} {s : Nat} (h : Ramp 30 a s) : s ≤ 341

-- attainment (kernel `decide` on a concrete 30-pad list)
def witness : List Input                                        -- the sequence in §4
def runTrail (us : List Input) (p : St) : St
theorem ramp_341_attained  : Ramp 30 (runTrail witness (entry, 0)).1 341
theorem ramp_341_attained' : ∃ a s, Ramp 30 a s ∧ s = 341 ∧ s ≤ 341
```

`cost a u = (v (update a u)).toNat / 256` — the *level's* charge, i.e. `$57` after the frame,
negative cut to `0`, exactly what `dx24 = 16·$57` integrates.  `vint`, `cost`, `hi`, `frac`,
`abs8` are local to this file; `Motion`, `Input`, `update`, `entry`, `Inv`, `Prefix` and
`v`/`c` are `Room4WaterStep`'s, unmodified.

## 2. Method

Three layers, each a separate obligation:

1. **Input quotient (9 bits, 256 entries).**  `update` reads `u.pad` only through
   `pad &&& 3` and `pad &&& 127 != 0`, and `u.collision` only through `lr &&& collision`
   (`lr = 0` when suppressed).  `canon` packs those nine bits into one byte pair and
   `canon_spec` proves the frame is unchanged (`bv_decide`, three byte lemmas: the pad's low
   two bits, the "low bits set" flag, and `lr &&& (raw &&& coll) = lr &&& coll`).
   `canon_mem` + `mem_inputs_of` show `canon u ∈ inputs` (256 = 8 pad × 4 mask × 8 flags,
   `idle` forced `false`).  The dropped `idle` case is *searched*, not assumed: `idle` is a
   state-preserving, zero-`$57` self-loop (`update_of_idle`, `cost a u = vint a`), and
   `succs` carries that stay edge explicitly, so `exists_mem_inputs` loses nothing.
2. **Table DP.**  `layer 0 = [(entry, 0)]`, `layer (n+1) = stepT (layer n)` where
   `stepT` folds `succs` into a table that keeps, per state, only the best sum
   (`addEntry` + `Dom`).  `stepT_dom` (kernel-only) says one step dominates every one-step
   extension; `layer_dom` lifts it to whole trajectories by induction on `Ramp`, keeping the
   inductive hypothesis "matched state for state, sum at least as large".  The consequence
   `ramp_le_rampBound` is *arithmetic-free*: the only numeric statement left in the whole
   development is `rampBound 30 = 341`.
3. **Attainment.**  `witness` is the 30-pad sequence found by
   `tools/endgame/room4_ramp.py`; `ramp_runTrail` turns it into a `Ramp`, and two kernel
   `decide`s (`witness.length = 30`, `(runTrail witness (entry,0)).2 = 341`) close it.

No relaxation of `update` anywhere: the DP's transition *is* `Room4WaterStep.update`, and the
only abstraction is the claim that the 256-entry alphabet loses no frame (proved, `bv_decide`).

## 3. Axiom ledger (`lake env lean` on `#print axioms`, `.cache/ax.lean`)

| theorem | axioms |
|---|---|
| `ramp_341_attained`, `stepT_dom` | `propext, Classical.choice, Quot.sound` |
| `rampBound_30` | + `rampBound_30._native.native_decide.ax_1_1` (`Lean.ofReduceBool`) |
| `canon_spec`, `canon_pad_lt`, `canon_coll_lt`, `canon_mem`, `exists_mem_inputs` | + `canon_*._native.bv_decide.ax_1_6`, `…_1_11`, `canon_spec._native.bv_decide.ax_1_16` (bit-blaster certificates) |
| `ramp_30`, `ramp_le_rampBound`, `layer_dom`, `ramp_341_attained'` | both families, inherited |

No `sorry`, no `axiom` declaration.  **`by decide` cannot do the table**: at `n = 4` the
kernel already reports `maximum recursion depth has been reached`, and with
`set_option maxRecDepth 400000` it dies on the 200000-heartbeat `whnf` limit (22 s, unfinished).
So the table's evaluation is `native_decide` and `Lean.ofReduceBool` is in `ramp_30`'s axiom
list — that is the price of the 341, stated rather than hidden.

Build cost (measured this session):

```
lake build NesMario.Endgame.Room4Ramp      # 438 s, Build completed successfully (33 jobs)
lake env lean NesMario/Endgame/Room4Ramp.lean   # 8 m 46 s, exit 0
```

Almost all of it is the single `native_decide` (30 layers, 4344 states at `n = 30`).

## 4. The witness (341 attained)

From `entry`, 30 frames, `(pad, collision, ground, suppress, arrest, idle)`:
`(3,1)` then 16×`(1,1)`, then 9×`(3,1)`, then `(1,1) (3,1) (1,1) (0,0)`, all flags false;
final state `sf = 6232`, `abs = 24`, `face = 1`, `dir = 1`, `running = 0`.  The pattern is
the lookahead loop of `notes/70`/[85]: hold `$57 = 16` while the subpixel jitters (mod 208),
alternating `pad = 1` (face stays 1, single adder) with `pad = 3` (face becomes 3, double
adder) to keep `$57` at 16 instead of dropping to 0 every four frames.

## 5. Horizons other than 30 (Python only)

`tools/endgame/room4_ramp.py` is a bit-for-bit transcription of `update`/`cost` and runs the
same exact layer DP (no relaxation).  `max Σ $57` for `n = 0…42`:

```
  0   1   2   3   4   5   6   7   8   9  10  11  12  13  14  15  16  17  18  19  20
  0   1   3   5   8  12  16  21  26  32  39  46  54  62  71  81  91 102 113 126 140

 21  22  23  24  25  26  27  28  29  30  31  32  33  34  35  36  37  38  39  40  41  42
155 171 188 207 227 248 270 293 317 341 365 389 413 437 461 485 509 533 557 581 605 629
```

* `n = 30` gives `341`, matching the machine-checked `rampBound_30` — the Python replica and
  the Lean DP agree at the horizon that matters (two independent implementations; an earlier
  `tools/endgame/ramp96.py` mirror, since removed as a duplicate, agreed on the whole table and
  on the state counts).
* From `n = 30` on the increments are exactly `24`/frame: the ramp saturates at `Σ = 341` and
  the pure `$57 ≤ 24` cap takes over, which is precisely the `341 + 24·(N−30)` shape that
  `notes/85` assumed.  So `n = 42` is `341 + 24·12 = 621`… except the table says `629`
  (one extra frame of ramp is charged: `Σ(30) = 341` is the sum over the first 30 frames, so
  `Σ(42) = 341 + 24·12 = 629` ✓).
* State counts: 4344 at `n = 30`, 8930 at `n = 42` — the DP is exact, not sampled.

Not in Lean: the intermediate horizons.  Each `native_decide` recomputes from scratch (no
sharing between declarations), and the cost is superlinear in the table size, so a
`rampTable : List Nat` for `n ≤ 42` in one fold is estimated at ≥ 30 min of build time.  The
shape is ready (`List.range 43` fold over `layer`), it is a build-time decision, not a proof
obligation.

## 6. Effect on the 695-frame margin

`NesMario/Endgame/Room4.lean` charges `16301 = 341 + 665·24` at 695 frames and
`16325 = 341 + 666·24` at 696, with a 1–3 unit (16–48 `subx24`) margin.  Before this note the
`341` was the one *measured* constant in that chain (`tools/endgame/l4.py --bound`, a Python
fixed point) — the tightest assumption of the room-4 optimality argument.  It is now:
`ramp_30 : Ramp 30 a s → s ≤ 341`, over every input sequence, plus attainment.

Caveats, stated precisely:

* `Room4.lean` still hard-codes `341`; I did not edit it.  Wiring it in is an import plus
  replacing the literal by `Room4Ramp.ramp_30`-derived data — a mechanical change left to the
  integrator (the file is outside this worktree's writable scope).
* The residual premises of the room-4 bound are therefore **not** numeric any more:
  (i) the model-fidelity premise `Prefix n a` (that the ROM's room-4 frames are a
  `Room4WaterStep` trajectory — the `hprefix`-style hypothesis of the `Room4` lemmas), and
  (ii) the pipe-contact threshold `x24 ≥ 275536` of `Endgame/L4DP.lean`.
* One line: **the 695-frame margin no longer rests on a Python estimate of the ramp — `341`
  is a theorem about `update`, and it is tight.**

## 7. What remains assumed / known gaps

* `Lean.ofReduceBool` (the single `native_decide`) is trusted-but-unproved, as is standard for
  this repo (`notes/84` records the convention: kernel `decide` where it terminates).
* `bv_decide`'s certificate axioms are in `canon_spec`, `canon_pad_lt`, `canon_coll_lt` (hence
  in everything).  Replacing them with explicit byte case-bashes (`Nat`-level `decide` over 8×4
  pad/mask values) is mechanical if a future gate forbids `bv_decide` outright.
* The 256-entry alphabet is *sound* (proved), not merely plausible: this is the step that
  `notes/90` §3 guessed would be hard, and it is the reason the Lean DP is feasible at all.
* `Prefix 30` vs `Ramp 30`: the theorem is stated on `Ramp` (the Σ-carrying trajectory) and
  `prefix_toRamp`/`ramp_toPrefix` show the two are the same relation up to the existential, so
  every 30-frame `Prefix` trajectory is covered.

## 8. Reproduction

```bash
cd <repo root>
PYTHONUTF8=1 python tools/endgame/room4_ramp.py          # table, witness, replay check
lake build NesMario.Endgame.Room4Ramp                     # ~7-9 min (the native_decide)
lake env lean .cache/ax.lean                             # the #print axioms ledger of §3
```

`.cache/ax.lean` is the trivial file of `#print axioms` lines for the theorems named in §3;
it is generated on demand and not committed.
