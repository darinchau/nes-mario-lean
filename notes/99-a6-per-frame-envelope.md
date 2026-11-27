# Note 99 — A6, formalized to one machine-shaped statement

Status: **spine closed** (`NesMario/Endgame/Envelope.lean`, no `sorry`; axioms used:
`propext`, `Quot.sound` — kernel `decide`, no `native_decide`).

## What A6 was, and what it now is

`Room279.finalRoom_frames_ge_279` consumes

```
hprof : ∀ t, t ≤ 278 → p t ≤ roomEntryX24 + maxDistY.getD t 0
```

and note 96's ledger treated `hprof` as A6. Notes 97/98 established that `hprof` cannot come from a
speed-ceiling profile (two regimes: 278 at best; `Prof.prof24_crosses_278`, and a 25-frame prefix is
unsound by the sweep of note 98). What the DP actually supplies is one row per frame, so this file
fixes A6 in that form:

```
velTab : List Nat                      -- 279 entries, maxDistY's own ramp (Δ / 16)
velTab_ramp                            -- (List.range 279).all (Δ = 16 * velTab k) = true, decide
maxDistY_step k hk                     -- maxDistY[k+1] = maxDistY[k] + 16 * velTab[k]
hprof_of_step_le p hstep h0            -- per-frame ceilings ⟹ hprof      (induction + omega)
finalRoom_frames_ge_279_of_step        -- the 279 rung with A6 stated per frame
```

`velTab_ramp` is the off-by-one guard: the table and its ramp are checked against each other at the
kernel level, which is the failure mode that bit this project twice (`traj[t] ↔ row t-1`, and §7's
prefix length).  `velTab.getD 278 0 = 40`, `velTab.length = 279`.

So **A6 is now exactly**:

> `hstep : ∀ t ≤ 278, p (t+1) ≤ p t + 16 * velTab[t]`
> for every trajectory `p` of the machine (with `p 0 ≤ roomEntryX24`, which is A1).

That is one inequality per frame, with the right-hand side already a kernel-checked table — i.e.
the shape a DP over the abstract state emits, with nothing left to argue about the arithmetic.

## Why this is the *right* statement (and not just a restatement)

Three facts from this round's sweeps pin it:

1. **A coarser ceiling fails on the left.**  Any profile that caps `|V| ≤ 24` for the prefix and
   `≤ 40` afterwards crosses the gate at 278 at best (note 98), and the best *sound* prefix is 20
   frames (all runs) — 277.  So `hstep` cannot be weakened to a regime statement.
2. **A free mode schedule fails on the right.**  Allowing ground/air per frame freely gives 277
   (note 96 §21 `any16`), because airborne frames are capped at 24 and the tight path needs the
   ground cap of 40 from `t = 33` on.  So `hstep` must come from a DP that is restricted to
   *physically possible* mode schedules — exactly what `Vertical.lean` (A3) computes.
3. **The restriction has to be sound in one direction only.**  `Reach_floor_mono` /
   `stepOn_mono`: more standable cells can only add reachable states, so a DP run over the room's
   real floor *dominates* any run over a subset.  That makes A4 (the floor) a data obligation —
   verify cell by cell that the DP's floor is contained in the room's — rather than a modelling
   assumption.

## What remains, in dependency order

| # | obligation | shape | tool |
|---|---|---|---|
| A6a | the per-frame ceiling `hstep` | DP over `(V, mf, y, vy, ymf, ydum, k, flags)`; per-frame max of `16·speed` equals `velTab` | `ramp_y.py` (y-aware DP) → Lean `decide`/table, same pattern as `velTab_ramp` |
| A4 | the floor the DP uses is the room's floor | data: standable cells from `Block_Buffer` / the area parser | `floor_lab.py` (`floor_from_buffer`), the 11 segments of note 96 §6 |
| A1 | `p 0 = roomEntryX24`, `speed 0 = 0`, `y = 144` | entrance routine `$9131`/`EntrMode2` + `Handoff.lean` rung | `Bounds/Handoff.lean` (HANDRUNG_PROVEN) + `Axe.lean` |
| A5 | the gate column | already `Axe.axeColumn_necessary`; needs the `$07e5` write audited | `Axe.lean`, note 96 §14 |

A6a is the only piece that is research, not bookkeeping: it must reproduce `maxDistY` exactly, not
merely dominate it, because `maxDistY 278 = 166544` is *attained* by the TAS (note 96 §14) and there
are only 112 subpixels of slack to the gate.  The sweeps in this round show the slack per frame is
~0.4 subpixels, which is why every one of the 279 rows is load-bearing.
