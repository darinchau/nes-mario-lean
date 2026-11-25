# 64 — Index liveness: the jump tables are never left (page-0 liveness, reframed)

Status: measured + reframed. Artifacts: `tools/cynes_trace/pc_audit.cpp` (`AUDIT_HIST`),
`tools/dispatch_hist.py`, `tools/page0_provenance.py`, `tools/guard_census.py` (corrected §3).
Commits on `feature/noace-rampcs`.

## 1. The reduction: a RAM successor needs an off-table read

Every RAM successor comes from `jmp ($0006)` with `$07 = $00` (note 60 §2). `$06:$07` is
published from the `.dd2` pair at `base + (2A+1)` / `base + (2A+2)` (note 55 §3), where `base` is
the dispatch `jsr`'s third byte. An **in-table** index reads an entry the assembler emitted, i.e.
a routine label in `$8000-$FFFF`; therefore

> `A < len(site)  ⟹  target(A) ∈ $8000-$FFFF`.

This is the whole reason the page-0 question is a *liveness* question: a page-0 (or page-1)
successor can only come from an index that ran past the end of its table. So "no ACE" is
equivalent to

> **in-table invariant**: at every dispatch, `A ≤ len(site) - 1`.

That is a much better obligation than "prove 42 addresses are dead": it is one inequality per
site, it is checkable against the index's source (guard, loop bound, or variable range), and it
explains why the TAS never leaves ROM.

## 2. Measured envelope on the 4:54.032 TAS

`AUDIT_HIST` records the accumulator at every `jsr JumpEngine` (the dispatch value `A`).
Full run: 17,868 frames, 171,367,607 instructions, `min_pc=$8000 max_pc=$F90C`, `ram=0 io=0`,
**`offmap=0` against the real 10,701-start map** (`tools/pc_map.py`), so `S` holds — no dispatch
in this run executed a mid-instruction byte.

| site | index | table len | observed max `A` | headroom `len-1-A` |
|---|---|---|---|---|
| `$8215` | `OperMode` | 4 | 2 | 1 |
| `$8234` | `OperMode_Task` | 4 | 3 | **0** |
| `$83A3` | `OperMode_Task` | 5 | 0 | 4 |
| `$856A` | `ScreenRoutineTask` | 15 | 14 | **0** |
| `$921B` | `OperMode_Task` | 3 | *never dispatched* | — |
| `$92C8` | `AreaParserTaskNum-1` | 8 | 7 | **0** |
| `$9664` | `$00+$07` scratch | 47 | 46 | **0** |
| `$9743` | `AreaStyle` | 5 | 2 | 2 |
| `$AEDF` | `OperMode_Task` | 4 | 3 | **0** |
| `$B04C` | `GameEngineSubroutine` | 13 | 8 | 4 |
| `$B34E` | `Y` (climb/slide) | 4 | 3 | **0** |
| `$BDBD` | block number | 9 | 8 | **0** |
| `$C27F` | stale `Y` (see §3) | 55 | 52 | 2 |
| `$C7A8` | `Enemy_ID-$12` | 8 | 3 | 4 |
| `$C88F` | `Enemy_ID-$14` | 34 | 32 | 1 |
| `$C907` | `Enemy_ID,x` | 21 | 20 | **0** |
| `$C987` | enemy slot `$24-$1C` | 7 | 4 | 2 |
| `$D2E5` | `StarFlagTaskControl` | 5 | 4 | **0** |

**Every dispatched site stayed inside its table** (150 distinct `A` values over 17 sites), and 9
of the 17 reach exactly `len-1` — the game uses its tables to the last entry, which is why an
off-by-one guard (`$D2E5`) is the natural place to look for a bug. `$921B` never dispatched at
all: a dead site for this route (call-graph item).

## 3. Correction: `$C27F`'s guard does not bound `A`

`CheckpointEnemyID` reads `cmp #$15` @ `$C26E`, `bcs InitEnemyRoutines` @ `$C270`. The label
`InitEnemyRoutines` **is** the `jsr JumpEngine` at `$C27F`, so the branch skips `tay` @ `$C272`
and the dispatch value is the *stale* `Y`, not `Enemy_ID`. The census entry claiming
`A ≤ $14` was therefore wrong; it is corrected in `tools/guard_census.py` (no static bound,
measured envelope `≤ 52`). Consequences, all regenerated and machine-checked:

- code-bounded sites: **2/18** (`$92C8 ≤ 7`, `$D2E5 ≤ 4`), not 3;
- reachable RAM successors: 288 → **294** addresses, page split `53/30/24/28/38/12/36/73`;
- page-0 residue: **42** distinct residuals (99 `(site, A)` pairs); page-1: 22 (44 pairs).
  (`page0_provenance.py` prints the provenance; distinct `pc` vs residual difference is the
  `$0800` mirror.)

Superseded numbers: note 60 §4b ("3/18", "599→480", "333→288", "52/29") and note 63 §9 /
README ("52 addresses, 21 distinct zero-page values") — use §2/§3 above.

## 4. What is left of page-0 liveness

Only the in-table invariant per site, and only where the index is not already bounded:

1. **guards** — `$92C8` (`maxA 7 ≤ 7`) and `$D2E5` (`maxA 4 ≤ 4`): done, already Lean
   (`sXXXX_maxA`, `sXXXX_reachIdx`, `sXXXX_reach_iff`).
2. **loop bounds** — `$92C8` is the model: `ldy #$08` + `dey` before the `jsr`.
   `$856A`/`$B34E`/`$BDBD` need the same treatment (counter or state variable written only in
   identified ranges).
3. **variable ranges** — the `Enemy_ID` sites (`$C7A8`, `$C88F`, `$C907`) need
   `Enemy_ID,x ≤ $12/$14/…` from the enemy-spawn writers; `$C27F` needs a bound on stale `Y`;
   `$9664` needs the `$00+$07` scratch range.
4. **call graph** — the next requested item: which routines can reach these 12 writers, as a
   verified call graph rather than a grep.

The benchmark TAS that executes all but 206 instructions (m00916) is the right cross-check for
§2's "every dispatched site stayed in-table" claim: if its coverage includes a dispatch with
`A ≥ len`, the invariant is empirically false for some route.

## 5. Coverage benchmark: 4.41 billion instructions, still in-table

The community coverage TAS `smb1_206remaining` (BizHawk `.bk2`, NesHawk, 457,902 frames; it
executes all but 206 of the ROM's instructions over a tour of the game) is the strongest
independent falsifier available for §1-2. Audited in full with the real start map:

| metric | value |
|---|---|
| frames / instructions | 457,902 / **4,413,287,872** |
| `min_pc` / `max_pc` | `$8000` / `$F90C` |
| `ram` / `io` / `offmap` violations | **0 / 0 / 0** |
| sites dispatched | 15 of 18 (not `$83A3`, `$9743`, `$C7A8`) |
| distinct dispatch values | 94 (vs 150 in the 4:54.032 TAS) |
| **off-table dispatch values** | **0** |

Two things this changes. `$921B` is **not** dead: it dispatches with `max A = 2 = len-1` here, so
§2's "never dispatched" was route-specific, not a property of the ROM. And the in-table invariant
now survives 4.58 billion instructions of two very different input streams, including a tour that
reaches almost every code path, with `ram=0` and `offmap=0` throughout.

What it does *not* do: 94+150 distinct `A` values out of 2304 slots is still sparse, so §1's
invariant remains **measured**, not proved. That is the point of the call-graph work: the
dispatch value is only unconstrained where its index source is unconstrained, and the index
sources are a finite set of writers reachable through a finite set of direct calls.
