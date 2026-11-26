# 65 — Call graph of the `$06`/`$07` writers (block granularity)

Goal: the half of `hcov` that says "these writer blocks are only entered from these places",
as an enumerable relation rather than a grep.

## Method (and the two wrong versions)

`tools/callgraph.py` extracts a transfer relation from `.cache/smb.txt`:

| version | nodes | verdict |
|---|---|---|
| v1: nearest preceding label | 1,808 labels | **wrong** — a routine with several entry labels is split, and interior branches look like call edges (`ChkRow14@$95B3` reported as a *caller* of `DecodeAreaData`'s own store) |
| v2: label at the target address | 1,644 labels | **wrong in the other direction** — jump tables target *unlabelled* block starts (`$9743` → `$9778`, while the writer sits at `$977B`; `$9664` → `$9806` vs `CastleObject@$9809`), so five writer blocks reported *no* dispatch entry |
| v3: **blocks** (this note) | 585 blocks | consistent: dispatch targets land on block starts by construction |

Block structure comes from the listing's own layout: labels are printed in the column between the
hex bytes and the mnemonic (or on their own indented, colon-less line, which binds to the next
addressed line — instruction *or* data directive).  A block ends at a control-flow terminator
(`rts`/`rti`/`jmp`); a labelled address after a terminator opens the next block, and any other
label is an alias of the block that contains it.  Because every block start follows a terminator
there are no fall-through gaps in the relation.

Edges: `jsr`/`jmp`/`b??` with a label operand (2,437 transfers), plus the 18 `jsr JumpEngine`
sites expanded through their tables (`tools/jumpengine_tables.py`), 167 dispatch edges.  `jmp ($0006)`
is the ROM's only indirect transfer, so direct + dispatch is complete modulo interrupts; the
hardware roots are `Start@$8000`, `NonMaskableInterrupt@$8082` and the BRK vector target
`$FFF0` (which, per note 55, lies inside `LoadWaterEventMusEnvData@$F909` — data, not a routine).

## Result

- 10,701 instructions, 585 blocks, 2,437 direct transfers, 167 dispatch edges, 3 roots.
- **Exactly one** block in the ROM has no entry of either kind: `unref_e392@$E392`.
- 29 blocks own a `$06`/`$07` store site, and every one of them has at least one entry.  Only
  `MushroomLedge@$9778` is entered *solely* by dispatch (0 direct callers, 1 table entry from
  `AreaStyleObject@$9740`).
- The five writers that looked unreachable at label granularity are all reachable:
  `CastleObject@$9806` (`$9664`), `ExitPipe@$98AB` (`$9664`), `MushroomLedge@$9778` (`$9743`),
  `BrickWithCoins@$9B14` (`$9664`), `RenderAreaGraphics@$88AE` (`$92C8`).

Machine-checked in `NesMario/Bounds/CallGraph.lean` (generated, 585 nodes):

| theorem | statement |
|---|---|
| `callers_closed` | every callee in `callers` is itself a node |
| `callers_len` | `585` |
| `noEntry_iff_fin` | `∀ b ∈ names`, `noEntry.contains b ↔` no caller ∧ no dispatch entry ∧ not a root |
| `noEntry_len` | `1` (`unref_e392@$E392`) |
| `writerNodes_len` | `29` |

## Composition with the dispatch tables (`NesMario/Bounds/WriterEntry.lean`)

`tools/callgraph_lean.py` intersects the two relations: for every writer block and every `jsr
JumpEngine` site it enumerates the `A` values whose successor lands inside that block, and proves
each enumeration by `decide` over `List.finRange 128` (32 theorems, e.g. `entry_MushroomLedge_9778_9743`).

| quantity | value |
|---|---|
| (writer block, site) pairs with any dispatch entry | 32 |
| **off-table** entries (`A >= table length`) landing inside a writer block | **44** |
| sites supplying off-table entries | `$C27F`, `$C7A8`, `$C88F`, `$C907`, `$C987`, `$B04C`, `$B34E`, `$9664` |

Those 44 pairs are the precise answer to "what does a garbage index buy an attacker here": it does
not leave ROM, but it enters a `$06`/`$07`-owning block at a wrong `A`.  Three clusters matter:

- `$C27F` (stale `Y`, unbounded): `A = 59..117` lands in `TerMTile@$947E` and `DecodeAreaData@$9595`.
- `$C7A8`/`$C88F`/`$C907`/`$C987` (Enemy_ID-derived): `A = 31..123` lands in `ProcFirebar`,
  `TerMTile`, and `JumpEngine@$8E04` itself — i.e. a wild dispatch *republishing* `$06`/`$07`.
- `$B04C`/`$B34E`/`$9664`: `A = 83..93` lands in `RenderAreaGraphics@$88AE` / `TerMTile`.

`unref_e392@$E392` is confirmed dead by the listing's own annotation (`;supposedly used once`,
`;probably used in early...`), i.e. the one unentered block is a legacy stub that jumps to
`ResJmpM` — no hidden entry.

## What this does *not* do

It does not give dominance for any single writer, because "reachable by the relation" is not
"executed with a reachable index".  The remaining step for `hcov` is to compose this relation with
the index bounds of note 64: a writer block is only dangerous if an entry exists **and** the
entering dispatch index is off-table.  The 44 off-table pairs above are exactly that composition,
but they are *possibilities*, not reachable states: each needs its site's index to be unbounded,
which is what note 64's guard census decides per site (2/18 bounded today).

Lesson recorded: a call graph for this ROM must be at block granularity; both label-level variants
produced confidently wrong answers (`0 callers` for routines that a jump table enters).

## Validated against a real run

`tools/cynes_trace/pc_audit.cpp` now records a per-address coverage bitmap (`AUDIT_COVER=path`,
one byte per ROM address) and `tools/cover_check.py` compares it with the relation: mark every
block that executed, close the relation forward from the three roots (direct transfers *and*
branches, plus the 18 dispatch tables), and count executed blocks outside the closure.

4:54.032 TAS (`happylee_4m54_032_official.fm2`, 17,868 frames, 171,367,607 instructions):
`COVER marks=8240`, `blocks=585 executed=477 predicted=584 executed_not_predicted=0`,
`writers=29 executed=29`.

So the extractor's closure already contains every block this route executes, and it predicts all
585 blocks except `unref_e392@$E392` — the same single no-entry block the certificates find,
independently derived.  Note the asymmetry: `predicted=584` is *not* evidence that the relation has
no false edges (it may over-approximate); it is evidence for no *missing* edges on this run, which is
what `noEntry` claims require.

### Transition-level check

Not just presence: `pc_audit` also records every *non-fall-through* pc change
(`AUDIT_NEXT=.cache/nxt.bin` from `tools/next_map.py`, `AUDIT_XFERS=path`, one uint32
`from << 16 | to` per distinct transfer), and `tools/xfer_check.py` classifies each record against
the relation:

```
transfers=2421 intra=738 edge=958 return=603 dispatch=121 interrupt=1 unknown=0
```

- `edge` — the `(block, block)` pair is a `jsr`/`jmp`/branch edge in the relation (958)
- `dispatch` — a `jmp ($0006)` whose target block is an enumerated table entry (121)
- `return` — `rts`/`rti`/`brk`; returns land at *call site + 3*, i.e. inside the caller block, so
  they are structurally not block-start edges (603)
- `intra` — branch within one block (738)
- `interrupt` — entry into `NonMaskableInterrupt@$8082` (1)

`unknown=0` and the tool exits 4 if any record is unexplained, so it can gate further work.  This
is a real test of the relation, not of its closure: an invented or missing edge would show up as an
unclassified transfer or as a `dispatch` landing outside the enumerated targets.

Still open: the same check over the 4.41-billion-instruction benchmark (457,902 frames, 94 dispatch
values, all in-table).

### Second test bed: the coverage benchmark

`smb1_206remaining.bk2` (457,902 frames, 4,413,287,872 instructions, 19 resets) re-run with the same
instrumentation:

```
AUDIT frames=457902 instr=4413287872 min_pc=8000 max_pc=F90C ram=0 io=0 offmap=0
COVER marks=6302
XFERS n=1807
cover_check: blocks=585 executed=389 predicted=584 executed_not_predicted=0  writers=21/29
xfer_check : transfers=1807 intra=576 edge=716 return=433 dispatch=81 interrupt=1 unknown=0
```

So the relation holds on both beds with no missing edge: 0 unexplained executed blocks and 0
unexplained transfers, over 1,807 distinct transitions and 389 executed blocks. The two movies
exercise *different* halves of the ROM — the 4:54 route executes 477 blocks and all 29 writer blocks,
the benchmark only 389 blocks and 21 writers — which is why both are worth keeping.
