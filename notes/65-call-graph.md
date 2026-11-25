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

## What this does *not* do

It does not give dominance for any single writer, because "reachable by the relation" is not
"executed with a reachable index".  The remaining step for `hcov` is to compose this relation with
the index bounds of note 64: a writer block is only dangerous if an entry exists **and** the
entering dispatch index is off-table.  For the 29 writer blocks the interesting case is the one
with a dispatch entry and no direct caller (`MushroomLedge@$9778`, entered by `AreaStyleObject@$9740`,
whose table is 5 entries).

Lesson recorded: a call graph for this ROM must be at block granularity; both label-level variants
produced confidently wrong answers (`0 callers` for routines that a jump table enters).
