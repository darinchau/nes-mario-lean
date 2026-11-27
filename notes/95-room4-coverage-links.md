# 95 — Closing `bounds_of_paths`: the bus layer and the `$b51c` rows

*Follow-up to `notes/93-room4-machine-to-run.md` and `notes/94-room4-water-paths.md`. User asked
(m00704): "please try to close the bounds_of_paths condition" — i.e. discharge the frame-level
`paths` hypothesis that `Room4WaterStep.bounds_of_paths` still assumes.*

Two new links are now machine-checked. The remaining obligation is stated precisely in §4.

---

## 1. The `paths` hypothesis, restated as three conjuncts

`bounds_of_paths` needs, for every frame `t` of the room,

```
∃ u, project (m (t+1)) = update (project (m t)) u
```

That is the conjunction of three independent statements about the machine trace `m`:

| # | conjunct | status |
|---|---|---|
| (i) | **write side**: the five projected bytes change only through a CPU store whose effective address is that byte (`$0400`-style aliases, PPU/VRAM, APU, OAM DMA excluded) | **proved** — §2 |
| (ii) | **row side**: the movement arithmetic that runs is the water walk/swim row of `$b51c` (friction 152, cap 24/16), not rows 0/2/3 | **proved from guards** — §3 |
| (iii) | **dispatch side**: every room frame's control reaches `PlayerCtrlRoutine → PlayerMovementSubs → {OnGround, JumpSwim, Falling}Sub`, and no other routine writes the five bytes | **open** — §4 |

## 2. Write side: `NesMario/Proofs/CpuRam.lean` (new, builds clean)

RAM frame rules for the whole bus, so that nothing outside the CPU store path can move a
projected byte:

```lean
@[simp] theorem Ppu.tick_ram   (n : Nes)                  : (tick n).ram = n.ram
@[simp] theorem Ppu.regRead_ram (n) (r)                   : (regRead n r).1.ram = n.ram
@[simp] theorem Ppu.regWrite_ram (n) (r) (v)              : (regWrite n r v).ram = n.ram
@[simp] theorem readCpu_ram  (n) (a)                      : (readCpu n a).1.ram = n.ram
@[simp] theorem writeCpu_ram (n) (a) (v) :
    (writeCpu n a v).ram = if a < 0x2000 then n.ram.set! (a &&& 0x7FF).toNat v else n.ram
@[simp] theorem rawRead_ram  (n) (a)                      : (rawRead n a).1.ram = n.ram
@[simp] theorem dma_ram      (n)                          : (dma n).ram = n.ram
```

`tick_ram` covers every dot path (`tickWrap`/`tickNoWrap`, `dotVisible`, `dotPrerender`,
`decayStep`, the `(241,1)` latch); `dma_ram` covers the 256-cycle OAM DMA loop
(`dmaLoop` by induction on the remaining cycles). Consequences:

* PPU register reads/writes, the sprite DMA, the APU tick and the dummy/poll cycles **cannot**
  change internal RAM; VRAM/OAM effects are invisible to `project`.
* The only way a projected byte moves is a CPU store to `a &&& 0x7FF`, i.e. to the byte
  itself (mirroring included).
* This retires the audit's `$0400 ≠ $0705` finding as a threat to the projection: the
  positional accumulator `$0400` is written only by the object-carry store `$bf34`, which
  writes `$0400` and not `$0705`; nothing VRAM- or DMA-shaped can write either.

Trust: `#print axioms` on all of them reports only `propext, Classical.choice, Quot.sound`
(no native decision procedures are used in this file).

## 3. Row side: `NesMario/Endgame/Room4XPhysics.lean` (new, builds clean)

`X_Physics` (`$b51c`) chooses two rows before friction:

* cap row `y` → `MaxLeftXSpdData $b440 = d8 e8 f0` (`-40,-24,-16`),
  `MaxRightXSpdData $b443 = 28 18 10` (`40,24,16`), overridden by `$b446 = 0c` (`12`) when
  `GameEngineSubroutine = 7`;
* friction row `$00` → `FrictionData $b447 = e4 98 d0` (`228,152,208`).

`y` is `2` on the ground in water (`$b52d`/`$b52e`/`$b545`), `0` when airborne with
`$0700 ≥ 25` (`$b527`), else `1`; `$00` is `0` only in that same airborne-fast case, `2` only
when `RunningSpeed ≠ 0` or `$0700 ≥ 33` (`$b548`/`$b54d`/`$b554`), else `1`. The file models
the selection (`capRow`, `fricRow`, `capOf`, `fricOf`, `Guarded`) and proves

```lean
theorem guarded_rows {r : RowData} (h : Guarded r) :
    fricRow r = 1 ∧ fricOf r = 152 ∧ (capRow r = 1 ∨ capRow r = 2) ∧ capOf r ≤ 24
theorem capOf_guarded {r : RowData} (h : Guarded r) :
    capOf r = if r.state && r.water then 16 else 24
theorem guarded_friction_forms {r : RowData} (h : Guarded r) :
    fricOf r = 152 ∧ (capOf r = 16 ∨ capOf r = 24)
```

with `Guarded r := r.ab.toNat ≤ 24 ∧ r.running = 0 ∧ r.ges.toNat = 8` — exactly the invariant
the room entry supplies (`$0700 ≤ 24`, `$0703 = 0`, `GES = 8`). So rows `0` (friction 228,
cap ±40) and `3` (cap 12) are excluded **by the guards**, not by non-exercise, and the cap row
is the model's `ground` flag with `cap ≤ 24`. The three rows the audit flagged as unmodelled
(`$070e` jumpspring early return, rows 0/2/3, unprojected `$0400`) are therefore: unreachable
by guard (rows), harmless by §2 (`$0400`), and still open only as a *dispatch* question
(`$070e`, §4).

Axioms: `propext, Quot.sound` on all three theorems.

**Bridge still syntactic.** What the room bound consumes is not the table values but the
step *function*: the ROM's step with rows `(friction 152, cap 16/24)` is `update` itself. That
step-equality (`rowUpdate r a u = update a u` for guarded, invariant data) is true but was
resisted by the syntactic shape of the `Id.run do` bodies — `bv_decide` covers BitVec
hypotheses but the goal there is a record equality inside `pure`, so it needs a hand-written
`Motion.ext` bridge rather than a decision procedure. It is a formalisation chore, not a
mathematical gap: the arithmetic of both bodies is identical once `guarded_friction_forms`
fixes the two rows (that is exactly the check the audit performed numerically, 0/16 000).
The honest status is therefore: **row exclusion proved, step-equality pending as a syntactic
lemma** — nothing is assumed about the rows any more.

## 4. What is left: the dispatch side, as one lemma

The remaining link is a statement about `Nes.step`'s frame semantics, not about arithmetic:

> **Frame→movement.** For every room frame `t < 696`, the bytes `$57, $0705, $0700, $33, $45,
> $0703` are written only inside `PlayerCtrlRoutine $b0e9 → SizeChk $b12b →
> PlayerMovementSubs $b329 → {OnGroundStateSub $b35a, JumpSwimSub $b376, FallingSub $b36d}`,
> and the `$b51c` row data of that frame satisfies `Guarded`.
>
> **Correction (note 97 §5):** this byte set is *not* the one the DP consumes. `L4DP`'s ledger
> needs `$86`, `$6d`, `$0400`, which have 10, 9 and 2 store sites — eight families outside
> `PlayerCtrlRoutine` (scroll clamp `$b01a/$b021`, vine `$b410/$b417`, whirlpool
> `$b81f/$b833/$b839`, platform `$d619/$d628`, climb `$dead/$deba`, impede `$df79/$df7f`,
> area-load init `$9168/$9134`, respawn `$c091`). The six-byte statement above is therefore
> *true but insufficient*; the real §4 obligation is the eight-family version.

Its evidence today is the audit (independent subagent, `.cache/audit_writers.py`,
`audit_paths.py`, `audit_fuzz.py`, promoted to `tools/vram/room4_audit_*.py`):

* every store into the six bytes enumerated: 29 direct + 8 indirect sites, six families
  (`player init $913d/$9153/$b0d9`; direction `$b14a/$b5bc/$de49/$de9f/$b361/$b3aa/$b41d`;
  friction unit `$b5ad/$b5c0/$b5c2/$b5e5/$b5ed/$b5f7/$b603/$b60b/$b615/$b620`; clamp
  `$b02c`/`$df6d`; axe/death `$de1a/$de8e/$de90/$d958`; object carry `$bf34`);
* the only non-movement families are entrance `$b069..$b0a2`, injury `$d931`, death `$d958`,
  hole `$b179..$b1ba`, axe `$de1a`, vine `$de80` — each ends the normal-water attempt before
  the pipe contact;
* gameplay replay: 27 policies (7 directed + 20 random seeds), ≈16 000 transitions, 0 of them
  outside `update`'s image; `max $0700 = 24`, `$0703 = 0`, `$070e = 0` throughout.

Reproduce:

```
PYTHONUTF8=1 python tools/vram/room4_audit_paths.py  --frames 696
PYTHONUTF8=1 python tools/vram/room4_audit_fuzz.py   --policy hold_left --frames 695
```

The proof obligation for (iii) is a decode-level statement ("the store at `$b5ed` is reached,
and the stores at `$de1a`/`$d958` are not"), i.e. a reachability fact over `Cpu.cpuTick`
addresses — the same shape as the `Bounds/RamPc` and `Proofs/Reach` machinery already in the
repo, not a new kind of argument.

**Status of the decode half: done** in `NesMario/Endgame/Room4Dispatch.lean` (308 kernel
theorems: 228 byte facts over 21 ROM windows, 42 kernel scans of store sites per window, the
global site lists), generated by `tools/vram/gen_room4_dispatch.py`; the table and the
per-family gates are in `notes/97-room4-dispatch.md`. What remains is the induction over
`Cpu.cpuTick` with the RAM-write projection — the decode facts are the cheap half, and they are
certified.

## 5. Where the room-4 theorem now stands

`N*(room 4 from the entry state) = 696` rests on

1. the ledger (`x24 = 14336 + 16·Σ$57 − losses`) — notes/91 §1;
2. the DP bound `16301@695 / 16325@696` — notes/70;
3. the threshold `x24 ≥ 275200` — notes/92 §1 (ROM adder table `$e3b0`, slot arithmetic, cell
   dump, kill-poke);
4. the water-step bounds for all controller paths — `Room4WaterStep.prefix_bounds`;
5. **new**: the write side (§2) and the row side (§3) of the coverage hypothesis.

Closed since this note: the ramp constant (`341` is now a theorem over the full input space
*and* attained, so it cannot be sharpened — `NesMario/Endgame/Room4Ramp.lean`,
`notes/101-room4-ramp.md`), and the in-room absence of the eight override-writer families on the
booked trajectory (`tools/vram/room4_dispatch_check.py`, notes/98 §6).

Open: §4 (dispatch — decode certified in note 97, the `Cpu.cpuTick` induction remains) and the
DP audit. The entry state itself is over-conditioned: `notes/98` shows the position enters only
through `14000 ≤ x24 < 14384` and the motion state only through the 341-unit ramp
(`NesMario/Endgame/Room4EntryState.lean`).

## See also

- `notes/93-room4-machine-to-run.md` — `machine_to_run` and the `FrameBounds` interface.
- `notes/94-room4-water-paths.md` — `prefix_bounds`, the path audit, the post-exit counterexample.
- `NesMario/Proofs/CpuRam.lean`, `NesMario/Endgame/Room4XPhysics.lean` — the code of §2 and §3.
