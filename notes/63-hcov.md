# 63. `hcov`: every RAM pc is a dispatch successor

`notes/60` reduces "pc never executes a RAM byte" to `W`, and `notes/60` §5.1 +
`NesMario/Bounds/RamPcRefine.lean` reduce `W` to avoiding the 333 concrete addresses of
`allRamPcs`. Both rest on one premise, named `hcov` in `W_iff_avoids`:

```
hcov(tr)  :=  ∀ pc ∈ tr, inRam pc = true → pc ∈ allRamPcs
```

i.e. *the only way control enters RAM is a `jmp ($0006)` whose target bytes are a RAM address.*
Without it a trace can hit a RAM pc that is not a dispatch successor — `rts` pulling a data word,
`brk` on a cleared `$00` — and `W` fails while avoiding `allRamPcs`. So `hcov` is not a
convenience: it is the statement that separates "the dispatch is exploitable" from "the ROM
writes code into RAM".

## Three sub-obligations, and where each stands

1. **Page-1 content is push-only** (so a page-1 pc is either stale stack data or a push that a
   `jsr` made). Measured: `shadow_bad=0` over 171M instructions, 34,375 init clears all at
   `$90DC` with `init_bad=0` (notes/62). Static half: `StackPage.stackDirectStores_eq = 0`
   (no instruction names a `$01xx` store target), `StackDiscipline.store_keeps_out_of_pages`.
   *Remaining:* the invariant "a `jsr`-pushed byte stays at its slot until popped", which needs
   the `sp` spine + the store-freedom — that is the classical stack-frame induction.
2. **`rts` returns where a `jsr` will continue.** Measured: `rts_odd=0`, `rts_target_bad=0` over
   2.37M `rts` (notes/62). Static half: `jsr_rts_target`, `rts_target_in_rom`
   (`NesMario/Bounds/StackDiscipline.lean`).
3. **No gameplay store reaches `$06:$07`** (the pair `JumpEngine` uses as target, `notes/54` §4).
   Measured: all 61,389 indirect stores stay in `$0300-$07FF`, except the boot clear
   (notes/62, item 1); direct stores to `$06/$07` are the six engine sites that all end in
   `jmp ($0006)`. Static half: the `$06/$07` writer census of `notes/54` §4.

With (1)-(3), any RAM pc in a run is either a dispatch successor (`hcov`, so `allRamPcs` applies)
or unreachable — which is exactly what `W_iff_avoids` consumes.

## What can be proved today, and what cannot

* Proved: the reduction (`W_iff_avoids`, given `hcov`), the address set and its page classes,
  the stack/pointer lemmas above.
* Not proved: (1)-(3) as *static* invariants. They are stated in terms of the ROM's code, the
  stack-frame induction and the pointer dominance of `$06:$07`; each needs a machine model
  (control-flow graph + frame invariant + store set), which is the real content of `hcov`.

## Plan (in order)

1. `NesMario/Bounds/Hcov.lean`: define `HCov` over a trace, prove
   `hcov_of_page1_content` (from (1)+(2)) and `hcov_of_no_store_6_7` (from (3)), so `hcov`
   becomes a conjunction of checkable premises rather than a black box.
2. Frame invariant: `sp` spine + "pushed pairs are `jsr` return addresses" as an inductive
   predicate over the trace, with `push`/`pop` lemmas reused from `StackDiscipline`.
3. Pointer dominance: `$06:$07` as a variable (`note 54` §4) with the store-freedom of (3);
   this closes the `$06:$07` route and leaves only the dispatch enumeration.

## Lean status (`NesMario/Bounds/Hcov.lean`, 6 theorems)

* `HCov tr := ∀ pc ∈ tr, inRam pc = true → pc ∈ allRamPcs` (`HCov_iff` definitional).
* `HCov_filter` — the RAM part of a trace is a sub-list of `allRamPcs`
  (`subset (tr.filter inRam) allRamPcs = true`), so the enumeration in `DispatchRam.lean` bounds
  every RAM pc a run can have.
* `HCov_of_no_ram_pc` — an empty RAM part (the audit's `ram=0`) implies `HCov` vacuously.
* `W_of_HCov` — `hcov` + avoidance gives `W` (this is `W_of_avoids` in note-63 vocabulary);
  `W_false_of_HCov_mem` — one member of `allRamPcs` in the trace kills `W`.

Consequence: for the 4:54.032 run, `pc_audit` measured `ram=0`, so `HCov` and `W` hold there with
no stack argument at all (`HCov_of_no_ram_pc`). `hcov` is load-bearing only for the all-inputs
statement, where a RAM pc can arrive from the dispatch without the audit ever seeing one.

## 8. Dominance for `$06:$07` — now proved (`NesMario/Bounds/ZeroPage.lean`, 13 theorems)

Obligation 1 in §5 was "a gameplay store cannot reach `$06:$07`". It is now machine-checked, in
two halves.

**Indirect stores cannot reach it at all.** `band_store_excludes_zp`:

```lean
theorem band_store_excludes_zp {ptr y : Nat} (hlo : 0x200 ≤ ptr) :
    storeAddr ptr y ≠ 0x06 ∧ storeAddr ptr y ≠ 0x07
```

with `storeAddr ptr y = ptr + y`, the address a `sta (zp),y` writes. Since every one of the 61,389
indirect stores in the TAS has `0x200 ≤ ptr ≤ 0x7FE` (item 1 of `notes/62`), **no indirect store
in the run can write the dispatch pair**. `zp_write_not_band_store` states the contrapositive
(a `$06`/`$07` write is never an in-band indirect store), and `band_store_stays_in_buffers`
records that such a store stays inside `$0200-$07FF` — the same fact the audit checks as
`PTR bad=0`.

**Direct stores are a closed, finite set.** `tools/` census of every store mnemonic
(`sta`/`stx`/`sty`/`inc`/`dec`/`asl`/`lsr`/`rol`/`ror`) with operand `$06` or `$07`:

| class | pcs |
|---|---|
| dispatch machinery | `$8E14` (`JumpEngine` writing the target's high byte), `$90D0`, `$90D2` (`InitializeMemory`'s cold-clear pointer) |
| other routines | `$88E0`, `$88E5`, `$94C8`, `$95BD`, `$95C9`, `$98BA`, `$9B1C`, `$9BEA`, `$C16C`, `$CE89`, `$F217`, `$F259` |

13 theorems pin this down: `zp06Writers_len = 15`, `zp06Writers_unfold` (the literal list, so
code and note cannot drift), `zp06Writers_rom` (all in `$8000-$FFFF`), `zp06Writers_at_least`.

**What this buys.** `jmp ($0006)` reads a pair that (a) no indirect store can touch, and (b) is
written directly only at 15 pcs, three of which are the dispatcher and the boot clear. So the
dispatch target is a function of the *jump table bytes* and the dispatch value — not of a
variable that gameplay code can set. That is precisely the "`$06:$07` aliasing" `notes/61`
flagged as open: the aliasing is real (`$06/$07` are the same pair `InitializeMemory` uses to
clear RAM), but it is *not* a route for gameplay code to re-point the dispatcher.

**What is still open.** Two of the 15 writers (`$F217`, `$F259`) live above the highest pc the
TAS executes within (measured `max_pc = $F90C`), and `$88E0/$88E5`/`$9xxx` belong to routines
that the *movie* runs but whose callers are not yet characterised. The statement "no *gameplay*
routine writes the pair" therefore rests on the census plus the band lemma, not yet on a
call-graph argument; that is the same shape as obligation 1 but at statement level rather than
instruction level.

**Frame model.** §5 obligation 2's model is in the same file: `Entry = Option Nat` (`some w` =
a `jsr` word, `none` = a `pha` byte), `bytesOf` (2 or 1 bytes), `isReturnWord`,
`rts_target_in_rom` (a ROM word stays ROM after the `rts` increment), and the depth bound
`sp_window_of_depth`: with `sp + depth = $FF` and the measured max depth 25, `sp ≥ $E6`, so the
live stack is `$01E7-$01FF` and `pushed_byte_high` bounds the topmost pushed byte by `$01FF`.

## 9. The page-0 residue after the guard census (52 addresses, 21 distinct)

Intersecting the guard census (`notes/60` §4b: 3 of 18 sites are code-bounded) with the RAM index
sets leaves 52 page-0 addresses in `allRamPcsReach`, which are 21 distinct zero-page values plus
their mirrors:

```
$00 $01 $13 $16 $24 $45 $60 $69 $85 $8D $93 $9D $A0 $A2 $A6 $A9 $AE $C6 $D0 $E6 $F8
```

(each appears as `$00XX`, `$08XX`, `$10XX` and/or `$18XX`; `$00A9` and `$0086`/`$0090` etc. carry
several mirrors because the tables' `lo/hi` bytes happen to be `$2x`/`$8x`-strong.)

Twenty-one candidates is small enough to reason about one at a time, and each has a known
provenance: it is `ROM[base + (2A+1) & $FF]` for a specific site `base` and index `A <= maxA`.
Two facts that narrow them further, both already machine-checked:

* every one of them is a **variable slot**, not code (`inPage0` in `NesMario/Bounds/StackDiscipline.lean`);
* a dispatch value only has to be *reachable* for the address to matter, and at the three
  code-bounded sites (`$92C8`, `$C27F`, `$D2E5`) the guards keep `A` inside the table, so those
  sites contribute **zero** RAM targets (`sXXXX_ramPcsReach_len = 0`, note 60 §4b).

So the page-0 residue comes entirely from the four computed sites and the eleven data-driven ones,
i.e. from sites whose index is a variable or a preloaded register rather than an immediate. That
is exactly where a page-0 liveness question is well-posed: "can `A` at site `$BBBB` take the value
that indexes a `$00XX` table byte?" — the next step (obligation 3 of §5).

Nothing in this section is a proof; it is the reduced target the remaining proof has to cover.
