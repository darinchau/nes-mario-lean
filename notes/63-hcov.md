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
