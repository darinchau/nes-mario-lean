# 62. Stack discipline and indirect stores, measured

The two premises `hcov` (note 63) needs, checked instruction by instruction on the 4:54.032 TAS
with `tools/stack_audit.py` (new; C++ `tools/cynes_trace/stack_audit.cpp` doing the bookkeeping
inside the CPU loop). 171,367,607 instructions, 17,868 frames, boot + reset + movie exactly as
`tools/pc_audit.py` does it.

## Item 2 — `sp` is a pure counter, and every `rts` returns to its `jsr`

```
STACK frames=17868 instr=171367607 jsr=2523205 rts=2371840 rts_ret=2371840 rts_odd=0
      rts_ok=2371840 rts_target_bad=0 rti=17844 pha=1080430 pla=1383160 brk=0
      interrupts=17844 sp_bad=0 shadow_bad=0 min_sp=E6 max_sp=FF
```

* `sp_bad=0` — every `sp` change is the one the opcode encoding predicts (`jsr -2`, `pha -1`,
  `pla +1`, `rts +2`, `rti +3`, interrupt `-3`, nothing else). `txs` (`$8009`) is the only anchor
  change.
* `shadow_bad=0` — a byte-accurate shadow copy of `$0100-$01FD` equals real stack memory at every
  pop. `sp` never leaves `$E6-$FF`, i.e. the deepest chain is 25 pushes; the init clear stops at
  `$015F`, so the two never meet.
* `rts_odd=0` and `rts_ok=2371840` — every one of the 2.37M `rts` pulled a pair that a `jsr`
  pushed **and** landed exactly on `jsr_pc + 3`. Zero `brk`. `interrupts=17844` matches
  `rti=17844`: one NMI per frame, always exited by the same `rti`.

So page-1 control flow in this run is balanced: no `rts` takes control from a byte that was not a
return address. That is the `rts` half of `hcov` (notes/63), measured.

## Item 1 — indirect stores cannot reach page 0 or page 1

```
PTR total=61389 bad=0 init=34375 init_bad=0 min_ptr=0000 max_top=07FE
PTRSITE site=871C n=2  ptr=0300,0400
PTRSITE site=90DC n=8  ptr=0000,0100,0200,0300,0400,0500,..
PTRSITE site=94F7 n=32 ptr=0500,0501,0502,0503,0504,0505,..
PTRSITE site=BD4B n=2  ptr=050A,05D7
PTRSITE site=BEF4 n=2  ptr=050A,05D7
PTRSITE site=DE20 n=7  ptr=0504,0505,0506,0507,0508,0509,..
```

* 61,389 `sta (zp),y` / `sta (zp,x)` executed; **zero** with a pointer outside `$0200-$07FF`
  except the init clear.
* The only page-0/page-1 stores (`init=34375`, `init_bad=0`) come from `$90DC`
  (`InitializeMemory`, `$90CC-$90E6`): it walks pages `$07..$00` through `$06:$07`, clearing
  `$0100-$015F` and skipping `$0160-$01FF` (`cpy #$60 / bcs SkipByte`). Its skip logic held at
  every step (`init_bad=0`).
* Gameplay stores are all in the metatile buffers: `$0300/$0400` (nametable), `$0500-$05FF`
  (attribute/metatile), `$050A/$05D7` (the two fixed block slots), up to `$07FE`.

**Consequence.** During gameplay, `$06:$07` — the pair `JumpEngine` uses as its jump target
(`stx $05` leaves `$07` alone; `jmp ($0006)`) — can only be written by:
(a) the engine's own dispatch, which writes it *only* along a code path that never returns
(`$A05B/$A2FB/$A31D` end in `jmp ($0006)`); (b) `InitializeMemory` at boot, which sets it to
`$0000`; (c) the `lda $06 / ldx $57` variable aliasing (`$57` is the engine target). No
`sta (zp),y` with a page-0 destination exists in the run.

## Bug log (why the first runs were dirty)

1. `sp` anchor: the ROM does `ldx #$FF / txs` (`$8007-$8009`), not `#$FD`; the model now learns
   the anchor from the first instruction and re-anchors at `txs`. (`notes/61` says `$FD`; fixed
   there and in `NesMario/Bounds/StackPage.lean`.)
2. `jsr` pushes `pc+2`, not `pc+3` (`rts` adds one). The first run pushed `pc+3`, which showed up
   as `shadow_bad = jsr count` and `rts_odd = 1196` — model artifact, not a ROM property.
3. The init clear had to be classified separately from gameplay stores, else legit page-0/1
   clears look like wild writes.

## Lean

* `NesMario/Bounds/StackPage.lean` — `spInit := 0xFF`, plus the init-clear paragraph; the rest of
  the page-1 arithmetic is unchanged.
* `NesMario/Bounds/StackDiscipline.lean` (new, 11 theorems) — `push`/`peek`/`pop_push` spine,
  `depth_of_sp`, `jsr_rts_target`, `rts_target_in_rom` (a ROM pair stays in ROM), and
  `store_keeps_out_of_pages` (`$0200 ≤ ptr`, `ptr+y ≤ $07FF` ⇒ neither page-0 nor page-1).

## Honest scope

These numbers are *one movie on one ROM*, not all inputs: they are the measured instance that
justifies treating `hcov` as the right hypothesis, and they pin down what a static proof has to
show (page-1 content is push-only; no gameplay store reaches `$06/$07`; the engine dispatch is the
only indirect transfer).
