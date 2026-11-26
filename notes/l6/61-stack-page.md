# Page 1: the stack page (`$0100-$01FF`)

*Part of L6 ("no ACE").  Companion to `60-pc-not-in-ram.md`; the arithmetic lives in
`NesMario/Bounds/StackPage.lean`, the census in `tools/stack_census.py`.*

Why page 1 is the interesting class: it is the only RAM page a *6502 stack machine* writes
with control-flow instructions, so it is where "planted code" is normally argued.  The
question for L6 is not "can we write $0100-$01FF" but "can a byte we control ever be
*fetched* as an opcode there, and can the bytes already there carry control back to RAM".

## 1. Census (`python tools/stack_census.py`)

| class | count | detail |
|---|---|---|
| stores into `$01xx` (direct) | **0** | no `sta/stx/sty/inc/dec/asl/lsr/rol/ror $01xx` anywhere |
| instructions naming any `$01xx` | **0** | not even a read |
| `txs` | **1** | `$8009` (reset: `ldx #$FD ; txs`) |
| `rti` | **1** | `$8181` (NMI exit) |
| `php` / `plp` / `brk` | 0 / 0 / 0 | no software interrupt is ever issued or returned from |
| `tsx` | **0** | the game never reads the stack pointer |
| `pha` | 75 | pushes of `A` |
| `pla` | 61 | pops into `A` |
| `jsr` / `rts` | 489 / 207 | pushes of return addresses |
| indirect stores `sta (zp),y` | 8 | `$871C` (`sta ($00),y`), `$94F7 $B9B5 $BD4B $BE35 $BEF4 $DE20 $E007` (`sta ($06),y`) |

Method note (a trap worth recording): the first run of the script reported **0** indirect
stores.  The parser was keeping the trailing `;comment` in the operand field, so
`($06),y                 ;store 256 bytes into buffer` matched nothing.  A raw
`grep -cE "sta\s+\("` disagreed (61 indirect-mode instructions), which is how the bug was
caught.  Lesson: every census must be cross-checked against a crude, independent grep.
`tools/stack_census.py` now strips comments before matching.

## 2. What follows

1. **The page is written only by pushes.** With 0 direct stores and 0 instructions naming a
   `$01xx` operand, the bytes at `$0100-$01FF` are exclusively `jsr` return addresses,
   `pha`'d accumulators, and stale leftovers of those.  Planting an opcode stream on the
   stack requires an *indirect* store aimed there.
2. **`tsx = 0` makes `sp` a pure hardware counter.** `sp = $FD - pushes + pops (mod 256)`
   with no game code reading or forcing it, so stack-read alignment is a global counting
   invariant rather than a data-dependent one.
3. **`brk = 0` and `php = 0`.** No status byte is ever pushed by ROM code, so every word in
   the stack page is either a ROM return address or an `A` value.  `BRK` exists only as a
   *fetched* opcode (the page-7 `$00` route of note 60 §4b), never as an instruction the
   ROM executes deliberately.
4. **The 8 indirect stores are the whole write risk.** Seven of them use `($06),y` and one
   `($00),y`; both are page-0 pointers, i.e. RAM variables, not stack addresses.
5. **The `$06:$07` aliasing (new, sharpest open hole).** `JumpEngine` uses `$04:$05` as its
   table base (`$8E07`/`$8E0A`) and writes its **target** into `$06:$07`
   (`$8E0F sta $06`, `$8E14 sta $07`) before `jmp ($0006)`; the listing's own comment at
   `$8E0F` reads *"note that if an RTS is performed in next routine it will return to the
   execution before the sub that called this routine"*, i.e. the ROM author relies on the
   dispatch pointer surviving into the target routine.  The indirect-store path uses `$06:$07` as the *write pointer*
   (`$90DC InitByte`, the metatile-buffer writers).  So a dispatch leaves its target in the
   same zero-page pair the store path needs; a stale `$06:$07` written by a wild dispatch
   would aim `sta ($06),y` at the dispatch target page.  Proving "no wild stores" therefore
   needs a dominance statement: every `sta ($06),y` is preceded by a `$06:$07` initialisation
   (the parser does this before `InitByte`, and the audit never observes a store outside the
   expected set).  This is the remaining obligation for page 1 as a *write* target, and it is
   separate from the page-1 *pc* question.

## 3. Machine-checked arithmetic (`NesMario/Bounds/StackPage.lean`)

| theorem | statement |
|---|---|
| `stackByte_ge`, `stackByte_lt` | `$100 ≤ $0100+((sp+k) mod $100) < $200` |
| `stackByte_mod` | the address is already below the `$0800` mirror, so `% $0800` is inert |
| `stackByte_band` | matches `allRamPcs_p1_band`: every stack byte is in `$100-$1FF` |
| `inPage1` + `stackByte_inPage1` | mirror-aware predicate, and stack bytes satisfy it |
| `stackWindow_inPage1` | all four pullable bytes (for `rts` and `rti`) are page-1 addresses |
| `rts_from_rom` | a pulled word `$8000-$FFFE` returns into ROM (`w + 1`) |
| `rts_ffff_wraps` | the `$FFFF` boundary: `rts` from `$FFFF` lands outside ROM, hence the side condition |
| `jsr_top_plus_two` | highest `jsr` target `$F90C` ⇒ pushed return addresses are `≤ $F90E`, far from the boundary |
| census constants | `stackDirectStores = 0`, `stackOperands = 0`, `stackTxsSites = [$8009]`, `stackRtiSites = [$8181]`, `indirectStoreSites` (8), `indirectStorePointers = [$00, $06]` |

These are `def`s, not oracle facts: they state what the census found, next to the theorems
that consume them, so a reviewer can diff the script output against the file.

## 4. What page 1 still needs

* **Content invariant.** Which byte sits at `sp + k` for `k ≤ 3` during a run — expressible
  as "the stack word is a `jsr` return address unless an odd number of `pha`s intervenes",
  i.e. a counting argument over pushes/pops (now tractable because `sp` is a pure counter).
* **The dominance statement for `$06:$07`** from §2.5, which is what actually closes "no
  wild stores" for this page.
* **`hcov`** (note 60 §5.4): a page-1 pc can also arrive from `rts`/`rti` rather than from
  `jmp ($0006)`, so `W`'s dispatch-coverage premise has to include the stack path — this note
  is where that path is analysed.

Empirical support so far: the 4:54.032 audit (`notes/60` §6) reports `ram=0` over
171,367,607 instructions, and the two positive controls both leave RAM within three
instructions (`$073C=$1B` → `$00A9 → $FFF0`, `sp` dropping `$F9 → $F6` on the `BRK` pushes).
