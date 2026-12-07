# 131 — Stack-shape certificate and the inputs to the stack / dispatch invariants

## Scope

This is option (b) of note 130: the run-time invariants behind corrected `hdyn`, namely
(R) every `RTS` returns to a JSR fall-through, (I) every `RTI` returns to the interrupted
node, and (D) every `JumpEngine` index is in range. This note gives the **static half**
(a kernel-checked stack-shape certificate) and the evidence and classification the dynamic
half needs. Not claimed: that every reachable machine state's stack matches the
certificate, and any (D) bound. Both remain open (§6).

## 1. Static stack-shape analysis (`tools/route/stack_shape.py`)

**Method.** I ran an abstract interpretation over the dispatch-closed CFG. Each node gets a
*shape* `(kind, depth)`. `kind` is `root` (reset code), `call` (a `jsr`'d routine,
including `JumpEngine` tail dispatch), `intr` (the NMI handler) or `irq` (the IRQ/BRK
region). `depth` is the number of bytes the current routine has pushed above its return
address or interrupt frame.

The 6502 rules are: `pha`/`php` +1, `pla`/`plp` −1, `jsr` starts the callee at
`(call, 0)` and keeps the caller's shape at the fall-through, `rts` must be at `(call, 0)`,
and `rti` must be at `(intr|irq, 0)`. Each `jsr JumpEngine` site's in-table targets
continue the **caller's** shape, because `JumpEngine` pops the jsr return address. The
analysis also tracks **known flags** (`lda/ldx/ldy #imm`, `clc/sec/clv`, branch
outcomes; flag-preserving opcodes keep them). It prunes branch edges that the known flags
make impossible. This is sound given (I), because interrupts save P and `rti` restores it.

**Observation.**

- Before flag pruning there were 9 shape conflicts at `$BEB3–$BEC7`. The cause is the
  idiom `$BEAF: bcc UpdSte / $BEB1: bcs KillBlock`: the `$BEB1` fall-through is dead, but
  naive both-branch exploration enters `$BEB3` at depth 0 instead of 1.
- With pruning (53 edges, including `$D963→$D965` and `$F349→$F34B` into `JAM`, and the
  `$F3AB/$F3AF` region): **10,699 shaped nodes, every node has exactly one shape, max
  depth 2**. There are **no unbalanced `RTS` or `RTI`**, no reachable `JAM` or `TSX`, and
  the only `TXS` is reset `$8009`. The only frame-crossing `pla`s are `JumpEngine`'s
  `$8E06`/`$8E07`. The only `BRK` is `$FFFC`, in the 6-node IRQ-only data region
  `$FFF0–$FFFC`, which is reachable only through the IRQ vector.
- Shape counts: `(call,0)` 9,726; `(call,1)` 769; `(intr,0)` 101; `(call,2)` 42;
  `(root,0)` 38; `JumpEngine` body `(call,−2)` 8; `(intr,1)` 7; `(irq,0)` 6.
- **All 18 `JumpEngine` sites run at `(call, 0)`**, so every dispatch target continues a
  clean caller frame.
- **Call graph: 297 routines, 0 cycles.** Worst-case stack use below the entry `sp` is
  4 bytes for reset and 28 for the NMI handler. One NMI over the main loop (`sp = $FF`)
  therefore needs at least `sp ≥ $FF − 3 − 28 = $E0`.
- All 8,240 PCs executed by the TAS are shaped.

## 2. Kernel-checked certificate (`NesMario/Static/StackShape.lean`)

`stack_shape.py --emit` writes `StackShapeData.lean`: 10,699 shapes, known flags for
3,664 nodes, 53 pruned edges, and 18 sites. `StackShape.lean` re-checks this data against
the ROM bytes (`romByteAt`/`romWordAt`, `staticMn`, `staticMode`, `opTable`) with
`native_decide`:

| theorem | content |
|---|---|
| `shapeLocalCheck_true` | every live successor of every node has the shape its rule demands, including per-site dispatch targets |
| `flagLocalCheck_true` | known flags are implied along every live edge; callee entries, JSR fall-throughs and dispatch targets know nothing |
| `prunedSoundCheck_true` | each pruned edge is the branch outcome a known flag contradicts |
| `shape_reset`/`shape_nmi`/`shape_irq`, `flags_vectors` | vector shapes `(root,0)`/`(intr,0)`/`(irq,0)`, no flags known |
| `shape_mem_cfgNodes` | every shaped node is a `cfgNodes` node |
| `dispatch_sites_call0` | all 18 sites at `(call, 0)` |
| `shape_depth_bounds` | depth ≤ 2, and negative only inside `JumpEngine` |

`#print axioms` for the three checks: `[propext, Classical.choice, Quot.sound]` plus each
theorem's own `native_decide` certificate; **no `sorryAx`**. `lake build
NesMario.Static.StackShape`: 55 jobs (`StackShapeData` 39 s, `StackShape` 9.1 s).

**Negative controls** (scratch `#eval`):

- `$BE76: pha` is accepted at its true shape `(call,0)`.
- The same node claimed at depth 1 is rejected, and `$BED3: rts` claimed at depth 1 is rejected.
- `flagsAt $BEB1 = (C known, C=1)`, which justifies pruning `$BEB1→$BEB3`.
- Shifting every depth by one leaves only **2 of 10,699** nodes passing, so the rule is
  not vacuous.

## 3. TAS evidence for the stack half (17,868 frames, 171,367,607 instructions)

- `tools/stack_audit.py`: `jsr=2523205 rts=2371840 rts_odd=0 rts_target_bad=0 rti=17844
  interrupts=17844 brk=0 sp_bad=0 shadow_bad=0 min_sp=E6 max_sp=FF` → CLEAN.
- New `AUDIT_STACKW=1` mode in `tools/cynes_trace/pc_audit.cpp`. Before each official
  store or memory RMW it computes the effective address, and it flags any target in the
  live stack `$0100+sp+1..$01FF`. Result: `writes=5674065 page1_sites=27 max_page1=015F
  live_stack_viol=0`. Apart from `InitializeMemory` `$90DC` (up to `$015F`, which skips
  `$0160–$01FF`), every page-1 write is ≤ `$0139`. These are SMB's page-1 variables
  (`$0109`, `$010D–$010F`, `$0110–$0139`).
- Static page-1 census (`store_census.py --stack`): 15 direct, 45 indexed and 10 indirect
  sites *can* reach page 1. Bounding them below `$0160` is part of the dynamic proof.

## 4. Dispatch index (D): per-site classification

The index source is read from the listing. TAS maxima come from `dispatch_hist.py`.

| site | index (A at `jsr`) | len | TAS max | class |
|---|---|---|---|---|
| `$8215` | `OperMode` `$0770` | 4 | 2 | global RAM variable |
| `$8234` | `OperMode_Task` `$0772` (title mode) | 4 | 3 | RAM variable, bound depends on `OperMode` |
| `$83A3` | `OperMode_Task` (victory mode) | 5 | 0 | same |
| `$921B` | `OperMode_Task` (game-over mode) | 3 | never | same |
| `$AEDF` | `OperMode_Task` (game mode) | 4 | 3 | same |
| `$856A` | `ScreenRoutineTask` `$073C` | 15 | 14 | global RAM variable |
| `$B04C` | `GameEngineSubroutine` `$0E` | 13 | 8 | global RAM variable |
| `$B34E` | `Player_State` `$1D` | 4 | 3 | global RAM variable |
| `$92C8` | supplied by caller (area-parser task) | 8 | 7 | caller data flow |
| `$BDBD` | block-match index, `<9` or `−5` | 9 | 8 | local data flow (search bound) |
| `$D2E5` | `StarFlagTaskControl`, guarded `cmp #$05 / bcs` | 5 | 4 | **local guard** (code alone suffices) |
| `$9664` | `$00 + $07` area-object type | 47 | 46 | level-data derived |
| `$9743` | `AreaStyle` `$0733` | 3 | 2 | level-data derived |
| `$C27F` | `Y` = enemy object type | 55 | 52 | level-data derived |
| `$C7A8` | `Enemy_ID,x − $12` | 6 | 3 | enemy-ID range |
| `$C88F` | `Enemy_ID,x` if `< $15`, else `− $14` | 34 | 32 | enemy-ID range |
| `$C907` | `Enemy_ID,x` | 21 | 20 | enemy-ID range |
| `$C987` | `Enemy_ID,x − $24` | 7 | 4 | enemy-ID range |

Six sites reach exactly `len − 1` on the TAS, so the invariants must be exact.

## 5. NMI context

Flag pruning and the shape at RTI are sound only under (I). Nested NMIs are allowed by the
shape parse, but a sound `sp` lower bound needs a bound on nesting. On the TAS the 17,844
interrupts are matched by 17,844 RTIs and `sp ≥ $E6`, which is consistent with no nesting.
That requires reasoning about the PPU NMI-enable bit in the model (`Ppu.lean`); not done.

## 6. What the dynamic proof still needs

1. **`StackInv`**: the stack page parses according to `shapeAt` (call frames hold a
   JSR fall-through − 1, interrupt frames hold a shaped PC plus P satisfying `flagsAt`),
   the current P satisfies `flagsAt pc`, the I flag is set, and `sp` is bounded.
   Preservation must hold for every `cpuTick`, by instruction class, using the
   certificate's local rules.
2. Page-1 store bound (< `$0160`) at the 70 page-1-capable sites.
3. An NMI nesting bound from the PPU model.
4. (D) per §4: one local-guard proof, 4 global and 4 mode-dependent RAM-variable
   invariants, 2 local data-flow sites, and 7 level-data/enemy-ID sites. The last group
   needs ROM level-data enumeration.
