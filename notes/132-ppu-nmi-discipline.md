# 132 — Non-nesting PPU/CPU NMI discipline (`NmiDiscipline`)

## Scope

In note 131 (§5–6), flag pruning and the `RTI` stack invariant in
`NesMario/Static/StackShape.lean` relied on NMI handlers (`$8082..$8181`) never nesting.
This note closes the hardware NMI-pipeline formalization (`NesMario/Proofs/NmiDiscipline.lean`)
and the C++ TAS NMI-depth audit (`AUDIT_NMI=1` in `tools/cynes_trace/pc_audit.cpp`).

Not claimed: dynamic alias/value exclusions at the 9 indirect `(zp),y` sites and 39
indexed `abs,X`/`abs,Y` sites capable of writing `$0778`, which remain explicit
dynamic store-disjointness assumptions (§4).

---

## 1. HappyLee 17,868-frame `AUDIT_NMI=1` trace (`tools/cynes_trace/pc_audit.cpp`)

Added `AUDIT_NMI=1` to `tools/cynes_trace/pc_audit.cpp`, counting every execution entry at
the NMI vector `$8082`, every `$8181: rti` exit, nesting violations (`depth > 0` at `$8082`),
and entries directly from the main loop idle spin `$8057`. Across all 17,868 HappyLee frames:

```text
NMI entries=17844 rtis=17844 max_depth=1 nested=0 from_8057=17844 end_depth=0
```

Every single one of the 17,844 NMI deliveries enters cleanly from `$8057` at depth 0 and returns
at `$8181` with zero nesting.

---

## 2. Kernel-checked PPU / CPU NMI proofs (`NesMario/Proofs/NmiDiscipline.lean`)

`NesMario/Proofs/NmiDiscipline.lean` (2,038 lines, zero `sorry`, zero warnings, built via
`lake build NesMario.Proofs.NmiDiscipline` in 131 s across 117 jobs) proves five parts:

- **Part A — Unconditional hardware NMI invariants (`PpuNmiInv`, `NmiDelayInv`)**:
  - `PpuNmiInv n := n.nmiLine = true → n.nmiEnable = true ∧ n.vblank = true`
  - `NmiDelayInv n := n.nmiDelay = true → n.nmiShould = true` (ensures `cpuTick`'s
    `interrupt` always vectors NMI rather than faulting on IRQ)
  - `cpuTick_ppuNmiInv` & `cpuTick_nmiDelayInv`: preserved unconditionally across every
    `cpuTick` (including frozen idle ticks, reads/DMA, writes, `$2000`/`$2002` side
    effects, `BRK`, and `interrupt`).
  - `smbBootState_nmi_fields`, `ppuNmiInv_boot`, `nmiDelayInv_boot`, `nmiDelayInv_tickN`:
    hold at `smbBootState` and for every `tickN k smbBootState`.

- **Part B — Quiet NMI envelope (`NmiQuiet`)**:
  - `NmiQuiet n := n.nmiEnable = false ∧ n.nmiLine = false ∧ n.nmiShould = false ∧ n.nmiDelay = false`
  - `cpuTick_nmiQuiet`: once `NmiQuiet` holds, any `cpuTick` executing no PPUCTRL (`$2000`
    mirror) write with bit 7 set (`NmiWriteSafe`) preserves `NmiQuiet` and completes
    without entering `interrupt`.

- **Part C — Handler epilogue (`$817E: sta $2000`, `cpuTick_817e_no_interrupt`)**:
  - Models SMB's NMI exit (`$8178 lda $2002 / $817B pla / $817C ora #$80 / $817E sta $2000 / $8181 rti`).
  - Even though `$817E` sets bit 7 of PPUCTRL, `poll` latches `nmiDelay := old nmiShould = false`,
    so `cpuTick_817e_no_interrupt` guarantees `cpuTick` reaches `$8181` without taking `interrupt`
    (the handler frame pops on `$8181: rti` before any new NMI can enter).

- **Part D — Prologue entry timing (`$8082..$808C`, `tickN_nmi_prologue_quiet`)**:
  - `PpuCoordsOk n` (`dx ≤ 340 ∧ dy ≤ 261`) and `dotDistToVbl n` (PPU dots remaining before
    scanline 241 dot 0) are preserved with bounded step (`≤ 2` dots including pre-render odd skip)
    by `Ppu.tick_coordsOk` and `Ppu_tick_no_vbl_rise`.
  - Under `PrologueSafe 100 n` (non-frozen, no DMA pending, `nmiShould = false`, `nmiDelay = false`,
    `nmiEdge = nmiLine`, `dotDistToVbl ≥ 100`), `tickN_nmi_prologue_quiet` proves that executing
    SMB's 5-instruction prologue (`$8082 lda $0778 / $8085 and #$7f / $8087 sta $0778 / $808A and #$7e / $808C sta $2000`)
    never sees a VBlank NMI edge, clears bit 7 of `Mirror_PPU_CTRL_REG1` (`$0778`), lands at
    `$808F`, and establishes `NmiQuiet`.

- **Part E — Complete static ROM census (`native_decide` over non-IRQ `shapeTable`)**:
  - `ppuCtrl_census_complete`: over all 10,693 non-IRQ nodes of `shapeTable`, the ONLY direct
    PPUCTRL writes are `[$8004, $808C, $816C, $817E, $8EED]` (0 indexed, 9 indirect `(zp),y` writes).
  - `mirror778_census_complete`: the ONLY direct `$0778` writes are
    `[$8087, $8EF0, $908E, $9094, $AFED]` (plus 39 indexed and 9 indirect `(zp),y` writes).
  - `writePPUReg1_callers`: `$8EED` (`WritePPUReg1`) is called solely from `[$8054, $8E23, $8EA9]`.
  - `nmi_vector_and_bytes`: certifies `$FFFA = $8082`, the `$816C..$8181` epilogue bytes, and
    the mask immediates `$8E1F` (`ora #$10 / and #$f0`), `$8EA3` (`ora #$04 / and #$fb`), and
    `$AFE9` (`and #$fe`).

---

## 3. Axioms & verification

All `#print axioms` checks in `NesMario/Proofs/NmiDiscipline.lean` show zero `sorryAx`:

```text
'NesMario.cpuTick_ppuNmiInv' depends on axioms: [propext, Classical.choice, Quot.sound]
'NesMario.cpuTick_nmiDelayInv' depends on axioms: [propext, Classical.choice, Quot.sound]
'NesMario.cpuTick_nmiQuiet' depends on axioms: [propext, Classical.choice, Quot.sound]
'NesMario.cpuTick_817e_no_interrupt' depends on axioms: [propext, Classical.choice, Quot.sound, epilogue_bytes._native.native_decide.ax_1_1, cfgPrg_eq_smbPrg._native.native_decide.ax_1_1]
'NesMario.tickN_nmi_prologue_quiet' depends on axioms: [propext, Classical.choice, Quot.sound, prologue_rom_bytes._native.native_decide.ax_1_1, cfgPrg_eq_smbPrg._native.native_decide.ax_1_1]
'NesMario.ppuCtrl_census_complete' depends on axioms: [propext, Classical.choice, Quot.sound, ppuCtrl_census_complete._native.native_decide.ax_1_1]
```

---

## 4. Remaining handler obligations

1. **Dynamic store exclusions (`$2000` / `$0778`)**: prove or assume pointer/index disjointness at
   the 9 indirect `(zp),y` stores and 39 indexed `abs,X`/`abs,Y` `$0778`-capable stores inside
   `$808F..$817D` so `NmiQuiet` holds throughout the NMI handler body (`$808F..$817E`), not just at
   the prologue/epilogue transitions.
2. **Handler body bit-7 preservation**: verify `$8EED` (`WritePPUReg1`) and `$816C: sta $2000`
   never execute inside the handler with bit 7 set (`Mirror_PPU_CTRL_REG1` bit 7 stays clear and
   caller at `$808F..$817D` never calls `$8E23` / `$8EA9`).
