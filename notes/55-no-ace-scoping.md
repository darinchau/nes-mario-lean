# 55 — What "no ACE" has to mean (scoping lead L6 of `notes/54-handoff.md`)

*Opening question (before starting L6): "no ACE is really about all control flows being legal and that we don't
write bytes to RAM and try to execute RAM. So, pc not moving to RAM must be one of the conditions?"*

**Short answer.** Yes, `pc` outside ROM is the condition that *defines* ACE, but it is the **last** thing an attack
does, it is **not sufficient** for "legal play", and it is **not** the condition you can usefully assume about a
movie. What this ROM actually gives you instead is much sharper than the handoff's page-7 band:

> the only way a legal instruction stream in SMB can reach a non-ROM address is an **out-of-range index into one of
> the 18 `JumpEngine` dispatch tables**. Everything else (return addresses, `$06/$07`) is safe by construction
> because the 6502 runs **one thread**: there are no interrupts that can interleave, so the dispatch pointer cannot
> be clobbered between being loaded and being used.

Both halves of that sentence are new relative to `notes/54` (which assumed an NMI could race the pointer, and that
page 7 above `$076F` was inert). §4 shows the page-7 premise is measurably false.

> Follow-up: the weaker runtime obligation **W (`pc` never in RAM)** is developed in
> `notes/56-pc-not-in-ram.md` — it is what a byte-level ACE argument actually needs (ROM is immutable),
> and `NesMario/Bounds/{RamPc,DispatchRam}.lean` enumerate the 333 RAM successors of the dispatch.

## 1. The executive structure (why there is no race)

| fact | evidence |
|---|---|
| main thread after boot is `EndlessLoop: jmp $8057` | `$8057: 4c 57 80` |
| *all* game logic runs inside the NMI handler | `$8175: jsr OperModeExecutionTree` at the end of NMI (`$8082`..`$8181`) |
| NMI work: `InitScroll`, `UpdateScreen`, `SoundEngine`, `ReadJoypads`, `PauseRoutine`, `UpdateTopScore`, `MoveSpritesOffscreen`, `SpriteShuffler`, then `OperModeExecutionTree` | `$80AB,$80C3,$80E4,$80E7,$80EA,$80ED,$814A,$814D,$8175` |
| NMIs are masked for the whole handler and re-enabled just before `rti` | `$8082`..`$808C` clear bit 7 of `Mirror_PPU_CTRL_REG1`; `$817C: 09 80` sets it again |
| there is no IRQ: single `sei` at reset, **no `cli` anywhere**, so `I` is never cleared; and the one `$4017` write (`$F2DB: sta JOY2`, `SndOn`, reached every non-title frame via `SoundEngine` `$80E4`) stores `#$FF`, i.e. **sets bit 6, the frame-IRQ inhibit**, so the APU frame IRQ is actively disabled as well as masked | `$8000: 78`; grep `cli` → 0 hits; `$F2D9: a9 ff` → `$F2DB: 8d 17 40` |
| the IRQ vector is dead data anyway | `$FFFE: .dd2 BrickShatterEnvData+6` = `$FFF0`, inside CHR/data |

So a 6502 instruction boundary is the only place anything can happen, and the only thing that can happen there is
"the next instruction". **No store anywhere can land between `sta $07` ($8E14) and `jmp ($0006)` ($8E16).**

## 2. The only control-transfer hole: `JumpEngine`

One indirect jump in the whole ROM (`grep "jmp ("` → 1 hit):

```
8e04  asl A                             ; index*2   (mod 256: A >= $80 wraps)
8e05  tay
8e06  pla / sta $04 / pla / sta $05     ; $04:$05 := address of the *third byte* of the jsr (return-1)
8e0c  iny / lda ($04),y / sta $06       ; $06 := ROM[base+1+2i]
8e11  iny / lda ($04),y / sta $07       ; $07 := ROM[base+2+2i]
8e16  jmp ($0006)
```

* The table is **in ROM, immediately after the `jsr`**: `base = jsr_addr+2`, entry *i* at `base+1+2i`.
* The read window is therefore `base+1 .. base+255` — the ≤128 bytes of ROM following the call site.
* `JumpEngine` is a **tail call**: `pla/pla` consumes the jsr's return address, so the dispatched routine's `rts`
  returns to the caller's caller. An edge relation must model this (`jsr JumpEngine` ⇒ the frame is *popped*, and
  there is no edge to `jsr_addr+3`).

18 call sites (`tools/jumpengine_tables.py` enumerates them from the listing), and **every index is game state**
— i.e. exactly the bytes a wild store would corrupt:

| site | index expression (RAM) | table len |
|---|---|---|
| `$8215` | `OperMode` `$0770` | 4 |
| `$8234` `$83A3` `$921B` `$AEDF` | `OperMode_Task` `$0772` (four *different* tables, same variable) | 4 / 5 / 3 / 4 |
| `$856A` | `ScreenRoutineTask` `$073C` | 15 |
| `$92C8` | `AreaParserTaskNum-1` `$071F` | 8 |
| `$9664` | `$00+$07` (page-0 scratch sum) | 47 |
| `$9743` | `AreaStyle` | 5 |
| `$B04C` | `GameEngineSubroutine` `$000E` | 13 |
| `$B34E` | Y (climb/slide state) | 4 |
| `$BDBD` | block number (`cmp #$09; bcc`, then `sbc #$05`) | 9 |
| `$C27F` | Y (enemy type) | 55 |
| `$C7A8` `$C88F` `$C907` `$C987` | `Enemy_ID`-based (`-$12`, `-$14`, `,x`, `-$24` for large platforms) | 8 / 34 / 21 / 7 |
| `$D2E5` | `StarFlagTaskControl` (`cmp #$05; bcs` guard) | 5 |

**Worked example, from the listing alone.** `ScreenRoutines` (`$8567`) has 15 entries at `$856D..$8589`, and
`$858B` is `20 20 82` (`InitScreen: jsr $8220`). With `A = 15 = $0F` (i.e. exactly its table length, so `y = 30 =
$1E`, first read at +31): `y = 31` → `$06 = ROM[$858B] = $20`, `y = 32` → `$07 = ROM[$858C] = $20`, so
`jmp ($0006)` = **`$2020`**, a
mirror of the PPU register at `$2000` (`PPUCTRL`). One corrupted byte (`ScreenRoutineTask = $0F`) puts `pc`
outside ROM with **no** wild store, **no** write to `$06/$07`, and **no** page-7 involvement.

Enumerating all `18 × 128 = 2304` dispatch values from the ROM bytes:

| target class | slots | share |
|---|---|---|
| intended entry (`A < table length`) | **251** | 11% |
| ROM garbage (`A ≥ length` but target ≥ `$8000`, mid-routine) | **962** | 42% |
| RAM `$0000-$07FF` (instruction fetch from work RAM = ACE) | **410** | 18% |
| I/O + expansion `$2000-$7FFF` (ppu/apu/controller registers) | **492** | 21% |
| other non-ROM (`$0800-$1FFF` mirrors, open bus) | **189** | 8% |

and the bound is **tight at 18 of 18 sites**: `A = table length` — the smallest value an off-by-one store can write
— already produces a non-ROM target at every single site (e.g. `OperMode = 4` → `$00A0`, `OperMode_Task = 4` →
`$2004`, `AreaParserTaskNum-1 = 8` → `$26EE`, `StarFlagTaskControl = 5` → `$05A0`). That matters twice:

* it says the I1 bounds cannot be loosened: "`index ≤ len`" is already an ACE at every site;
* it says the *garbage ROM* class (42%) is the more insidious one — `pc` stays in `$8000-$FFFF`, so this is where
  the 2014 game-end-glitch style ACE lives, and no region test can see it. Only the edge relation can (I2).

In-range indices can never do this, and that half is now **machine-checked**: `NesMario/Bounds/Dispatch.lean`
(56 theorems, generated by `tools/jumpengine_lean.py`, no imports, no axioms, `by decide`, ~1.3 s) states
`sXXXX_entries_in_rom` for all 18 sites and all 251 intended entries, and `sXXXX_tight` for the 18 witnesses above,
carrying the two offending ROM bytes as literals. So the ROM side of I1 is not "mechanically checkable", it is checked.
So the dispatch obligation is exactly:In-range indices can never do this: the 18 tables hold ROM routine addresses (mechanically checkable, ~100 entries).
So the dispatch obligation is exactly:

```
I1  ∀ sites, index < len(table)      -- 18 small arithmetic facts about RAM state
```

## 3. The three obligations, and where `pc ≥ $8000` sits

* **I1 (dispatch range).** Above. This is where ACE is born and the *only* spontaneous non-ROM control transfer.
  It splits into a ROM half — "the tables hold ROM addresses" — which is *proved* in `NesMario/Bounds/Dispatch.lean`,
  and a RAM half — "the index is `< length` whenever the site executes" — which is what a route has to establish.
* **I2 (edge legality / call–return integrity).** Every `pc` value is an instruction boundary of a real routine,
  and every `rts`/`rti` returns to the address its `jsr`/interrupt pushed (shadow stack; stack pointer stays in
  `$0100-$01FF`; `JumpEngine` tail-call rule). `pc ≥ $8000` is a **corollary** of I2, not a substitute for it.
* **I3 (store legality).** Every executed store's target is in the legal set for that site, e.g. `sta $0700,y`
  with `y ≤ $6F`, and `InitializeMemory`'s `sta ($06),y` with `$06 = 0`, `$07` = page, `y` from start..0 (see §4).

Logical relations that matter for how L6 is stated:

1. `I2 ⟹ 0x8000 ≤ pc ≤ 0xFFFF ⟹` no instruction is ever fetched from work RAM, PRG RAM (`$6000-$7FFF`), or
   register space. So region-tests are *implied*, not assumed.
2. `0x8000 ≤ pc` does **not** imply I2. A single wrong `rts` that happens to land inside a valid ROM routine
   keeps `pc` in ROM while executing data-as-code; the real 2014 game-end-glitch ACE does precisely this and only
   escapes to RAM later. A region test cannot see it — only an edge relation can.
3. I1 ∧ I3 are independent of I2: I3 alone corrupts tiles/timers/entities (a *glitch*, still legal code), I1 alone
   jumps into ROM data. "No ACE" ≠ "no glitch"; the objective needs no-ACE **and** route legality, and L6 buys the
   former.
4. Granularity matters. `Nes.step` (`NesMario/Nes.lean:53`) is per instruction, so I1/I2 are stateable on `Nes`
   with `pc` at `NesMario/Machine.lean:44`. The frame abstraction carries `pc` only **at frame boundaries**
   (`GameState.pc`, `NesMario/Frame.lean:49`; `GameState.next`, `NesMario/Frame.lean:208`), so on `GameState` you
   can prove only the boundary form — which is blind to a one-frame excursion that returns to ROM. State that
   explicitly in any theorem rather than silently weakening "no ACE" to "no *persistent* ACE".

Sketch of the honest statements:

```
-- weak, boundary-level, provable on the abstraction:
def NoAceFrame (rom) (pads) : Prop := ∀ n, 0x8000 ≤ (runFrames rom pads n).pc
-- the real thing, per instruction, on the exact model:
def LegalEdges (rom) (pads) : Prop := ∀ k, EdgeOk (trace rom pads k)
```

## 4. Measured: the page-7 band is not an invariant (and never could be)

Handoff L6 premise: *"`(r - init) mod 256 ∈ {0,1,2}` over all 256 bytes of page 7 would kill most wild stores, and
the NMI's own `lda #$00; sta $00-$076F` sweep bounds page 7 from above at `$076F`."*

The clear loop is **not** in the NMI. It is `InitializeMemory` (`$90CC`), called from `ColdBoot` (`$802B`),
`InitializeGame` (`ldy #$6F`, `$8FCF`) and `InitializeArea` (`ldy #$4B`, `$8FE4`); it is an *indirect* store loop

```
90cc  ldx #$07 / lda #$00 / sta $06     ; $06 = 0
90d2  stx $07                            ; $07 = page, 7 down to 0
90d4  cpx #$01 / bne ...                 ; on page 1 ...
90d8  cpy #$60 / bcs SkipByte            ; ... skip $0160-$01FF
90dc  sta ($06),y                         ; y from start..0
```

i.e. (a) a level-load-time routine, not per frame, (b) `y` is the *start* of the sweep, so `ldy #$6F` clears
`$0700-$076F` and `$0770-$07FF` is simply never cleared, (c) it says nothing about later writes.

Measured on the full TAS (`tools/noace_page7.py`; 17868/17868 frames, per-frame snapshots of `$0700-$07FF`):

| claim | result |
|---|---|
| page 7 above `$076F` stays clear | **false** — 74 of 128 bytes non-zero at a frame boundary; `$0778`→`$90`, `$078F`→`$CF`, `$07FF`→`$A5` (that is `WarmBootValidation`, set at `$8036` and deliberately preserved) |
| all deltas in `{0,1,2}` | **false** — 125/256 bytes violate; page-7 max value `$FF`; 15 bytes reach ≥ `$F0` |
| worst cases | `$07A7-$07AD` (`PseudoRandomBitReg`, advanced every frame) and `$071C/$071D` (sound frequency) take **all 256** values |
| and the 131 bytes that do satisfy the band | 171 bytes never leave `0` in this run, so for them the band is vacuous: it constrains the dead bytes, not the live ones |

As a run-invariant over *arbitrary* inputs the band dies on the first RNG increment; as a fuzz detector it flags the
nominal TAS. Conclusion: **a value/rotation band on page 7 cannot be a no-ACE hypothesis.** Drop it.

## 5. What replaces it

1. State no-ACE over **stores and dispatches**, not over page-7 *values*: (I1) 18 index bounds, (I3) per-site store
   target sets. That is finite, static, and is what the ROM actually does.
2. Start with I1 — it is 18 small `index < len` facts about the writers of `$073C`, `$0772`, `$071F`, `$0770`,
   `$000E`, `$0000+$0007`, `Enemy_ID`, and it needs no store analysis.
   Positive control for an I1 checker: force `$073C = $0F` at a frame where `ScreenRoutines` runs and observe
   `pc = $2020` (§2). Needs a `pc`-exposing tracer — `tools/cynes_trace/` has one, and the Lean exact model has
   `Nes.pc`.
3. Then I2 (shadow stack + `JumpEngine` tail-call rule); this is the part that makes `OperMode = 2 ⟹ axe touched`
   a theorem about runs rather than about a route.
4. Prove the *RAM* half of I1: for each of the 18 sites, every writer of its index variable respects the bound
   (or, weaker but per-run checkable: along the 4:54 replay, `index < length` at every dispatch). Then I1 is closed and
   `NesMario/Bounds/Dispatch.lean` supplies the ROM half for free.
5. I3 last, over the bytes that matter — `$0000-$0007` (dispatch + dispatch pointer), `$0100-$01FF` (return
   addresses), `$000E`, `$0700-$074F` — which is precisely **not** "page 7 as a whole".

## 6. Corrections to `notes/54-handoff.md` §L6

| handoff claim | status |
|---|---|
| "the NMI's own `lda #$00; sta $00-$076F` sweep" | **wrong routine/shape**: `InitializeMemory` (`$90CC`), `sta ($06),y`, run at load; NMI (`$8082`) has no page-7 clear |
| "`(r - init) mod 256 ∈ {0,1,2}` on all 256 page-7 bytes" | **falsified** by measurement (§4) |
| "the NMI's sweep bounds page 7 from above at `$076F`" | **misleading**: `$0770-$07FF` is never cleared and is live (74 bytes non-zero; `$07FF` is the warm-boot flag) |
| "18 `jsr JumpEngine` sites, plus the call site" | **confirmed 18**; the extra data an edge table needs is each site's **table length** and index source (§2) |
| "`$DE15` is not the only writer of `OperMode`" | still true, and §2 is why it matters: a wild store to `$0770` becomes an out-of-range dispatch, i.e. an ACE-grade event, not a mode change |
| "an indirect store in `InitializeMemory` reaches `OperMode`" | true and **bounded**: `$06=0`, `$07`=page, `y` 0..start ⇒ target set is pages 0-7 minus `$0160-$01FF`. Good news for I3, not a hazard |

## 7. Open

- ~~Table lengths~~ **done** (`tools/jumpengine_tables.py --lengths`, cross-checked against the generated Lean:
  the inferred length is where the entry list stops being line-start addresses, and it coincides with the first wild
  `A` at all 18 sites). Still open: writer value ranges — the RAM half of I1 — i.e. for each site, the set of values
  its index variable can hold when the site executes (several are already guarded by `cmp`/`bcc`, e.g. `$BDBD`
  `cmp #$09`, `$D2E5` `cmp #$05`).
- Prove "no store reaches `$06/$07` while a dispatch is pending" is *vacuous* — it follows from §1 (single thread),
  but worth stating once formally (no IRQ, NMI masked/re-enabled around `rti`, so no instruction boundary in the
  window is a preemption point).
- `$FFF0` IRQ vector lands in data: harmless today (no `cli`, APU IRQ inhibited), but it is the second
  control-transfer hole if anything ever enables IRQs; note it as an assumption.
- Tooling: `pc`-exposing positive control (poke `$073C=$0F` → `pc=$2020`).
