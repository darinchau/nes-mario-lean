# 45 — Does `step` commute with `abs`? (T1 validation, stages 0–3)

Status: **stage 0 PROVEN, stage 3 PROVEN (conditional), stage 2 PARTIAL (PPU level proven, loop level
not), stage 1 CLOSED modulo `CongF (step pad)`** — see §9 / note 61 for the close.  The machine-level
residue of stage 1 is now only the CPU/bus/APU assembly plus the `stepAux` fuel loop: the 8
`PpuDotBodyJunkFree` fields that §8.3 left open are proved in note 62.  This note is the honest map:
what is proved, how, and exactly which lemma each remaining piece needs.

Task: validate the frame abstraction `NesMario/Frame.lean` (T1, note 33) for the requested claim

```
concretize rom (abs n) = .ok n  →  abs (step pad n) = GameState.next rom pad (abs n)
```

## 0. Gates

| Gate | Command | Result |
|---|---|---|
| G1 `lake build` | `lake build` | **PASS** (32 jobs; no `sorry`, no new `axiom`, no `native_decide`) |
| G1 axioms | `lake env lean .cache/ax.lean` (`#print axioms` on all main theorems) | **PASS** — every theorem: `[propext, Classical.choice, Quot.sound]` |
| G2 stage 0 | `NesMario/Proofs/Basic.lean` | **PROVEN** |
| G2 stage 1 | `NesMario/Proofs/{Stage1,Reach}.lean` | **CLOSED modulo `CongF (step pad)`** — §9 / note 55 (was PARTIAL in §4; the §4 lemmas remain the pipeline side) |
| G2 stage 2 | `NesMario/Proofs/Boundary.lean` | **PARTIAL** — see §3 |
| G2 stage 3 | `NesMario/Proofs/Reach.lean` | **PROVEN** (conditional on §4) |
| G3 difftest (full TAS) | `python tools/difftest.py` | **PASS** `17868 frames in 226276 ms, cycles 532143058` / `OK: 17868 frames identical (Lean frame k == cynes frame k+0)` |
| G3 ace_fuzz | `python tools/ace_fuzz.py --seed 1234` | **PASS** `PASS: 0 gate failures (200 ROMs), 0 opcodes uncovered`, `wild (RAM execution) corpus: 20/20 RAM-identical` |
| G4 this note | — | done |

`#print axioms` output (verbatim, `.cache/ax.lean`):

```
'NesMario.step_factors_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
'NesMario.abs_concretize' depends on axioms: [propext, Classical.choice, Quot.sound]
'NesMario.Ppu.tick_frameReady' depends on axioms: [propext, Classical.choice, Quot.sound]
'NesMario.Ppu.tickNoWrap_frameReady' depends on axioms: [propext, Classical.choice, Quot.sound]
'NesMario.Ppu.tick_frameReady_new_dy' depends on axioms: [propext, Classical.choice, Quot.sound]
'NesMario.Ppu.loadBg_frameReady' depends on axioms: [propext, Classical.choice, Quot.sound]
'NesMario.Ppu.blend_frameReady' depends on axioms: [propext, Classical.choice, Quot.sound]
'NesMario.next_correct_of_concretize' depends on axioms: [propext, Classical.choice, Quot.sound]
'NesMario.next_correct_reachable' depends on axioms: [propext, Classical.choice, Quot.sound]
'NesMario.next_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 1. Stage 0 — `GameState.next` factors through `abs` (PROVEN)

`NesMario/Proofs/Basic.lean`:

* `abs_eq_iff (n n' : Nes) : abs n = abs n' ↔ n.ram = n'.ram ∧ … ∧ n.oamPtr = n'.oamPtr` — the exact
  57-field list of `abs` (needed to turn an `abs`-hypothesis into field equations).
* `abs_concretize` (pre-existing in `NesMario/Frame.lean`): `concretize rom g = .ok n → abs n = g`.
* `withPipe (n) (p) ` + `abs_withPipe : abs (withPipe n p) = abs n` — overwriting the 21 PPU pipeline
  fields does not change `abs`.  This is the shape in which the stage-1 statement is best proved
  (`step pad n' = withPipe (step pad n) m → abs (step pad n') = abs (step pad n)`).

The literal requested statement is definitional (the task anticipated this) and is stage 3 below.

## 2. Model refactors made *for provability* (gated by G3)

The model had no equation lemmas, so nothing could be proved about it.  Changes (all behaviour-pinned
by G3, which was re-run after them):

| File | Change | Why |
|---|---|---|
| `NesMario/Nes.lean` | `step`'s `Id.run do / for _ in [0:fuel] / return` loop → plain recursion `stepAux (pad) : Nat → Nes → Nes`, `step pad n fuel := stepAux pad fuel {n with pad1 := pad}`, plus `stepAux_zero/_succ/_of_frameReady/_of_not_frameReady` | the `ForInStep` desugaring has no usable equations (`#print step` = `forIn [:fuel] (none, n) …`), so no induction on `fuel` was possible |
| `NesMario/Ppu.lean` | `tick` split into `tickWrap` / `tickNoWrap` / `dotVisible` / `dotPrerender` / `tickCommon` (same order) | `let mut`/`Id.run` in `tick` blocked all reasoning; `frameReady` is now settable in exactly one branch |
| `NesMario/Ppu.lean` | `blendGo` helper for the sprite-0 scan (recursion instead of `Id.run do` + `for`) | same |
| `NesMario/Ppu.lean` | `updFg` = `List.foldl updFgOne` | same (foldl induction) |
| `NesMario/Ppu.lean` | `loadBg` restructured: shift into `s` first, then `if`-chain on `k := n.dx &&& 7` extending `s`; branches read only fields on which `s` and `n` agree | `match` under a projection is not splittable in Lean 4.36 (`split` cannot see `(if … then A else B).dy`), and the `match` scrutinee was itself an `if` |
| `NesMario/Ppu.lean` | `evalFg`'s `match n.evalStep`, `loadFg`'s `match n.dx &&& 7`, `blend`'s `match blendGo …` → equivalent `if`-chains | same |
| `NesMario/Ppu.lean` | `tickNoWrap`'s last branch tests `n0.dx == 0` instead of `n.dx == 1` (with `n = {n0 with dx := n0.dx + 1}`) | `(x + 1 == 1) = (x == 0)` is true in modular `UInt16`, but not provable with the lemmas available; the `n0.dx == 0` form makes `tickNoWrap_frameReady` a case split |
| `NesMario/Frame.lean` | `GameState` extended with `ta : UInt16`, `rm : UInt8`, `pad2 : UInt8`; `abs`/`concretize`/`abs_concretize`/`frametool` updated | `ta`/`rm` are CPU scratch registers live only *within* one instruction, and `pad2` is echoed through `writeCpu $4016`; making them part of the abstract state removes three would-be proof obligations (§4, "what would otherwise be needed") |
| `NesMario.lean` | additive imports of `NesMario.Frame`, `NesMario.Proofs.{Basic,Boundary,Reach}` | so `lake build` builds them (and so does the `nesmario` exe, which is what `tools/difftest.py` drives) |

`GameState` is now 57 fields; `frametool` still runs (`lake build` green) and the frame-abstraction
statistics of note 33 are unchanged because the three added fields are `ta`/`rm`/`pad2` (whose
`abs`-equality follows from `abs_eq_iff`).

## 3. Stage 2 — `AtFrameBoundary` (PPU level PROVEN, loop level PARTIAL)

`NesMario/Proofs/Boundary.lean`:

```lean
theorem Ppu.tick_frameReady (n : Nes) :
    (tick n).frameReady = (n.frameReady || (n.dx == 0 && n.dy == 241))     -- PROVEN
theorem Ppu.tick_frameReady_new_dy (n) (h1 : n.frameReady = false)
    (h2 : (tick n).frameReady = true) : (tick n).dy = n.dy                -- PROVEN
theorem Ppu.tickWrap_dy (n) :
    (tickWrap n).dy = if n.dy + 1 > 261 then 0 else n.dy + 1              -- PROVEN
```

plus the frame rules `⟨helper⟩_frameReady` / `⟨helper⟩_dy` for `vwrite incX incY resetX resetY loadBg
resetFg clearFg evalFg loadFg updFgOne foldl-updFgOne updFg blend decayStep dotVisible dotPrerender
tickCommon tickWrap tickNoWrap` (all PROVEN, `@[simp]`).

How they are proved: every helper is an `if`-chain of struct updates, and Lean's `split` **cannot**
see through a projection, so the two workhorse lemmas are

```lean
theorem Ppu.ite_proj_dy (c : Prop) [Decidable c] (A B : Nes) :
    (if c then A else B).dy = (if c then A.dy else B.dy)
theorem Ppu.ite_proj_frameReady … : (if c then A else B).frameReady = (if c then A.frameReady else B.frameReady)
```

after which `simp [helper, ite_proj_frameReady]` discharges each frame rule (this is also why the
`match`es had to become `if`s: `match` under a projection is not splittable at all).

`AtFrameBoundary` (defined at the end of `Boundary.lean`) is the intended invariant: `frameReady =
false`, `241 ≤ dy ≤ 250`, `dx ≤ 340`, `fault = none`, `frozen = false`.

**What is missing for `step_preserves_boundary`:** lifting the per-dot facts through
`Cpu.cpuTick` and the `stepAux` fuel loop needs

1. *frame rules at the `M = StateM Nes` level*: `((Cpu.apuTick n).dy) = n.dy`,
   `((Cpu.readCpu n a).1).frameReady = n.frameReady`, and the same for `writeCpu`, `rawRead`,
   `rawWrite`, `rawDummy`, `dma`, `rd/wr/fetch/…` and the 81 `exec` opcodes.  These are mechanically
   the same `ite_proj_*`-style proofs but there are ~40 of them, and they must be stated over
   `(fun n => (f n).1.dy)`-shaped terms (i.e. about `StateM` binds) — I did not get this battery done.
   Splitting a `match` **on the opcode / on the address** (`UInt16`/`UInt8`, 256 + 65536 branches) is
   the blocker: it needs a `decide`-free case analysis (`match ... with | 0 => … | 255 => …` chains),
   which is another mechanical refactor of `Cpu.lean` (not attempted: `Cpu.lean` is shared code).
2. *a dots-per-`cpuTick` bound*: the instruction that consumes the latch keeps running, so `dy` after
   the frame may be 241 + k.  The `at most K dots` fact needs `dy` arithmetic over `UInt16`
   (`tickWrap_dy` is in `UInt16` and `omega` does not handle `UInt16`), i.e. a `toNat` transfer.  Note
   33 measured `dx ∈ [1,30]` at the boundary on the TAS, so `K` is small, but nothing in the model
   bounds it; a 256-byte OAM DMA straddling the boundary can add ~1542 dots (5 lines), which is why
   `AtFrameBoundary` allows `dy ≤ 250` rather than `dy = 241`.

## 4. Stage 1 — non-interference (PARTIAL)

Desired: `abs n = abs n' → abs (step pad n) = abs (step pad n')` at frame boundaries (the task's
`step_respects_abs`, with `prg`/`chr` equal).  Equivalent (and the form to prove):
`step pad n' = withPipe (step pad n) m → abs (step pad n') = abs (step pad n)`.

### 4.1 The leak channels (this is the real content, and it is settled)

`abs` forgets 21 + 7 fields.  Reading `Ppu.lean`/`Cpu.lean` field by field, the pipeline can reach
the abstract state through **exactly three** fields:

| Abstract field | Written by | Where it can be written from pipeline data |
|---|---|---|
| `zeroHit` | `blend` (only place) | `blend` reads `bs0 bs1 fgPos fgSh fgCountNext fineX` and `zeroLine`; it is the *only* consumer of the pipeline that feeds an `abs` field |
| `overflow` | `evalFg` (`evalStep = 1` branch), `$2002` read (`regRead 2` clears it) | `evalFg` sets `overflow := true` *unconditionally* when the sprite is in range → no pipeline value is copied |
| `oamPtr` | `evalFg`, `loadFg` (`:= 0`), `regWrite 4 $2004`, `regRead 4 $2004` | `evalFg` moves it by `+1`/`+4` on `oam` data only; `loadFg` pins it to `0` at `dx == 257` |

Everything else is plumbing: `loadBg` writes `bd0-3`/`bs0-3`, `loadFg` writes `fgAddr fgSh fgPos fgAttr
fgDp`, `updFg` writes `fgSh`, `clearFg` writes `fgData`, `resetFg` writes `fgCount fgCountNext fgDp
fgCountNext evalStep zeroLine zeroShould`, and `regRead`/`regWrite`/`readCpu`/`writeCpu` read **no**
pipeline field.  So a partial stage-1 theorem of the right shape is

```lean
theorem tick_absNZ (n n' : Nes) (h : absNZ n = absNZ n') : absNZ (tick n) = absNZ (tick n')
-- absNZ := { abs n with zeroHit := false }
```

i.e. one PPU dot is pipeline-independent *once the sprite-0 latch is factored out*.  Not proved here
(it needs the same `M`-level battery plus `blend`'s guard analysis), but the case analysis is now
completely written down: for every dot, `blend` either exits at its first three guards (`zeroHit ||
!zeroLine || !bgOn || !fgOn`, `!rend && v ≥ $3F00`, `x ≤ 8 && !bgLeft`) or `blendGo`/`bs0`/`bs1` are
the only reads.

### 4.2 Dead-field table (boundary at `dy = 241`, `dx ∈ [1,30]`)

`W` = where written, `R` = where read, `verdict` = status at a frame boundary.

| Field(s) | W | R | Verdict |
|---|---|---|---|
| `ta`, `rm` | `Cpu.addr`/`exec` data flow within one instruction | same | **dead** — every opcode writes `ta`/`rm` before reading it (`exec` reads `rm` only after `addr` ran; `branch`/`JMP`/`JSR` read `ta` after `addr` set it). Was the 81-opcode data-flow lemma; avoided by putting them in `GameState` (§2) |
| `cyc` | `apuTick` (`cyc + 1`) | **never read** by the model (`grep -rn '\.cyc' NesMario/`: hits only the two `apuTick` definitions and read-only trace tools `tools/{Fast,Frame,Gate}.lean`) | **dead** |
| `pad1` | `step` entry (`pad1 := pad`) | `writeCpu $4016` strobe | **dead** (overwritten before use) |
| `pad2` | **never written** | `writeCpu $4016` (`sh2 := pad2`) | **live** in principle; put into `GameState` (§2). Note: the real console's port-2 bits are unobservable in SMB, and `concretize` sets `pad2 := 0` |
| `frameReady` | `tickNoWrap` (dot (241,1) only) | `step`/`stepAux` loop | **live by design**, and it is exactly the boundary marker: `step` consumes it. `tick_frameReady` (§3) proves it cannot be stale at the *end* of a frame |
| `frozen`, `fault` | `setFault` (unmodelled IRQ/DMC/`$4015` reads) | `cpuTick` guard, `stepAux` guard | **dead while false**; `AtFrameBoundary` requires `fault = none`, `frozen = false`. This is the one *soundness* caveat of the whole abstraction: a faulted machine silently stops, and `abs` cannot see it |
| `prg`, `chr` | never (ROM) | `readCpu`, `vread` | **must be equal** — hypothesis of `step_respects_abs` |
| `bd0`, `bd1` | `loadBg` dots 1/3 (visible) and 5 & 7 (visible + pre-render line 261) | `loadBg` dot 5/7 of the same line | **dead** at the boundary: refetched at dots 5/7 of line 0 (which does run `loadBg`, `x < 257`) before the first dot-1 injection that uses them on line 1 |
| `bd2`, `bd3` | `loadBg` dots 5/7 | `loadBg` dot 1 of the *next* line (into `bs0`/`bs1` low bytes) | **stale at the boundary** (last fetched on line 239; lines 240–260 run no `loadBg`). Their only use is the line-0 dot-1 injection, whose bits are shifted out of the 16-bit shifters within 16 dots, before `blend` is enabled (line 0 has `zeroLine = false`, see below) |
| `bs0`, `bs1` | `loadBg` (shift every visible dot, low byte at dots ≡1 mod 8) | `blend` (dots 1–256, visible lines, via `bgOpaque`) | **stale at the boundary, but provably washed out**: 16 dots of shifting between the line-0 dot-1 injection and any enabled `blend` |
| `bs2`, `bs3` | `loadBg` (high-byte injection only) | `blend` | **dead**: they are only ever *written* with `(bs &&& 0xFF00)` high bits — and `blend` looks at bit `0x8000 >>> fineX` of `bs0`/`bs1`. (Their stale high bits are only reachable through `bs0/bs1` after 8 shifts ⇒ §`bs0`) |
| `fgData` | `clearFg` (writes `0xFF` at `4·dot` for every visible dot), `evalFg` | `loadFg` (`fgData[dp*4+i]`, `dp < 8`) | **dead**: bytes `0..31` are rewritten on every visible line before dot 65, and `loadFg` reads only `dp < 8` ⇒ indices `< 32` |
| `fgSh` | `loadFg` dots 257–320 (all 16 bytes), zeroed at the `dy == 261` wrap, `updFg` | `blend`, `updFg` | **dead**: line 0's `loadFg` (dots 257–320) rewrites all 16 bytes from `fgData` (= `oam`, abstract) before the first enabled `blend` on line 1 |
| `fgPos`, `fgAttr` | `loadFg` dots 257–320 (all 8 entries) | `blend`, `updFg` | **dead**, same argument |
| `fgDp` | `loadFg` (`:= 0` at `dx == 257`, `+1` at dots ≡7 mod 8) | `loadFg` | **dead**: pinned to `0` at `dx == 257` of line 0 before use |
| `fgCount` | `evalFg` (`+1` per dump), `resetFg` (`:= 0` every line start) | `fgCountNext` | **dead**: zero at every line start |
| `fgCountNext` | `resetFg` (`:= fgCount`) | `blend`, `blendGo`, `updFg` | **dead**: at line 0 it equals line 261's `fgCount` = `0` (nobody dumps on line 261) ⇒ `blendGo n 0 8 = none` ⇒ **`zeroHit` cannot be set on line 0**, which is what protects the stale shifters |
| `fgRdDelay` | `evalFg` (dot-wise, `:= 3` then decremented) | `evalFg` | **dead** in the washout sense: it is decremented on every even dot of a visible line, so it is `0` within 3 dots of line 1 |
| `fgAddr` | `loadFg` dot 5 | `loadFg` dots 5 and 7 (same dot) | **dead** |
| `zeroLine` | `resetFg` (`:= zeroShould`, every line start) | `blend` (guard) | **stale at the boundary** (= line 261's `zeroShould`) but **provably `false` at line 0**: `zeroShould` is reset at every line start and nothing sets it on line 261 (no `evalFg` there) |
| `zeroShould` | `evalFg` branch 0 (`oamPtr == 0 && inRange`), `resetFg` (`:= false`) | `zeroLine` | **dead** (reset at every line start) |
| `evalStep` | `evalFg`, `resetFg` (`:= 0`) | `evalFg` | **dead** (reset at every line start) |
| `oamPtr` | `evalFg`, `loadFg` (`:= 0`), `$2004` read/write | `evalFg`, `regRead/regWrite 4` | **live but abstract**: every write is a function of `oam`, `fgLarge`, `dy` and itself; `loadFg` re-zeroes it at `dx == 257` of line 0 (and line 261) |

Consequence for the *frame* map: on a boundary at `dy = 241` we must survive lines 242…261, the wrap
to line 0, and line 0 up to dot 257 before the pipeline is (re)filled from abstract data, and up to
line 1 before `blend` can touch `zeroHit`.  The table above is precisely the "dynamic dead set" the
task asked for; each `dead` row needs (and has, or can have) a lemma of the form
`f_doesNotRead_X`, each `stale` row needs a washout lemma.

### 4.3 What *is* proved (stage 1, `NesMario/Proofs/NonInterference.lean`)

| Theorem | Content |
|---|---|
| `blendGo_none_of_fgCountNext_zero` | a line with no sprite dumps finds no sprite at `fgPos = 0` |
| `blend_eq_self_of_fgCountNext_zero` / `blend_zeroHit_of_fgCountNext_zero` | such a line is a `blend` fixed point ⇒ **the only pipeline→`abs` write channel is disabled on dump-less lines** (in particular on line 0, where `fgCountNext = 0` by `resetFg` from line 261, which dumps nothing) |
| `tickWrap_zeroHit`, `tickWrap_overflow` | the wrap dot that opens line 261 clears `zeroHit` and `overflow` |
| `evalFg_overflow` | `evalFg` never copies pipeline data into `overflow` (it only ever sets it) |
| `resetFg_fgCount`, `resetFg_zeroShould`, `resetFg_evalStep`, `resetFg_fgDp`, `resetFg_fgCountNext`, `resetFg_zeroLine` | the per-line reset that makes the pipeline line-local, and `fgCountNext := fgCount` (why line 0 inherits `0`) |

Proof technique that finally worked for the `if`-chains under a projection:
`unfold f; dsimp only; simp only [<facts>]; repeat' (first | rfl | split); all_goals simp_all`.

### 4.4 What would still have to be proved (concretely)

1. `⟨helper⟩_absNZ` for the ~20 PPU helpers + `tick_absNZ` (§4.1) — same shape as §3's frame rules,
   but the projection is `absNZ` (57 fields) rather than a single field.
2. `blend_enabled_absNZ` / `blend_disabled_on_line0` (uses `fgCountNext = 0` at line 0).
3. `loadFg_fills_all` (dots 257–320 write all 16 `fgSh` bytes and all 8 `fgPos`/`fgAttr` entries),
   `clearFg_fills_fgData_32`, `loadBg_fills_bd` (dots 5,7), `loadBg_washes_bs` (16 shifts).
4. `cpuTick_absNZ` (the `M`-level battery of §3 item 1) and the `stepAux` induction,
   `stepAux_absNZ : (∀ k, absNZ (stepAux pad k n) = absNZ (stepAux pad k n'))`.
5. `zeroHit` handling: `zeroHit` is `abs`, and it is read by ROM code only through `$2002`
   (`regRead 2`, which also clears it and sets `decay`).  `step_respects_abs` is therefore *false* if
   the two machines' stale pipelines make `blend` fire on different dots; the path from §4.2
   (bs0/bs1 washed out, line 0 protected) is the argument that they cannot.

So the requested `step_respects_abs` (stage 1) is **not proved**; what is proved is the PPU
latch/position discipline (§3), the *definitional* half (§1), and the stage-3 reduction (§5).  Note 33's
ablation (the pipeline fields are droppable on the full TAS) is consistent with §4.2 — the stale
fields are washed out before first use — but empirical agreement on one trajectory is not a proof,
and the table above shows exactly which two rows (`bs0/bs1` washout, line-0 `blend` lockout) carry the
weight.

## 5. Stage 3 — `next_correct_reachable` (PROVEN, conditional)

`NesMario/Proofs/Reach.lean`:

```lean
def SelfConcretised (rom : ByteArray) (n : Nes) : Prop := concretize rom (abs n) = .ok n

theorem next_correct_of_concretize (rom) (pad) (n)
    (h : concretize rom (abs n) = .ok n) :
    GameState.next rom pad (abs n) = .ok (abs (step pad n))          -- PROVEN
theorem next_correct_reachable (rom) (pad) (n) (h : SelfConcretised rom n) :
    GameState.next rom pad (abs n) = .ok (abs (step pad n))          -- PROVEN
theorem next_eq_of_concretize …                                       -- PROVEN (converse form)
theorem next_commutes (rom) (n) (h : SelfConcretised rom n) (pad) : … -- PROVEN
```

The remaining gap to "for every `n` reachable from `boot rom`, `concretize rom (abs n) = .ok n`" is
*not* definitional: `concretize` resets the fields `abs` forgets (`cyc := 0`, `ta := 0`, `rm := 0`,
`pad2 := 0`, `frozen := false`, `fault := none`, `frameReady := false`, all 21 pipeline fields to their
power-on values), so `SelfConcretised` is exactly "the forgotten fields are non-interfering" — i.e.
stage 1.  This is why stage 3 is reported as PROVEN-but-conditional rather than PROVEN: the statement
is a theorem, but its hypothesis is not yet known to hold on reachable states.

## 6. Files

| Path | Contents |
|---|---|
| `NesMario/Proofs/Basic.lean` | `abs_eq_iff`, `withPipe`, `abs_withPipe`, `concretize_fields`, stage-0 facts |
| `NesMario/Proofs/Boundary.lean` | `ite_proj_*`, all PPU frame rules, `tick_frameReady`, `tickNoWrap_frameReady`, `tick_frameReady_new_dy`, `tickWrap_dy`, `AtFrameBoundary` |
| `NesMario/Proofs/NonInterference.lean` | stage-1 leak localisation (§4.3): `blend` lockout, wrap clears, `evalFg`/`resetFg` facts |
| `NesMario/Proofs/Reach.lean` | `SelfConcretised`, `next_correct_of_concretize`, `next_correct_reachable`, `next_commutes` |
| `NesMario/{Nes,Ppu,Frame}.lean` | provability refactors of §2 (behaviour pinned by G3) |

## 7. Lessons (for the next pass)

* `split` cannot see through a structure projection in Lean 4.36, and there is no mathlib here, so
  `ite_proj_<field>`-style lemmas are the workhorse; `match` under a projection is unsplittable
  outright — define PPU helpers as `if`-chains.
* `Id.run do` with `for … return` has no equation lemmas: any function you want to reason about must
  be a plain recursion (`stepAux`, `blendGo`, `List.foldl`).
* Do the `M`-level (`StateM`) frame-rule battery *first*; it is the bottleneck for both stage 1 and
  stage 2, and it is boring rather than hard: `(⟨primitive⟩ n).1.dy = n.dy` for each of the ~40 CPU
  bus/instruction primitives, over `match`es on opcodes and addresses.
* `UInt16`/`UInt8` arithmetic is a tax: state dot/line facts in `toNat` form or as `if`-equalities
  (`tickWrap_dy`), because `omega` cannot use them and the standard lemmas are not all present.

---

## 8. S6 — the `cyc`/`fault` layer of stage 1 (PARTIAL, with the obstacle characterised)

S6 attacked stage 1 bottom-up: first the *cheapest possible* erasure (`cyc`, `fault` — the two `Nes`
fields that nothing reads), to get the `M`-level battery machinery working, then the PPU pipeline.

### 8.1 What is proved (`NesMario/Proofs/StepCong.lean`, builds, no `sorry`)

| Item | Status |
|---|---|
| `Nes.setJunk n c d` + 82 `@[simp] Nes.setJunk_<field>` projection lemmas | PROVEN |
| `Junky f := ∀ n c d, f (n.setJunk c d) = (f n).setJunk c d` (plus `JunkyG` for `Nes × α`, `JunkyM` for `StateM Nes`) | definition |
| `Junky.id`, `Junky.comp`, `Junky.dxPipe` (pipeline reading the incoming `dx`), `Junky.dxComp` (`f n.dx (g n)`) | PROVEN |
| `junky` tactic: closes `Junky f` for a *single-`if* layer of the model, mechanically | PROVEN to work on 10 definitions |
| `initX`/`incY`/`resetX`/`resetY`/`clearFg`/`resetFg`/`updFgOne`/`evalFg`/`loadFg`/`blend` (`_j`) | 10 PROVEN |
| `Ppu.loadBg`, `Ppu.decayStep`, `Ppu.tickCommon`, `Ppu.dotVisible`, `Ppu.dotPrerender`, `Ppu.tickWrap`, `Ppu.tickNoWrap`, `Ppu.tick` | PROVEN (`NesMario/Proofs/StepCongPpu.lean`, note 62) |
| the CPU/bus (`rawRead` … `cpuTick`, `stepAux`) `JunkyM` chain | **not started** |

### 8.2 Obstacle 1 — `if`-conditions and `Decidable` instances (solved)

The two sides of a `Junky` goal are `f (n.setJunk c d)` and `(f n).setJunk c d`.  For every `if` the
first has condition `C (n.setJunk c d)`, the second `C n` — *propositionally* equal, syntactically
different.  An `ite` carries its `Decidable` instance as an explicit argument, and normalising
*inside* a condition with `dsimp` leaves the instance behind:

```
Application type mismatch: The argument
  instDecidableEqBool (!(n.setJunk c d).rend) true
has type Decidable ((!(n.setJunk c d).rend) = true)
but is expected to have type Decidable ((!n.rend) = true)
```
and after that `rfl`, `simp` and `split`+`simp_all` all fail (errors `simp made no progress` /
`not type-correct under the implicit transparency level`).  This is why the S3 recipe
(`dsimp` + `split`) only ever worked for the shallowest definitions.

**Fix (in the committed `junky` tactic):** never `dsimp` inside a condition.  Normalise with the 82
`Nes.setJunk_<field>` `simp` lemmas (a `simp only` rewrite *does* fix the instance up), then `split`
and discharge each branch with `if_pos`/`if_neg`, which are `Decidable`-instance-polymorphic.
Minimal reproducer that now works but did not before:

```lean
example (n : Nes) (c : Nat) (d : Option String) (A B : Nes) :
    (if n.rend then A else B) = (if (n.setJunk c d).rend then A else B) := by
  simp only [Nes.setJunk_rend]
  split <;> simp_all only [if_pos, if_neg]
```

### 8.3 Obstacle 2 — `let`-chains over the whole record (solved: note 62)

`Ppu.loadBg`/`decayStep`/`tickCommon`/`dotVisible`/`dotPrerender`/`tickWrap`/`tickNoWrap`/`tick` are
chains of `let n := …; let n := …; …`.  Unfolding substitutes each intermediate 84-field record into
the *guards* of the next `if`, and the goal then exceeds even `maxHeartbeats 2000000`
(`timeout at whnf`).  `dsimp` (zeta) makes it worse; not zeta-expanding leaves the `if`s under a
`let`, where `split` cannot reach them.

**Committed plan:** re-express each chain as a composition of single-`if` layers *in the proof file*
(private copies of one `let` each, so the model is untouched), with a small proof that the
composition is the original.  This is validated: for `decayStep` the bridge is literally `rfl`,

```lean
theorem decayStep_eq : Ppu.decayStep = ds3 ∘ ds2 ∘ ds1 := rfl
```

and the three layers are single-`if`s.  `dotVisible`/`dotPrerender`/`tickNoWrap` need the guards'
`x = n.dx` passed as an explicit parameter (their `if`s test the *incoming* `dx`), which is what
`Junky.dxPipe`/`Junky.dxComp` are for; `loadBg` needs its `k = n.dx &&& 7` chain as `lbB…lbF`
layers plus a 6-way case bash for the bridge.  S6 wrote all the layer definitions and bridges but
ran out of budget before the layer `Junky` proofs went through, so they are *not* committed.

**Resolution (note 62).**  The private-layer route was replaced by an in-file *cell* framework:
`Junky.ite`/`Junky.iteP` (one `if`, guard invariant under `setJunk` by `rfl`), `Junky.pre`/`Junky.preComp`
(capture a junk-free summary such as `n.dx`, `n.dy`, `rend`, `(fgOn, fgCountNext)`) and `Junky.comp`.
The composed cells are definitionally equal to the model chains, so there is no bridge lemma at all
(`rfl` on the composition), and no private copy of the layers.  `NesMario/Proofs/StepCongPpu.lean`
proves all eight functions; `Ppu.updFg` (a `foldl`, not a single `if`) needed a separate
`junky_foldl_updFgOne`.

### 8.4 Obstacle 3 — `Id.run do … for` (fixed, model change, gated)

`Cpu.dma` was `Id.run do … for i in [0:256]`, which has no equation lemmas, so nothing can be proved
about a DMA.  It is now `dmaLoop base i fuel n` (explicit recursion, `rfl`-equal to the old loop
body, fuel `256`, `i = 0 … 255`).  Behaviour is pinned by G3 (`tools/difftest.py` on the full TAS —
an OAM DMA runs on every frame — and `tools/ace_fuzz.py`).

Smaller trap: `unfold f` fails when the occurrence is `f k` (partially applied); use
`simp only [f]` or state the goal as `fun n => f k n`.

### 8.5 The 57-field `abs` question (analysis, for the next pass)

`Junky`-style reasoning only removes *dead* fields.  The 20 forgotten PPU pipeline fields are **not**
dead in that sense: `blend` reads `bs0`/`bs1`, `fgPos`, `fgSh`, `fgCountNext`, `zeroLine`; `evalFg`
reads `evalStep`, `fgCount` and `fgRdDelay`; the shifters `bs*`/`bd*` are read by `loadBg`.  So stage
1 for the 57-field `abs` needs a *washout* argument, not a congruence.  Facts established while
working on it (worth keeping — they are most of the washout proof):

* `blend` is inert unless `zeroLine`, and `zeroLine` is `zeroShould` of the previous line
  (`resetFg`).  `zeroShould` is only set by `evalFg`, and `evalFg` is **never called on the pre-render
  line** (`dotPrerender` only runs `updFg`/`loadFg`).  Hence `zeroLine` is **false on every dot of
  line 0**, so stale shifters cannot set `zeroHit` in the line-0 window.  (This is a strictly
  stronger statement than `nonInterference.blend_zeroHit_of_fgCountNext_zero`.)
* For `zeroLine` to be true on line L ≥ 1, `evalFg` must have run on line L-1, i.e. `rend` was true
  at an even dot in `[65, 256)`.  `rend` is `maskOn` delayed one dot, `maskOn ⇒ loadBg shifts`, so a
  window with `rend` on is also a window with shifting.
* Freshness accounting: injections into `bs0`/`bs1` happen at dots ≡ 1 (mod 8) and carry `bd2`/`bd3`,
  which are set at dots ≡ 5 from `bd0` (set at dots ≡ 1 from `v`); a byte injected at dot `j` is
  shifted out of bits 15..8 by dot `j+8` and out of the register by `j+16`.  So the 8 bits `blend`
  masks (`0x8000 >>> fineX`, `fineX ≤ 7`) at dot `d` are a function of `v`, `bgTable`, `chr`, `vram`
  at dots `d-24 … d-8` — provided `rend` was continuously true; that is the lemma to prove.
* `evalStep` and `fgCount` are reset at every `resetFg` (line start), so they are `abs`-determined
  within a line.  **`fgRdDelay` is not reset**, and it gates the 9th-sprite detection in
  `evalFg`'s `evalStep == 1` branch for up to 3 dots — the one place where a stale pipeline field can
  change an `abs` field (`overflow`) on a *reachable* state.  If a counterexample to 57-field `abs`
  exists, that is where to look (sprite-9 exactly at the end of the `evalFg` window).
* `fgData` is refreshed on every visible line *regardless of `rend`*: `clearFg` writes `0xFF` into
  all 32 bytes at the 32 odd dots `1 … 63`, unguarded.  So `loadFg`'s reads at dots 257..320 are
  never stale, which removes the whole `fgData`/`fgSh`/`fgPos`/`fgAttr` half of the washout.

Consequence for the deliverable: the honest route to an unconditional stage 3 is either (a) finish
the washout above (dot-indexed invariants over the frame), or (b) add the 20 pipeline fields to
`GameState`, which makes stage 3 unconditional but makes the "abstraction" nearly the whole machine.
`Junky`-style congruence is the right tool for (b) and for every *other* field, but not for these 20.

### 8.6 `Junky` vs `clean`: which formulation each primitive needs

`Junky f` says `f (n.setJunk c d) = (f n).setJunk c d`, so it requires `f` **not to write** the junk
fields either (`setJunk` overwrites them).  That is false for `apuTick` (`cyc := n.cyc + 1`) and for
`setFault` (`fault := n.fault <|> some msg`), which are exactly the two writers.  For those, and for
the *final* statement, the right form is the `clean`-formula

  `CngF f := clean (f (clean n)) = clean (f n)`

(`Nes.clean` from `Proofs/Cong.lean`), which both writers satisfy by `rfl` because `clean` erases the
field afterwards.  The two forms compose with each other (`CongF.comp`/`Junky.comp`), so the recipe
for the CPU chain is: `Junky`/`JunkyG` for `poll`, `vread`, `regRead`, `readCpu`, `writeCpu`,
`rawRead`, `rawWrite`, `rawDummy`, `busRead`, `dmaLoop` (induction on fuel), and `CngF` only for
`apuTick`, `setFault` and the two outermost wrappers (`stepAux` by induction on `fuel`, `step`).
`readCpu`'s `$4015` branch and `writeCpu`'s `$4015` branch go through `setFault`, so they are
`CngF`/`JunkyG`-mixed and need the `setJunk`-form of `setFault` (`fault := none` on the left).

### 8.7 Gate evidence for S6 (commands and outputs)

```
$ lake build                                             # G1: 44 jobs, OK, no sorry
$ lake env lean <(#print axioms …)>                      # G1: propext, Classical.choice, Quot.sound only
  blend_j / evalFg_j / loadFg_j : [propext, Classical.choice, Quot.sound]
  Junky.comp / Junky.dxComp     : no axioms
$ PYTHONUTF8=1 python tools/difftest.py                  # G3a (Cpu.dma refactor)
  17868 frames in 329971 ms, cycles 532143058
  OK: 17868 frames identical (Lean frame k == cynes frame k+0)      exit 0
$ PYTHONUTF8=1 python tools/ace_fuzz.py --seed 1234      # G3b
  wild (RAM execution) corpus: 20/20 RAM-identical
  PASS: 0 gate failures (200 ROMs), 0 opcodes uncovered
```

`dma`'s behaviour is only exercised with `dmaPending = true`, i.e. on every frame of the TAS — which
is what makes G3a a real gate for it rather than a formality.

## 9. L5 — stage 1 closed (see note 61)

`NesMario/Proofs/{Stage1,Reach}.lean` now carry the closing of stage 1, after `GameState` grew the
20 PPU pipeline fields (57 → 77).  Summary:

* the round trip forgets exactly the seven fields `prg chr cyc pad1 frozen fault frameReady`
  (`concretize_abs_eq_iff`), and its result is `Nes.clean n` (`concretize_abs_clean`);
* **stage 1 is `next_eq_abs_step`**: `frameBoundary` fields + `CongF (step pad)` imply
  `GameState.next rom pad (abs n) = .ok (abs (step pad n))` — proved, axioms
  `[propext, Classical.choice, Quot.sound]`;
* `CongF` (erase `cyc`/`fault`) replaces `Junky` (preserve them); `CongF_ofJunky` bridges the
  `Junky` lemmas already proved here, and `CongF` is the hypothesis that is actually satisfiable
  (`apuTick` writes `cyc`, `setFault` writes `fault`);
* the old stage-3 hypothesis `SelfConcretised` is **vacuous** (it forces `cyc = 0`, which no
  post-boot state has), so `Reach.lean` no longer uses it: `next_correct_reachable` is stated from
  `frameBoundary` + `CongF`.

Still open in this note's terms: `CongF (step pad)` no longer reduces to `PpuDotBodyJunkFree`'s 8
fields (proved in note 62) — it reduces to the CPU/bus/APU assembly around `StepCong`'s primitives
plus the `stepAux` fuel induction — and stage 2 = preservation of `frameBoundary`.
