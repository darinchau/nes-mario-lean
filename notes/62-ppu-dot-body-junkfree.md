# 62 — The PPU dot body is junk-free (stage 1's PPU residue closed)

Status: **PPU residue of stage 1 closed.** `NesMario/Proofs/StepCongPpu.lean` proves all eight
fields of `PpuDotBodyJunkFree` (`NesMario/Proofs/StepCong.lean:296`), with
`[propext, Classical.choice, Quot.sound]` and no `sorry`.  `lake build` is green (65 jobs) and the
module is in the default build graph via `NesMario/Proofs/Stage1.lean`'s import.

This is the "mechanical" step the handoff promised (`notes/54-handoff.md`, L5): no new modelling
input, no new interpretation of the hardware, only a proof of the already-written pipeline.

## 1. What was missing

`StepCong`'s module docstring (item 2) records the obstacle: the eight dot-body functions are chains
of `let`s over the whole 84-field `Nes` record.  The `junky` tactic zeta-expands the chain, so the
first `let s := {…84 fields…}` inlines the record literal into every later guard and the record-eta
comparison blows past 2M heartbeats.  The committed fix was to split each chain into single-`if`
cells and prove the cells; S6 did that for `decayStep`'s three layers (`ds1`/`ds2`/`ds3` were the
sketch) but stopped there.

## 2. The cell framework (`NesMario/Proofs/StepCongPpu.lean:75-140`)

Six combinators, each proved once:

| Combinator | Shape |
|---|---|
| `Junky.ite {c : Nes → Bool} (hc : ∀ n c' d', c (n.setJunk c' d') = c n) (hf) (hg)` | `if c n then f n else g n`, Bool guard |
| `Junky.iteP {p : Nes → Prop} [DecidablePred p] (hp : ∀ n c d, p (n.setJunk c d) ↔ p n) (hf) (hg)` | `if p n then f n else g n`, Prop guard |
| `Junky.pre {p : Nes → α} (hp) (hf : ∀ a, Junky (f a))` | `fun n => f (p n) n`, a junk-free summary `p` of the incoming state |
| `Junky.preComp {p} (hp) (hf) (hg : Junky g)` | `fun n => f (p n) (g n)`, summary plus the state after the previous cell |
| `Junky.comp` (from `StepCong.lean`) | the chain itself |
| `junky_upd` (macro) | a cell that is a plain record update |

Two facts make every cell instantiable:

* **Guards are `rfl`-invariant.**  `(n.setJunk c d).f` reduces to `n.f` definitionally for every
  non-junk field `f`, so any guard reading only `dx`/`dy`/`rend`/`maskOn`/`wrDelay`/… satisfies
  `hc` by `rfl` (Boolean guards) or `rfl` on the `Iff` (Prop guards).  This is precisely what the
  `junky` tactic cannot exploit once the chain is expanded — inside a cell it is a one-liner.
* **The composition is definitionally equal to the model.**  `let s := f n; let k := …; body` is
  `body k (f n)` after zeta, so `(preComp … )`/`pre` applied to the cells is defeq to `Ppu.loadBg`,
  `Ppu.tick`, … unchanged.  **No model statement is restated, and `Ppu.lean` is untouched.**

`junky_upd` is `intro n c d; simp only [Nes.setJunk, Nes.setJunk_ite, Nes.setJunk_vread,
Nes.setJunk_maskOn, Nes.setJunk_inRange]; try rfl`.  Do **not** use a full `simp` there: with the
`Junky` cell hypotheses in scope, `simp` rewrites with them and mangles the record literal into a
partial `bs0 := n.bs0 <<< 1` update with the wrong fields (cost one compile round).

## 3. The cells per function

| Function | Cells |
|---|---|
| `Ppu.loadBg` | `update_background_shifters` + a 6-branch dispatch over `p = (dx &&& 7, rend)`: `!rend` (skip), pipelined fetch (`k = 1`), attribute (`k = 3`), pattern low (`k = 5`, `k = 7`), `k = 0 → incX` |
| `Ppu.decayStep` | three `dcN > 0` countdowns (the S6 `ds1..ds3` layers) |
| `Ppu.tickCommon` | `rendDelayed ≠ rend` (+ inner OAM-`oamPtr` increment, captured on `rend`), `rend ≠ maskOn`, write delay (`wrDelay > 0` with the `t→v` copy), read delay |
| `Ppu.dotVisible` | `loadBg` window, `incY`/`resetX`, `updFg` window, `clearFg`/`evalFg`/`loadFg` ladder, `blend` window — all on the captured dot `x = dx` |
| `Ppu.dotPrerender` | `x = 1` vblank/NMI clear, `loadBg`, `incY`/`resetX`/`resetY`, `x > 1` `updFg`/`loadFg` ladder, `rend ∧ x = 339 ∧ oddLatch → dx := 340` |
| `Ppu.tickWrap` | `dx := 0; dy+1`, `dy > 261 → decayStep`, `resetFg`, `dy = 261` flags, `tickCommon` |
| `Ppu.tickNoWrap` | `dx+1`, then the `dy < 240` / `(240,0)` / `dy = 261` / `(241,1)` frame-start ladder, then `tickCommon` |
| `Ppu.tick` | `dx > 339` wrap/no-wrap split |

One primitive was not in the S6 list: **`Ppu.updFg`** is a `foldl Ppu.updFgOne` over
`range fgCountNext`, not a single `if`.  It needs `junky_foldl_updFgOne : ∀ l, Junky (fun n =>
l.foldl Ppu.updFgOne n)` (induction on the list, `Junky.comp` with `updFgOne_j`) plus a `pre` on
`(fgOn, fgCountNext)`.  `updFg_j` depends only on `[propext, Quot.sound]`.

## 4. Compile-round lessons (all mechanical, worth keeping)

1. `exact Junky.comp ?_ (Junky.comp ?_ …)` fails: "don't know how to synthesize placeholder".
   Name each cell with `have hN : Junky (…) := …` and compose bottom-up
   (`Junky.comp h5 (Junky.comp h4 (Junky.comp h3 (Junky.comp h2 h1)))`) — then `f`/`g` are inferred
   from the leaves.
2. Spell the `if` nesting **outer-condition-first**.  `if a then X else if b then Y else Z` is
   `ite a X (ite b Y Z)`; writing the inner `have` first gives a type error at the outer `refine`.
3. `if c then` with `c : Bool` elaborates to `ite (c = true)`, a **Prop** `if`; `if x < 65 then`
   on a `UInt16` is also a Prop `if`, while `x < 65 && …`, `x == 256`, `!b`, `a != b` are Bool
   guards.  Use `iteP` for the Prop forms and `ite` for the Bool forms.  Mixing them is a hard type
   mismatch: "has type `Junky fun n => if decide (…) = true then …` but is expected to have type
   `Junky fun n => if … then …`".
4. The `_j` lemmas live in the `NesMario` namespace (`incX_j`, `resetFg_j`, …), not under `Ppu.`;
   only the model functions are `Ppu.*`.  `zeros` is also `NesMario.zeros`, not `Ppu.zeros`.
5. A composition must include **every** cell: `tickNoWrap = tickCommon ∘ ladder ∘ inc` (the first
   attempt dropped `tickCommon` and the final `exact` failed).
6. The default `lake build` target only compiles modules reachable from the exes: a new module is
   invisible until something imports it (`lake build NesMario.Proofs.StepCongPpu` = 19 jobs; after
   `Stage1.lean`'s import the default build is 65 jobs).  Wire the import with the proof, not later.

## 5. Where this leaves stage 1

* Done: `abs_eq_iff` 77 conjuncts, forced-field lemmas, `concretize_abs_eq_iff`, `ofINes_junk`,
  `step_respects_concretize`, `step_clean_abs`, `next_eq_abs_step` (note 61), and now the whole PPU
  dot body (`ppuDotBodyJunkFree`).
* Still open for `CongF (step pad)`: the CPU/bus/APU assembly (`JunkyM`/`JunkyG` for `rawRead`,
  `rawWrite`/mapper, `cpuTick`'s cycle loop, `Ppu.tick`) and the `stepAux` fuel induction; `apuTick`
  and `setFault` are only `CongF` (they write the junk fields), so that layer must be stated with
  `CongF`/`clean`, not `Junky`.  Then stage 2: `frameBoundary` preservation over frames.
* `PpuDotBodyJunkFree` now has an inhabitant, so any statement that takes it as a hypothesis can be
  used unconditionally by `exact ppuDotBodyJunkFree`.  Nothing consumes it as a hypothesis today
  (the reference was only docstring-level), so this commit is purely subtractive for the residue.

Tracked: PR #3 (this branch) and follow-up issue #2 (CPU/bus/APU assembly + `stepAux` fuel loop,
then stage 2 `frameBoundary` preservation).
