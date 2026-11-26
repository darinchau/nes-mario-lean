# 82 — L5: the 20 PPU pipeline fields, and the close of stage 1

Status: **stage 1 CLOSED**, up to the single machine-level hypothesis `CongF (step pad)` ("`step`
erases `cyc`/`fault`"), which is the next piece of work and is already reduced in
`NesMario/Proofs/StepCong.lean`. Stage 2 (`frameBoundary` preservation) remains the only *structural*
gap. L5 of [`54-handoff.md`](54-handoff.md) (note number 61: `notes/55` is taken by the L6 scoping note).

Task (handoff, L5): "adding the 20 PPU pipeline fields to the frame summary closes stage 1". Why it
should: `NesMario/Proofs/StepCong.lean`'s 8 dot-body `Junky` obligations are unprovable while
pipeline writes can be read back *inside one step* by fields `abs` forgets; carry the pipeline and
the dot body becomes an internal matter of a single `step`.

## 1. Model change: `GameState` 57 → 77 fields

`NesMario/Frame.lean:123-146`: the 20 fields, appended after `dc2` and before the `deriving`, and
projected in `abs` (`Frame.lean:150+`):

```
bd0 bd1 bd2 bd3            -- background pattern latches (dots 1/3/5/7)
bs0 bs1 bs2 bs3            -- background shifters
fgData (0x20) fgSh (0x10) fgAttr (8) fgPos (8)   -- sprite scan buffers
fgDp fgCount fgCountNext   -- sprite pipeline counters
oamPtr fgRdDelay fgAddr    -- $2003 pointer + sprite-address latches
zeroLine zeroShould        -- line-0 blend lockout latches
evalStep                   -- 0 LOAD_SECONDARY_OAM / 1 INCREMENT_POINTER / 2 IDLE
```

None is architectural, but all 20 are read by `Ppu.tick`/`Ppu.loadBg`, and `zeroHit`/`overflow`
(already carried) are architectural — so the pipeline cannot be dropped (`Frame.lean:119-121`,
`notes/45` §8.5).

`NesMario/Proofs/Basic.lean`: `abs_eq_iff` (`Basic.lean:20`) is now the 77-conjunct field list, and
`NesMario/Proofs/Basic.lean:102-118` documents the seven forgotten fields. The `withPipe` field/lemmas of the
S8 branch are gone: the pipeline is *inside* `abs` now, not a side channel.

## 2. The round trip forgets exactly seven fields

`concretize_abs_eq_iff` (`NesMario/Proofs/Stage1.lean:56`):

```
concretize rom (abs n) = .ok n ↔
  n.prg = base.prg ∧ n.chr = base.chr ∧ n.cyc = base.cyc ∧ n.pad1 = base.pad1 ∧
  n.frozen = base.frozen ∧ n.fault = base.fault ∧ n.frameReady = base.frameReady
```

with `base` the ROM's initial state (`Nes.ofINes rom = .ok base`, `NesMario/Machine.lean:137`). Its
junk values are the structure defaults — `ofINes_junk : base.cyc = 0 ∧ base.fault = none`
(`Stage1.lean:87`) — and `base.cyc = 0` (`NesMario/Machine.lean:53`), `base.pad1 = 0`
(`Machine.lean:65`), `base.frozen = false` (`Machine.lean:47`), `base.frameReady = false`
(`Machine.lean:76`). Five of the seven are constants at a frame boundary; the two free ones are
`cyc`/`fault`, which `step` writes and never reads.

**Lesson (the old WIP branch asserted the opposite and was vacuous).**
`SelfConcretised rom n : concretize rom (abs n) = .ok n` is *unsatisfiable* on reachable states:
`concretize` restores `cyc` from `Nes.ofINes`, i.e. `0`, while every state after the first bus access
has `cyc > 0` (nothing resets it, and `abs` does not carry it). The earlier conditional stage-3
theorem was therefore vacuous. Two repairs are in the tree: `concretize_abs_setJunk`
(`Stage1.lean:73`, the exact freedom `n.setJunk base.cyc base.fault`) and, better,
`concretize_abs_clean` (`Stage1.lean:107`): the round trip is `Nes.clean n`, i.e. *erase* the two
junk fields.

## 3. Stage 1 with `CongF`, not `Junky`

`CongF f := ∀ n, Nes.clean (f n) = Nes.clean (f (Nes.clean n))`
(`NesMario/Proofs/Cong.lean:125`) — "the step does not depend on `cyc`/`fault`", expressed as erasure.
`Junky` (`StepCong.lean:61`, "the step *preserves* the junk fields") is strictly stronger:
`CongF_ofJunky : Junky f → CongF f` (`Stage1.lean:110`, no axioms), and `Junky` is *false* for
`apuTick` (it writes `cyc`) and `setFault` — so `CongF` is the right hypothesis, and every `Junky`
lemma of `StepCong` feeds it. See `notes/45` §8.6 for the per-primitive table.

Proved in `NesMario/Proofs/Stage1.lean` (all `#print axioms` = `[propext, Classical.choice,
Quot.sound]` except where noted; no `sorryAx`):

| theorem | statement | axioms |
|---|---|---|
| `abs_setJunk` (:49) | `abs (n.setJunk c d) = abs n` | `[propext]` |
| `concretize_abs_eq_iff` (:56) | the seven-field round trip | std |
| `concretize_abs_setJunk` (:73) | `concretize rom (abs n) = .ok (n.setJunk base.cyc base.fault)` | std |
| `ofINes_junk` (:87) | `base.cyc = 0 ∧ base.fault = none` | std |
| `abs_clean` (:97) | `abs (Nes.clean k) = abs k` | `[propext]` |
| `CongF_ofJunky` (:102) | `Junky f → CongF f` | none |
| `concretize_abs_clean` (:107) | `concretize rom (abs n) = .ok (Nes.clean n)` under the frame-boundary fields | std |
| `step_clean_abs` (:120) | `CongF (step pad) → abs (step pad (Nes.clean n)) = abs (step pad n)` | std |
| `next_eq_abs_step` (:131) | **stage 1**: `frameBoundary` fields + `CongF (step pad)` ⇒ `GameState.next rom pad (abs n) = .ok (abs (step pad n))` | std |
| `frameBoundary` (:148) | `∃ base, Nes.ofINes rom = .ok base ∧ prg/chr/pad1/frozen/frameReady agree with base` | std |
| `frameBoundary_ofINes` (:153) | `Nes.ofINes rom = .ok base → frameBoundary rom base` | std |

`NesMario/Proofs/Reach.lean` (stage 3, rewritten): `SelfConcretised` and the vacuous `next_commutes`
are gone; it now has `next_correct_of_concretize` (definitional), `next_correct_reachable` /
`next_correct_of_boundary` (from `frameBoundary` + `CongF`) and `next_eq_of_concretize` (the converse
of the definition).

## 4. What remains

Landed as PR #3 (`l5-stage1`); the machine-level assembly below is tracked as follow-up issue #2.

1. **`CongF (step pad)`** — the only machine-level obligation left inside stage 1. Reduction chain:
   `CongF` for the CPU/bus/PPU primitives compose (`Cong.lean`), the 10 single-`if` primitives are
   already `Junky` in `StepCong.lean` (hence `CongF` via `CongF_ofJunky`), and the 8
   `PpuDotBodyJunkFree` fields (`loadBg`, `decayStep`, `tickCommon`, `dotVisible`, `dotPrerender`,
   `tickWrap`, `tickNoWrap`, `tick`) are **proved** in `NesMario/Proofs/StepCongPpu.lean` (note 62).
   What remains is the CPU/bus/APU assembly plus the `stepAux` fuel loop.
2. **Stage 2: `frameBoundary` preservation.** `abs` does not pin `pad1`/`frozen`/`frameReady`; show by
   induction over frames that at every frame boundary `pad1 = 0`, `frozen = false`,
   `frameReady = false`, `prg`/`chr` unchanged. `frozen` is set only with `fault`
   (`NesMario/Machine.lean:134`); `step` overwrites `pad1` from the controller; `frameReady` is
   consumed by the frame loop. `frameBoundary_ofINes` is the base case.

## 5. Gates

| Gate | Command | Result |
|---|---|---|
| clean rebuild | `rm -rf .lake/build && lake build` | **PASS** `Build completed successfully (62 jobs)` in 27.6 s; `Stage1.lean` 1.7 s, `Reach.lean` 1.3 s; warnings only, all pre-existing. (Plain `lake build` on an unchanged tree *replays* the oleans by content hash, so the tree was wiped to force real elaboration.) |
| axioms | `lake env lean .cache/audit_reverify.lean` (`#print axioms` on the 11 theorems above + the 4 of `Reach`) | **PASS** — `[propext]` / `[propext, Classical.choice, Quot.sound]` / none, exactly as tabulated; no `sorryAx` |
| no `sorry` | `grep -n "sorry\|^axiom\|admit"` over `Stage1.lean`, `Reach.lean`, `Basic.lean`, `Frame.lean`, `tools/Frame.lean` | **PASS** — none |
| frametool rebuild | `lake build frametool` | **PASS** (23 jobs) — `allAblations` really has all 72 names, not the stale 52 |
| roundtrip soundness (77 fields) | `frametool abscheck super-mario.nes .cache/pads.bin .cache/samples_pipe.txt .cache/rv_none.csv --horizon=30 --seqs=4` | **PASS** — 46 boundaries × 4 input sequences × 30 frames: `17868 frames replayed`, `roundtrip mismatches 0`, `DIFF` rows 0/184 |
| pipeline ablation (negative control) | same, `--ablate=drop:oamPtr,bd0,…,evalStep` (all 21 ablatable pipeline fields at once) | **no witness**: `roundtrip mismatches 0`, `DIFF` rows 0/368 — the ablation battery does *not* show the pipeline is needed; see §6 |
| `tools/frame_abscheck.py` driver | `select` needs `.cache/frames.csv` | **not run**: the CSV is absent in this worktree; regenerate with `frametool frames …` before the documented `select/run/report` battery |

(`std` in the table above = `[propext, Classical.choice, Quot.sound]`. The audit was rerun on the
branch base `5c292d2` after wiping `.lake/build`, see the first row.)

## 6. Note on the ablation evidence (for whoever reruns the minimality battery)

* The committed `.lake/build/bin/frametool.exe` was **stale** (built 15:18, `tools/Frame.lean` edited
  15:22): its `allAblations` had 52 names, so an `--ablate=all` sweep silently swept only the old
  fields. `lake build frametool` fixes it; the source list is now the full 72
  (`tools/Frame.lean:107`, includes `oamPtr` + `bd0…evalStep`).
* `ablate` canonicalises a field to `0`/`zeros`, so a variant is only informative at boundaries where
  the true value differs from `0`. All 20 pipeline fields are bit-latches that are frequently `0` at
  a vblank boundary; a group ablation can therefore be a no-op. The justified claim is the *proof-side*
  one (the pipeline must be inside `abs` for the dot-body lemmas), not an ablation witness.
* The previously documented detection power (`notes/33`) came from the full battery: horizon 30, 6
  sequences, ~2000 boundaries including every lag frame. A single-group smoke test is not a
  substitute; at horizon 12 the same sweep detected only 5 of 52 old fields on 9 boundaries.
