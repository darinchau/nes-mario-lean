# Notes index

Research and experiment log for formalizing Super Mario Bros. (NES) as a Lean 4
software-verification task. One file per topic; newest findings first inside each file.

## Index

| Note | Status | Contents |
|---|---|---|
| [00-tooling-setup.md](00-tooling-setup.md) | current | Project-scoped `lean4` skill install (vendored `cameronfreer/lean4-skills`), helper-runtime env, verification evidence, host quirks, open gaps |
| [10-artifacts.md](10-artifacts.md) | current | Inventory of the provided artifacts (`super-mario.nes`, `decompiled.html`, HappyLee FM2, ACE `.bk2`) and what each is good for |
| [20-game-plan.md](20-game-plan.md) | current | **Master plan**: scope (JU cart, not FDS; ACE only as hint), upper/lower-bound ladder, architecture, Phases 0–4 |
| [30-emulator-oracle.md](30-emulator-oracle.md) | current | cynes oracle + determinism fix, FM2 sync recipe, objective = 17671 frames reproduced, WR milestones |
| [31-cynes-timing-semantics.md](31-cynes-timing-semantics.md) | reference | cynes bus/CPU/PPU/DMA timing semantics replicated by the Lean model |
| [32-lean-model.md](32-lean-model.md) | current | Lean cycle-exact NES model: full TAS replays RAM-identical to cynes (17,868 frames, 1:1 incl. lag) |
| [33-frame-abstraction.md](33-frame-abstraction.md) | current | T1: frame-boundary GameState = RAM + 12 bytes (pc,s,p,x,y,dx,vblank,NMI latches); abs/concretize sound on 2046+330 runs; lag only at boot (frames 1,2,3,4,7) |
| [34-fast-model.md](34-fast-model.md) | current | T2: fast Lean model (analytic PPU line-skip, 94% of visible lines skipped): RAM-identical to cynes on full TAS + 30x300 fuzz vs exact; only 2.4x faster (20x gate FAIL: interpreter ~200 ns/bus access vs 43.6 ns budget) |
| [35-smb-state-and-objective.md](35-smb-state-and-objective.md) | current | T3: cited RAM vocabulary (`NesMario/Smb.lean`), objective 17671 in Lean, per-level budget, frame-rule mechanism + measured slack (1-1:20, 4-1:12, 8-1:2, 8-3:0) |
| [36-search-harness.md](36-search-harness.md) | current | T4: cynes search harness (beam/BFS/HC), 409 fps, frame-rule slack per transition; no improvement found (TAS segments are local optima) |
| [37-ace-groundwork.md](37-ace-groundwork.md) | current | T5: all 256 opcodes (unofficial + JAM) in Lean CPU; CPU fuzz 197/200 ROMs identical (3 residual: PPU timing / unlocalised); bk2 needs JP-revision ROM (MD5 55898e37...) so ACE movie does not sync |
| [38-lower-bounds.md](38-lower-bounds.md) | current | R1: first Lean lower bounds (no sorry/axioms beyond propext/Quot.sound). Timer: hand-off = 21-frame grid, min 50 frames, 154/154 ROM predictions; physics: <=640 subpx/frame (extraction gated vs ROM on 1.26M cases). Composed bound 11456 <= 17671 (gap 6215). CAVEAT: theorems are about extracted abstractions linked to ROM by exhaustive/random testing, not yet theorems about `Machine`; travel distances taken from the TAS trajectory (input-independence = rung 3) |
| [39-codegen-model.md](39-codegen-model.md) | current (out of sync) | R2: generated per-opcode straight-line model `NesMario/Gen/*` (`tools/gen_ops.py`, exe `gentool`), 5.17x exact, 1.17x of cynes; full TAS RAM-identical to cynes. Built on pre-R4b model: lacks PRG-RAM/nametable fill + reset-latch fix → cycle mismatch vs exact model from frame 33 (`gentool check`). Port pending (S4) |
| [40-route-search.md](40-route-search.md) | current | R3: community trick catalogue (13 candidates, sourced) + 30,508 mutation sweeps on 7 windows: no faster movie. Frame rule sits in the level-clear jingle; pole-height trap (earlier grab can cost +21); 8-4 axe is 1:1 (only place where any frame counts). Next: 4-2 positive control (Maru370 1-frame), span-2 beam in 8-4 |
| [41-model-fixes.md](41-model-fixes.md) | current | R4/R4b: 3 root causes fixed (cynes NROM maps 8 KiB random-filled PRG RAM at $6000 + random nametable fill, pinned per cynes 0.1.2 wheel in `NesMario/MapperFill.lean`; PPU reset clears odd-frame latch; harness boot-crash flag). Fuzz 200/200 + wild 20/20 (seeds 1234, 99), full TAS identical exact+fast, 5 regression ROMs (`tools/ace_regress.py`), native cynes tracer `tools/cynes_trace/`. AccuracyCoin not runnable (needs horizontal mirroring + DMC) |
| [42-smb1explained-review.md](42-smb1explained-review.md) | current | negative-seven smb1explained article vs this project: VRAM-buffer overflow happens in the TAS (frames 5553, 12480, no effect), player subpixel **$0400 confirmed** (94.9% of moving frames, beats $0705 5904:208 on discriminating frames), vertical subpixel **$0433 confirmed** (gravity $0709 lands there on 93.3% of airborne frames), buffer-1 reach is $0400-$0408 not $0444; L+R facing 0/3 used on 85 TAS frames; powerup jump/walljump caveats for lower bounds |
| [43-positive-control-4-2.md](43-positive-control-4-2.md) | current | S1: 4-2 positive control NOT found. Maru370's 1-frame gain is a wall clip via `Player_Rel_XPos $03AD` (scroll), outside single-mutation reach; `tools/route/control42.py` beam (events target/area/ges3/warpzone) reproduces the TAS room to the pixel. Pipe destination is state-sensitive (entry frame 7171 → warp zone, neighbours → wrong room/7-1 false positive). Open: forum claim of a whole 4-2 frame-rule save (two bumps), no movie available |
| [44-route-lower-bound.md](44-route-lower-bound.md) | current | S2: input-independent route lower bound from ROM level data (`NesMario/Bounds/{Level,Route}.lean`, `tools/bounds_level*.py`): 15 legs, 27960 px → `routeLowerBound` 11192 frames (travel at 40 px/16 frames max) / 11576 (+pipe `ChangeAreaTimer`); Lean decoder == Python (592 objects), every leg ≤ TAS travel; gap to 17671 = 6095. Open: accel lemma (~+500), 8-4 water leg, `hcover` route hypothesis |
| [45-abs-commutation-proof.md](45-abs-commutation-proof.md) | current | S3: frame abstraction proofs (`NesMario/Proofs/*`). Stage 0 `step_factors_abs` + stage 3 `next_correct_reachable` PROVEN (stage 3 conditional on `SelfConcretised` = stage 1); GameState gained `ta`,`rm`,`pad2`; pipeline leaks only via `zeroHit`/`overflow`/`oamPtr` (line-0 blend lockout proven); stage 1/2 PARTIAL (StateM frame-rule battery, dots-per-instr bound, bs0/bs1 washout open) S6 (§8): `junky` tactic, 10 PPU primitives proven; stage 1 still PARTIAL (remaining: 8 PPU dot-body lemmas, whole CPU/bus chain, pipeline-field washout) |
| [46-timing-and-end-state.md](46-timing-and-end-state.md) | current | Rulesets: TAS (power-on→last input, 4:57.31), SDA RTA ("400" appears → sprites invisible after axe; L+R banned; Maru 4:54.265), **project objective = RTA timing + L+R** (17671 = 4:54.032). Title wait free but shifts RNG `$07A7-$07AD` and start by 21-frame steps; axe end not frame-ruled; only `$DE15` writes OperMode=2 |
| [47-endgame-8-4.md](47-endgame-8-4.md) | current | B1: 8-4 backward analysis. Axe trigger formalised (`$DE15`; foot tile `$C5` at col `(x+3)>>4`, row `(y+$20)>>4`, `Player_Y_Speed ≥ 0`, `y < $CF`). Final room needs ≥ 258 frames (Lean `finalRoom_frames_ge`), TAS 279. Backward BFS: last **3** frames optimal with no assumptions (full-savestate key; cynes and Lean fast model agree), 4 under the dead-pad-echo assumption. 256-pad beam: TAS on the frontier at all 279 depths; 70,890 mutations, 0 faster. Open: 8-4 room 4 sits 336 frames above its travel bound (never above walking speed) |
| [48-accel-bound.md](48-accel-bound.md) | current | S5: acceleration lemma `accel_step` (per frame rightward speed rises ≤ 2 for all 256 pad bytes, L+R/U+D included; [propext, Quot.sound]); capped ramp adds a 20-frame spin-up per leg. 8-4 decoded into 5 sections (water cap 24). Route bound 11576 → **11735** (rungs now proven in `notes/57`: code-only = measured); gap 5936. Open: hypotheses `hadv`/`hcover`, water-leg trigger |
| [49-vram-overflow.md](49-vram-overflow.md) | current | S7: VRAM buffer overflow reach. Flush is a 2-way switch on `VRAM_Buffer_AddrCtrl` (`$80B6-$80DB`); buffer-2 writes are 8-bit indexed, so they can't exceed `$0440`. Route max `$0300`=67 (4-1/8-2 tallies: the overflow does happen and overwrites `$0340`, harmlessly), gameplay max 44; `$0400` never reached. (`$0400` = player X sub-pixel, slot 0; S7 briefly claimed otherwise, corrected.) 184 pokes + 8227 hill-climb evals: 0 improvements |
| [57-handoff-rung.md](57-handoff-rung.md) | current | **S8/B1: pipe hand-offs proven = 170/174 frames** (`NesMario/Bounds/Handoff.lean`). Reload loop decoded: `InitializeArea` 1 + `ScreenRoutines` 22 (10 subtasks + 12 `ColumnSets`) + `SecondaryGameSetup` 1 + spawn 1 = 25, + 1 `ChgAreaMode` frame; rung = `ChangeAreaTimer` 48/52 + 26 + 96 = 170/174. `routeBoundRamp84Proven` 11627 -> **11735** = the measured-rung bound, so the headline no longer depends on trace measurements (gap 5936). Open: B2 level-load reload 138 (= 12 + 126 `ScreenTimer`) for the other 10 area entries, then A end-of-level 2802 |
| [54-handoff.md](54-handoff.md) | current | **Parked state + ranked leads.** L1 accel abstraction for the final room (271 proven vs 277/278: ≤7 frames, no search needed once proven) with all horizontal-physics facts from `X_Physics $b51c`/`ImposeFriction $b5cc`/`MoveObjectHorizontally $bf0f`; L2 8-4 room 4 (water cap 24 ⇒ ≤5 frames); L3 4-2 frame rule (TAS has 8 frames margin, needs 13); L4 sound BFS key (`$074A` bits 4-5 are live) + M=5; L5 stage-1 pipeline fields; L6 no-ACE as two run hypotheses; L7 lower-bound rungs. Also lists the 4 unverified WIP branches left by agents that died at provider 402 |
| [50-gen-equivalence.md](50-gen-equivalence.md) | current | S4: generated model synced (R4b fixes, page-crossed RMW bug fixed); full TAS RAM+cycles identical, 30/30 fuzz, 199/200 ace gate (chaos99 open: frozen-path stack word), 20/20 wild. Proofs: 45/84 mnemonic bodies unconditional (+4 stores modulo `hbridge`), `cyc3_quiet`; open: `BusAssumptions`, `H_skip` (line skipping). 4.45x the exact model |

## Resources in this repo

| Path | What it is |
|---|---|
| `super-mario.nes` | Original SMB ROM (US) â€” the object under verification |
| `decompiled.html` | Full SMB 6502 disassembly with labels/comments â€” primary source for state-transition analysis |
| `happylee_4m54_032_official.fm2` | HappyLee's 4:54.032 TAS â€” the target time to beat |
| `SMB_GameEndGlitch_ACE_TAS.bk2` | Game-End-Glitch / ACE TAS â€” reference for the arbitrary-code-execution path |
| `vendor/lean4-skills/` | Vendored copy of `cameronfreer/lean4-skills` (MIT), project-scoped Lean 4 agent skills |
| `.pi/settings.json` | Registers the vendored `lean4` skill with pi for this project only |
| `tools/fm2.py`, `tools/replay.py` | FM2 parser; deterministic cynes boot + replay + milestone printer |
| `scripts/lean4-env.sh` | Exports `LEAN4_*` + wrapper `PATH` for the vendored helper runtime |
| `.cache/smb.asm` | Regenerated: `<pre>` block of `decompiled.html` (15663 lines, same line numbers). Needs `PYTHONUTF8=1` |
| `.cache/trace.csv` | Per-frame HappyLee trace (17,868 rows, row index = movie frame): `tools/search/trace.py <fm2> --csv .cache/trace.csv` |

## Conventions

- Record every experiment as: hypothesis â†’ method â†’ observation â†’ conclusion.
- Cite addresses/state symbols from `decompiled.html` (e.g. `$0700` object slots, `Player_X_Position`)
  rather than informal level descriptions.
- Timings in TAS frames (60.0988 Hz) unless stated otherwise; 4:54.032 = target.
