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

## Conventions

- Record every experiment as: hypothesis â†’ method â†’ observation â†’ conclusion.
- Cite addresses/state symbols from `decompiled.html` (e.g. `$0700` object slots, `Player_X_Position`)
  rather than informal level descriptions.
- Timings in TAS frames (60.0988 Hz) unless stated otherwise; 4:54.032 = target.
