# 00 — Tooling setup: project-scoped Lean 4 skills

Goal: make the `lean4` agent skill (prove/review/golf workflows, mathlib search,
axiom checking, guardrails) available **only in this repository**, with no
writes to `~/.agents/skills` or other global locations.

## What was installed

Upstream: <https://github.com/cameronfreer/lean4-skills> (MIT), snapshot commit
`3f913c66251b8712bb58e6ce83a453fa96e3f94f` (2026-11-07), vendored into
`vendor/lean4-skills/plugins/lean4` (294 files, 3.7 MB). This is upstream's
**Tier 2 — portable checkout + helper runtime** shape: skill + `bin/` wrappers +
`lib/scripts/`. No `/lean4:*` slash commands, Codex hooks, or subagent
definitions are registered (those need the host-native plugin install).

| Piece | Path |
|---|---|
| Vendored upstream tree | `vendor/lean4-skills/plugins/lean4/` |
| Skill (SKILL.md + 47 references) | `vendor/lean4-skills/plugins/lean4/skills/lean4/` |
| Re-vendor script | `vendor/lean4-skills/update.sh` (`bash … [ref]`, defaults `main`) |
| Snapshot provenance | `vendor/lean4-skills/VENDOR.md` |
| Skill registration | `.pi/settings.json` → `skills: ["../vendor/lean4-skills/plugins/lean4/skills/lean4"]` |
| Helper-runtime env | `scripts/lean4-env.sh` (source it) |

## How registration works (pi internals, verified in `dist`)

- Project settings entries in `skills` are resolved by
  `PackageManager.resolveLocalEntries(projectEntries, …)` with
  `projectBaseDir = <cwd>/.pi`, so the `../vendor/…` relative path resolves to
  the repo root. Plain (non-`+`/`-`/`!`) entries are added as resources, not
  just used as filters.
- Project settings, `.pi/skills`, and project `.agents/skills` are **gated on
  project trust**. Untrusted → `getProjectSettings()` is empty and the skill is
  invisible.

## Verification evidence

```bash
bash scripts/lean4-env.sh                 # prints the four LEAN4_* values
source scripts/lean4-env.sh && lean4-skills-preflight   # exit 0

# Deterministic registration probes (no --approve flag now that trust is saved):
pi -p "…names of every skill registered in this session…"   # → "lean4"
pi --approve -p "/skill:no-such-skill Reply OK"              # → "only `lean4` is registered"
pi -p "/skill:lean4 …line width / first core principle…"     # → "100 characters", "Search before prove"
```

The negative control is the load-bearing evidence: it enumerates exactly one
registered skill (`lean4`) when the project is trusted, and none when it is not.
The third probe proves SKILL.md content (not just the name) reaches the model.

## Project trust (granted)

Project settings, `.pi/skills`, and project `.agents/skills` are gated on
project trust; untrusted → `getProjectSettings()` is empty and the skill is
invisible. `C:\Users\User\Documents\Repository\nes-mario-lean` is now saved as
trusted in `~/.pi/agent/trust.json` (via `/trust`), which is a host-level,
per-project switch — it does **not** install anything globally and is the one
piece of state that lives outside the repo. Trust is required, not optional:
without it the skill and `.pi/settings.json` are silently skipped.

After editing `.pi/settings.json` or the skill mid-session, run `/reload` to
re-run resource discovery; plain `pi -p` invocations pick it up at startup.

## Windows / Git-Bash quirks handled

- `python3` on this machine is the Microsoft Store **App Execution Alias stub**
  (exits 49). `scripts/lean4-env.sh` probes for a working interpreter, sets
  `LEAN4_PYTHON_BIN=python`, and prepends `.cache/shim/` with a `python3` →
  `python` shim, because `cycle_tracker.sh` hardcodes `python3`.
- `jq` is absent; `cycle_tracker.sh` and `smart_search.sh` fall back to Python,
  so the shim above covers both.
- Helper runtime is POSIX-shell only → run it from Git Bash (or WSL), not cmd/PowerShell.
- `.cache/` (shim output) and `.lake/` are git-ignored.

## Open gaps

- **No Lean toolchain yet**: `elan` is installed (`~/.elan/bin`) but reports
  `error: no default toolchain configured`. Need `elan default stable` (or a
  project `lean-toolchain` pinned to match mathlib) before any `lake build`.
- No Lake project exists yet: no `lakefile.toml`/`lean-toolchain`/`NesMario/` tree.
- `lean-lsp-mcp` (LSP tools the skill prefers) is not configured; the skill falls
  back to `lake build` + script workflows without it.
- Upstream wrappers expect a Bash 4+ host; Git Bash 5.3 is fine.

## Update / uninstall

```bash
bash vendor/lean4-skills/update.sh            # track upstream main
bash vendor/lean4-skills/update.sh <sha|ref>  # pin
```
Uninstall: delete `vendor/lean4-skills`, then drop the `skills` entry from
`.pi/settings.json` (or `rm -rf .pi`). No global state to clean up.

## Native toolchain for oracle debugging (added for R4b)

* C++: `scoop install gcc` → g++ 15.2 (MinGW) at `~/scoop/apps/gcc/current/bin` (prefix PATH in bash).
* cynes source v0.1.2 (= pip `cynes` 0.1.2) cloned at `/c/tmp/cynes-src`; `src/*.cpp` build with
  `g++ -O2 -std=c++17 -c`. Used for per-instruction traces of the oracle.
* Accuracy references: AccuracyCoin (100thCoin, NROM test ROM, 147 hardware tests) and TriCNES
  (100thCoin, C# cycle-accurate emulator; `dotnet` available). We model cynes, not hardware: a cynes
  hardware inaccuracy only matters if SMB/a route can reach it.
