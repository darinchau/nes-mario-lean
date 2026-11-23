# Vendored: cameronfreer/lean4-skills (project-scoped install)

Lean 4 workflow skills for agent-assisted formalization, installed **for this
repository only**. Nothing is written to `~/.agents/skills` or any other
user/global location, so other projects are unaffected.

| | |
|---|---|
| Upstream | https://github.com/cameronfreer/lean4-skills |
| Snapshot commit | `3f913c66251b8712bb58e6ce83a453fa96e3f94f` |
| Commit date | 2026-11-07 |
| Upstream version | v4.12.0 (see `plugins/lean4/CHANGELOG.md` if present) |
| Vendored on | 2026-11-23 |
| License | MIT (`LICENSE`) |
| Vendored | `plugins/lean4` (skill, commands, agents, hooks, bin wrappers, lib scripts) |

The checkout is copied rather than symlinked so it survives a plain
`git clone` on Windows, where developer mode / `core.symlinks` may be off.

## What is active here

- Skill discovery: `.pi/settings.json` → `skills: ["../vendor/lean4-skills/plugins/lean4/skills/lean4"]`
  (project settings paths resolve from the `.pi` directory).
  This exposes the `lean4` skill; use `/skill:lean4` to force-load it.
- Helper runtime: `scripts/lean4-env.sh` exports `LEAN4_PLUGIN_ROOT`,
  `LEAN4_SCRIPTS`, `LEAN4_REFS`, `LEAN4_PYTHON_BIN`, and prepends `bin/` to
  `PATH`, so the `lean4-skills-*` wrappers resolve from this tree.
- Claude Code `/lean4:*` commands, Codex hooks, and subagents are **not**
  registered: this is the Tier-2 "portable checkout + helper runtime" shape.
  Ask for the workflow by name (`prove`, `formalize`, `review`, `diagnose`, …)

## Update

```bash
bash vendor/lean4-skills/update.sh            # re-vendor origin/main
bash vendor/lean4-skills/update.sh <sha|ref>  # pin a specific revision
```

The script clones upstream to a temp dir, replaces `plugins/lean4`, and
rewrites the snapshot fields at the top of this file.

## Uninstall

```bash
rm -rf vendor/lean4-skills && rm -rf .pi   # or drop just the "skills" entry
```
