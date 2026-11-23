#!/usr/bin/env bash
# update.sh — re-vendor cameronfreer/lean4-skills into this repository.
#
#   bash vendor/lean4-skills/update.sh            # track origin/main
#   bash vendor/lean4-skills/update.sh <sha|ref>  # pin a revision
#
# Replaces vendor/lean4-skills/plugins/lean4 with the upstream tree and refreshes
# the snapshot fields in VENDOR.md. Review `git diff` before committing: the
# snapshot is reviewed third-party code, not something to merge blindly.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ref="${1:-main}"
tmp="$(mktemp -d "${TMPDIR:-/tmp}/lean4-skills-update.XXXXXX")"
trap 'rm -rf "$tmp"' EXIT

git clone --quiet --depth 1 --branch "$ref" \
  https://github.com/cameronfreer/lean4-skills.git "$tmp/upstream" 2>/dev/null ||
  { git clone --quiet https://github.com/cameronfreer/lean4-skills.git "$tmp/upstream" &&
    git -C "$tmp/upstream" checkout --quiet "$ref"; }

sha="$(git -C "$tmp/upstream" rev-parse HEAD)"
cdate="$(git -C "$tmp/upstream" log -1 --format=%cs)"

rm -rf "$here/plugins/lean4"
mkdir -p "$here/plugins"
cp -r "$tmp/upstream/plugins/lean4" "$here/plugins/lean4"
cp "$tmp/upstream/LICENSE" "$tmp/upstream/README.md" "$here/"
find "$here" -type d -name __pycache__ -prune -exec rm -rf {} + 2>/dev/null || true

python_cmd=""
for cand in python3 python; do
  if command -v "$cand" >/dev/null 2>&1 && "$cand" -c 'import sys; sys.exit(0)' >/dev/null 2>&1; then
    python_cmd="$cand"; break
  fi
done
if [ -n "$python_cmd" ]; then
  "$python_cmd" - "$here/VENDOR.md" "$sha" "$cdate" <<'PY'
import re, sys
path, sha, cdate = sys.argv[1], sys.argv[2], sys.argv[3]
text = open(path, encoding="utf-8").read()
text = re.sub(r"\| Snapshot commit \| `[0-9a-f]+` \|", f"| Snapshot commit | `{sha}` |", text)
text = re.sub(r"\| Commit date \| [0-9-]+ \|", f"| Commit date | {cdate} |", text)
open(path, "w", encoding="utf-8", newline="\n").write(text)
PY
else
  printf 'update.sh: no working python found; update the Snapshot fields in %s by hand: %s (%s)\n' \
    "$here/VENDOR.md" "$sha" "$cdate" >&2
fi

printf 'vendored %s (%s) into %s/plugins/lean4\n' "$sha" "$cdate" "$here"
