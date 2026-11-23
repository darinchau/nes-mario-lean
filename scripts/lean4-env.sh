#!/usr/bin/env bash
# lean4-env.sh — point the lean4 skill's helper runtime at this repo's vendored copy.
#
# Project-scoped only: nothing here touches ~/.agents/skills, $HOME, or a global
# shell profile. Usage, from the repository root in Git Bash / WSL / POSIX sh:
#
#   source scripts/lean4-env.sh          # export vars + PATH for this shell
#   bash scripts/lean4-env.sh            # print the exports instead
#
# Verify afterwards:
#   command -v lean4-skills-preflight && lean4-skills-preflight

_lean4_root="$(cd "$(dirname "${BASH_SOURCE[0]:-$0}")/.." && pwd)"
_lean4_plugin="$_lean4_root/vendor/lean4-skills/plugins/lean4"

if [ ! -d "$_lean4_plugin/skills/lean4" ]; then
  echo "lean4-env: vendored plugin missing at $_lean4_plugin" >&2
  echo "lean4-env: run 'bash vendor/lean4-skills/update.sh' to restore it" >&2
  return 1 2>/dev/null || exit 1
fi

# The skill defaults to `python3`; on Windows that name is often an App Execution
# Alias stub that exits non-zero, so pick the first interpreter that actually runs.
_lean4_py=""
for _cand in python3 python; do
  if command -v "$_cand" >/dev/null 2>&1 && "$_cand" -c 'import sys; sys.exit(0)' >/dev/null 2>&1; then
    _lean4_py="$_cand"
    break
  fi
done

LEAN4_PLUGIN_ROOT="$_lean4_plugin"
LEAN4_SCRIPTS="$LEAN4_PLUGIN_ROOT/lib/scripts"
LEAN4_REFS="$LEAN4_PLUGIN_ROOT/skills/lean4/references"
export LEAN4_PLUGIN_ROOT LEAN4_SCRIPTS LEAN4_REFS
[ -n "$_lean4_py" ] && export LEAN4_PYTHON_BIN="$_lean4_py"

case ":$PATH:" in
  *":$LEAN4_PLUGIN_ROOT/bin:"*) ;;
  *) PATH="$LEAN4_PLUGIN_ROOT/bin:$PATH"; export PATH ;;
esac

# Some helper scripts (e.g. cycle_tracker.sh) hardcode `python3`, which on Windows
# is often an App Execution Alias stub that exits 49. Put a shim ahead of the
# wrappers so `python3` resolves to the interpreter that actually runs.
if [ "$_lean4_py" = "python" ]; then
  _lean4_shim="$_lean4_root/.cache/shim"
  mkdir -p "$_lean4_shim" 2>/dev/null && printf '#!/usr/bin/env bash\nexec python "$@"\n' >"$_lean4_shim/python3"
  chmod +x "$_lean4_shim/python3" 2>/dev/null
  case ":$PATH:" in
    *":$_lean4_shim:"*) ;;
    *) PATH="$_lean4_shim:$PATH"; export PATH ;;
  esac
fi

unset _lean4_root _lean4_plugin _lean4_py _cand _lean4_shim

if [ "${BASH_SOURCE[0]:-$0}" = "$0" ]; then
  echo "LEAN4_PLUGIN_ROOT=$LEAN4_PLUGIN_ROOT"
  echo "LEAN4_SCRIPTS=$LEAN4_SCRIPTS"
  echo "LEAN4_REFS=$LEAN4_REFS"
  echo "LEAN4_PYTHON_BIN=${LEAN4_PYTHON_BIN:-<unset>}"
  command -v python3 >/dev/null 2>&1 && echo "python3 -> $(command -v python3)"
fi
