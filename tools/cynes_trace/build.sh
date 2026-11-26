#!/bin/sh
# Build tools/cynes_trace/cynes_trace.exe against a local cynes v0.1.2 checkout.
#
# cynes is not vendored: this script copies the checkout's `src/` into `.cache/cynes-trace/src`,
# applies `cynes-trace.patch` (which adds read-only state accessors + a bus-access counter and
# nothing else), and compiles the result together with `trace.cpp`.
#
#   CYNES_SRC=/c/tmp/cynes-src sh tools/cynes_trace/build.sh
#   .cache/cynes-trace/cynes_trace.exe ROM PADS FRAMES FROM MAX_INSTR
#
# Needs a C++17 compiler on PATH (this machine: `export PATH="$HOME/scoop/apps/gcc/current/bin:$PATH"`).
set -eu

ROOT=$(cd "$(dirname "$0")/../.." && pwd)
CYNES_SRC=${CYNES_SRC:-/c/tmp/cynes-src}
OUT="$ROOT/.cache/cynes-trace"

test -d "$CYNES_SRC/src" || { echo "build.sh: no cynes source at $CYNES_SRC (set CYNES_SRC)" >&2; exit 1; }
mkdir -p "$OUT"
rm -rf "$OUT/src"
cp -r "$CYNES_SRC/src" "$OUT/src"
rm -f "$OUT"/src/*.o

# The patch is stored with LF line endings; the checkout may have CRLF (git `core.autocrlf`), so
# normalise before applying or every hunk fails with "different line endings".
for f in "$OUT"/src/*.cpp "$OUT"/src/*.hpp; do
    sed -i 's/\r$//' "$f"
done

( cd "$OUT" && patch -p1 --no-backup-if-mismatch < "$ROOT/tools/cynes_trace/cynes-trace.patch" )

${CXX:-g++} -O2 -std=c++17 -I"$OUT/src" -o "$OUT/cynes_trace.exe" \
    "$ROOT/tools/cynes_trace/trace.cpp" \
    "$OUT/src/apu.cpp" "$OUT/src/cpu.cpp" "$OUT/src/nes.cpp" "$OUT/src/ppu.cpp" \
    "$OUT/src/mapper.cpp" "$OUT/src/save_state.cpp"

echo "built $OUT/cynes_trace.exe"

# Whole-run pc audit (`python tools/pc_audit.py`): same patched sources, streaming checker.
${CXX:-g++} -O2 -std=c++17 -I"$OUT/src" -o "$OUT/pc_audit.exe" \
    "$ROOT/tools/cynes_trace/pc_audit.cpp" \
    "$OUT/src/apu.cpp" "$OUT/src/cpu.cpp" "$OUT/src/nes.cpp" "$OUT/src/ppu.cpp" \
    "$OUT/src/mapper.cpp" "$OUT/src/save_state.cpp"

echo "built $OUT/pc_audit.exe"

# Stack-discipline + indirect-store pointer audit (`python tools/stack_audit.py`).
${CXX:-g++} -O2 -std=c++17 -I"$OUT/src" -o "$OUT/stack_audit.exe" \
    "$ROOT/tools/cynes_trace/stack_audit.cpp" \
    "$OUT/src/apu.cpp" "$OUT/src/cpu.cpp" "$OUT/src/nes.cpp" "$OUT/src/ppu.cpp" \
    "$OUT/src/mapper.cpp" "$OUT/src/save_state.cpp"

echo "built $OUT/stack_audit.exe"
