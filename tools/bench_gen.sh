#!/usr/bin/env bash
# G4: interleaved min-of-N benchmark of the three Lean models (exact, T2 fast, generated).
# Interleaving is required because this machine is shared: absolute times swing ~2x, ratios don't.
#
# usage: tools/bench_gen.sh [PADS] [TRIALS]
#   PADS defaults to .cache/pads2200.bin (first 2200 frames of the HappyLee TAS, 2200 frames =
#   65,542,140 bus cycles), TRIALS defaults to 3.
set -u
cd "$(dirname "$0")/.."
PADS=${1:-.cache/pads2200.bin}
TRIALS=${2:-3}
B=.lake/build/bin
out=$(mktemp)
for t in $(seq 1 "$TRIALS"); do
  for lbl in exact t2fast gen; do
    case $lbl in
      exact)  cmd="$B/nesmario.exe replay super-mario.nes $PADS /tmp/bench_o1.bin";;
      t2fast) cmd="$B/fasttool.exe replay super-mario.nes $PADS /tmp/bench_o2.bin";;
      gen)    cmd="$B/gentool.exe replay super-mario.nes $PADS /tmp/bench_o3.bin";;
    esac
    t0=$EPOCHREALTIME
    $cmd > /dev/null 2>&1
    t1=$EPOCHREALTIME
    echo "$lbl $t0 $t1" >> "$out"
  done
done
python - "$out" "$PADS" "$TRIALS" <<'PY'
import sys, collections, subprocess
path, pads, trials = sys.argv[1], sys.argv[2], int(sys.argv[3])
nframes = len(open(pads, 'rb').read())
d = collections.defaultdict(list)
for line in open(path):
    lbl, t0, t1 = line.split()
    d[lbl].append((float(t1) - float(t0)) * 1000.0)
base = min(d['exact'])
for k in ('exact', 't2fast', 'gen'):
    b = min(d[k])
    print(f"{k:6s} min {b:9.1f} ms  {b/nframes:7.3f} ms/frame  {b*1e6/(29792.79*nframes):6.1f} ns/cycle"
          f"  vs exact {base/b:5.2f}x   trials {[round(x) for x in sorted(d[k])]}")
print(f"G4: generated model is {base/min(d['gen']):.2f}x the exact model")
PY
rm -f "$out"
