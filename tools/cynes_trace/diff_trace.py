"""Instruction-level diff between the Lean model and the (instrumented) cynes reference.

`tools/cynes_trace/cynes_trace.exe` and `tools/ace_trace.lean` print the same per-instruction
line, so the two traces can be compared directly. The first differing line is the instruction
that makes the two machines disagree -- i.e. the root cause candidate.

    python tools/cynes_trace/diff_trace.py --name chaos51                 # corpus member
    python tools/cynes_trace/diff_trace.py --rom r.nes --pads p.bin --frames 2
    python tools/cynes_trace/diff_trace.py --name chaos51 --context 6     # more context

Requires `CYNES_FILL` (see dump_fill.py) so the native build boots like the pip wheel.
"""
import argparse
import os
import subprocess
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import ace_ddmin                                                      # noqa: E402

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
EXE = os.path.join(ROOT, '.cache', 'cynes-trace', 'cynes_trace.exe')
FILL = os.path.join(ROOT, 'tools', 'cynes_trace', 'fill', 'cynes-0.1.2-wheel.fill')
CACHE = os.path.join(ROOT, '.cache', 'fuzz')


# cynes prints its CPU/PPU fields in hex (`%X`), the Lean tracer prints them in decimal, so the
# comparison goes through parsed integers, not through the raw text.
HEX_FIELDS = {'pc', 'op', 's', 'sp', 'a', 'x', 'y', 'v', 'b', 'st', 'rh', 'ta'}


def as_dict(line, lean=False):
    """Normalise one trace line to a comparable tuple of (field, int) pairs."""
    out = [('kind', 'END' if line.startswith('END ') else 'instr')]
    if line.startswith('END '):
        rest = line[4:]
    else:
        parts = line.split()
        out.append(('f', int(parts[0])))
        out.append(('k', int(parts[1])))
        rest = ' '.join(parts[2:])

    for token in rest.split():
        if '=' not in token:
            continue
        key, _, value = token.partition('=')
        if key == 'd':
            out.append((key, tuple(int(v) for v in value.split(','))))
            continue
        if value in ('true', 'false'):
            out.append((key, 1 if value == 'true' else 0))
            continue
        try:
            hexed = key in HEX_FIELDS and not lean
            out.append((key, int(value, 16 if hexed else 10)))
        except ValueError:
            out.append((key, value))
    return dict(out)


def cynes_trace(rom_path, pads_path, frames, frm, maxk, boot=False):
    env = dict(os.environ, CYNES_FILL=FILL)
    argv = [EXE, rom_path, pads_path, str(frames), str(frm), str(maxk)]
    if boot:
        argv += ['-', 'boot']
    r = subprocess.run(argv, capture_output=True, text=True, env=env)
    if r.returncode != 0:
        raise SystemExit(f'cynes_trace failed: {r.stderr}')
    return r.stdout.splitlines()


def lean_trace(rom_path, pads_path, frames, frm, maxk, boot=False):
    r = subprocess.run(['lake', 'env', 'lean', '--run', os.path.join('tools', 'ace_trace.lean'),
                        rom_path, pads_path, str(frames), str(frm), str(maxk),
                        'boot' if boot else '0'],
                       capture_output=True, text=True, cwd=ROOT)
    if r.returncode != 0:
        raise SystemExit(f'ace_trace failed: {r.stderr[-2000:]}')
    return r.stdout.splitlines()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--name', default=None, help='corpus member name (chaos51, wild14, ...)')
    ap.add_argument('--rom', default=None)
    ap.add_argument('--pads', default=None)
    ap.add_argument('--frames', type=int, default=2)
    ap.add_argument('--from-frame', type=int, default=0)
    ap.add_argument('--max-instr', type=int, default=200000)
    ap.add_argument('--context', type=int, default=3)
    ap.add_argument('--boot', action='store_true', help='trace the boot frame too (frame 0)')
    a = ap.parse_args()

    os.makedirs(CACHE, exist_ok=True)

    if a.name:
        rom, pads = {n: (r, p) for n, r, p in ace_ddmin.corpus()}[a.name]
        rom_path = os.path.join(CACHE, 'diff_' + a.name + '.nes')
        pads_path = os.path.join(CACHE, 'diff_' + a.name + '.pads')
        open(rom_path, 'wb').write(rom)
        open(pads_path, 'wb').write(pads)
    else:
        rom_path, pads_path = a.rom, a.pads

    ref = cynes_trace(rom_path, pads_path, a.frames, a.from_frame, a.max_instr, a.boot)
    got = lean_trace(rom_path, pads_path, a.frames, a.from_frame, a.max_instr, a.boot)

    def same(a, b):
        da, db = as_dict(a), as_dict(b, lean=True)
        shared = set(da) & set(db)
        return all(da[k] == db[k] for k in shared)

    n = min(len(ref), len(got))
    first = None
    for i in range(n):
        if not same(ref[i], got[i]):
            first = i
            break

    if first is None:
        if len(ref) == len(got):
            print(f'IDENTICAL: {len(ref)} lines '
                  f'({sum(1 for x in ref if not x.startswith("END "))} instructions)')
            for line in ref:
                if line.startswith('END '):
                    print('  ' + line)
            return 0
        print(f'traces differ in length: cynes {len(ref)} lines, lean {len(got)} lines')
        first = n

    print(f'FIRST DIVERGENCE at trace line {first} '
          f'(frame {ref[first].split()[0] if first < len(ref) else "?"})')
    lo = max(0, first - a.context)
    for i in range(lo, min(first + a.context + 1, max(len(ref), len(got)))):
        mark = '>>' if i == first else '  '
        print(f'{mark} cynes {i}: {ref[i] if i < len(ref) else "<eof>"}')
        print(f'{mark} lean  {i}: {got[i] if i < len(got) else "<eof>"}')
    return 1


if __name__ == '__main__':
    sys.exit(main())
