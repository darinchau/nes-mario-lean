#!/usr/bin/env python3
"""Run the stack-discipline + indirect-store audit (`tools/cynes_trace/stack_audit.cpp`).

Checks, per executed instruction of a movie:

  * `sp` changes exactly as the 6502 encoding says, and a byte-accurate shadow copy of
    `$0100-$01FD` matches the real stack (items 2 of notes/61, "sp is a pure counter");
  * every `rts` pulls a pair that a `jsr` pushed (`rts_odd` > 0 means control was taken from
    bytes that were not a return address - the page-1 ACE route);
  * every `sta (zp),y` / `sta (zp,x)` pointer stays in the buffer band `$0200-$07FF`, so a
    store cannot land in page 0 (variables) or page 1 (the stack) (item 1, note 62).

Usage:
  python tools/stack_audit.py MOVIE [--frames N] [--maxhits N] [--poke FRAME:ADDR:VAL ...]
Build first: CYNES_SRC=... sh tools/cynes_trace/build.sh
"""
import argparse
import importlib.util
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..')
EXE = os.path.join(ROOT, '.cache', 'cynes-trace', 'stack_audit.exe')
ROM = os.path.join(ROOT, 'super-mario.nes')


def load_pads_bytes():
    spec = importlib.util.spec_from_file_location('pc_audit', os.path.join(HERE, 'pc_audit.py'))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.pads_bytes


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('movie')
    ap.add_argument('--frames', type=int, default=None)
    ap.add_argument('--maxhits', type=int, default=8)
    ap.add_argument('--poke', action='append', default=[], metavar='FRAME:ADDR:VAL')
    a = ap.parse_args()

    if not os.path.exists(EXE):
        sys.exit(f'missing {EXE}; run: CYNES_SRC=/c/tmp/cynes-src sh tools/cynes_trace/build.sh')

    pads, resets = load_pads_bytes()(a.movie)
    if a.frames is not None:
        pads, resets = pads[:a.frames], resets[:a.frames]

    cache = os.path.join(ROOT, '.cache')
    os.makedirs(cache, exist_ok=True)
    pads_path = os.path.join(cache, 'stack_audit_pads.bin')
    resets_path = os.path.join(cache, 'stack_audit_resets.bin')
    open(pads_path, 'wb').write(pads)
    open(resets_path, 'wb').write(resets)

    cmd = [EXE, ROM, pads_path, str(len(pads)), '', resets_path]
    env = dict(os.environ)
    fill = os.path.join(HERE, 'cynes_trace', 'fill', 'cynes-0.1.2-wheel.fill')
    if os.path.exists(fill):
        env['CYNES_FILL'] = fill
    if a.poke:
        env['AUDIT_POKE'] = ','.join(a.poke)

    print(f'{os.path.basename(a.movie)}: {len(pads)} frames')
    r = subprocess.run(cmd, capture_output=True, text=True, env=env)
    print(r.stdout, end='')
    if r.returncode != 0:
        print(r.stderr, file=sys.stderr)
        return r.returncode

    lines = [ln for ln in r.stdout.splitlines() if ln.startswith('STACK ')]
    if not lines:
        print('no STACK line', file=sys.stderr)
        return 5

    f = dict(kv.split('=') for kv in lines[-1].split()[1:])
    bad = {k: int(f[k]) for k in ('sp_bad', 'shadow_bad', 'rts_odd')}
    ok = all(v == 0 for v in bad.values())
    print(f"-> {'CLEAN' if ok else 'VIOLATIONS'}: sp_bad={bad['sp_bad']} "
          f"shadow_bad={bad['shadow_bad']} rts_odd={bad['rts_odd']} "
          f"(rts_ret={f['rts_ret']} interrupts={f['interrupts']} sp={f['min_sp']}..{f['max_sp']})")
    return 0 if ok else 4


if __name__ == '__main__':
    sys.exit(main())
