"""Ablation harness for the fast Lean model.

Applies a named textual patch to NesMario/Fast/Model.lean, rebuilds `fasttool`, replays
the TAS prefix in .cache/pads_2k.bin, reports ms/frame and ns per CPU cycle, then restores
the original file.

Why ns/cycle: PPU ablations change emulated timing, hence the number of cycles executed per
frame, so ms/frame is not comparable across variants. total_ms / cycles_executed is.

Usage: python tools/fast_ablate.py [EXPERIMENT ...]      (default: base + all patches)
       python tools/fast_ablate.py --restore
"""
import os, re, subprocess, sys, time

ROOT = os.path.join(os.path.dirname(__file__), '..')
MODEL = os.path.join(ROOT, 'NesMario', 'Fast', 'Model.lean')
EXE = os.path.join(ROOT, '.lake', 'build', 'bin', 'fasttool')
ROM = os.path.join(ROOT, 'super-mario.nes')
PADS = os.path.join(ROOT, '.cache', 'pads_2k.bin')
OUT = os.path.join(ROOT, '.cache', 'ablate_out.bin')

VIS = ('      if x < 257 || (x >= 321 && x < 337) then n := loadBg n\n'
       '      if x == 256 then n := incY n\n'
       '      else if x == 257 then n := resetX n\n'
       '      if x >= 2 && x < 257 then n := updFg n\n'
       '      if x < 65 then n := clearFg n\n'
       '      else if x < 257 then n := evalFg n\n'
       '      else if x < 321 then n := loadFg n\n'
       '      if x > 0 && x < 257 then n := blend n\n')
VIS_BG = ('      if x < 257 || (x >= 321 && x < 337) then n := loadBg n\n'
          '      if x == 256 then n := incY n\n'
          '      else if x == 257 then n := resetX n\n')
VIS_FG = ('      if x == 256 then n := incY n\n'
          '      else if x == 257 then n := resetX n\n'
          '      if x >= 2 && x < 257 then n := updFg n\n'
          '      if x < 65 then n := clearFg n\n'
          '      else if x < 257 then n := evalFg n\n'
          '      else if x < 321 then n := loadFg n\n'
          '      if x > 0 && x < 257 then n := blend n\n')

PATCHES = {
    # whole visible-line pipeline removed; dot bookkeeping kept (identical timing).
    'skel': [(VIS, '      if x == 256 then n := incY n\n      else if x == 257 then n := resetX n\n')],
    # background pipeline only (loadBg) kept.
    'fgoff': [(VIS, VIS_BG)],
    # foreground pipeline only (eval/upd/clear/loadFg/blend) kept.
    'bgoff': [(VIS, VIS_FG)],
    # StateM plumbing: modifyGet/modify lambdas -> direct StateM values.
    'noclosure': [
        ('@[inline] def rd (a : UInt16) : M UInt8 := modifyGet fun n => let (n, v) := busRead n a; (v, n)',
         '@[inline] def rd (a : UInt16) : M UInt8 := fun n => let (n, v) := busRead n a; (v, n)'),
        ('@[inline] def wr (a : UInt16) (v : UInt8) : M Unit := modify fun n => rawWrite n a v',
         '@[inline] def wr (a : UInt16) (v : UInt8) : M Unit := fun n => ((), rawWrite n a v)'),
        ('@[inline] def fetch : M UInt8 := do\n'
         '  let pc ← modifyGet fun n => (n.pc, { n with pc := n.pc + 1 })\n  rd pc',
         '@[inline] def fetch : M UInt8 := fun n =>\n  let pc := n.pc\n'
         '  let (n, v) := busRead { n with pc := n.pc + 1 } pc\n  (v, n)'),
    ],
    # inline the interpreter core.
    'inline_cpu': [
        ('def cpuTick : M Unit := do', '@[inline] def cpuTick : M Unit := do'),
        ('def addr (m : Mode) : M Unit := do', '@[inline] def addr (m : Mode) : M Unit := do'),
        ('def exec (m : Mn) : M Unit := do', '@[inline] def exec (m : Mn) : M Unit := do'),
    ],
    # 2 PPU dots per bus access instead of 3 (timing changes -> ns/cycle only).
    'tick1': [('def ppu3pre (n : Nes) : Nes := Ppu.tick (Ppu.tick n)',
               'def ppu3pre (n : Nes) : Nes := Ppu.tick n')],
}


def read_model():
    with open(MODEL, encoding='utf-8', newline=None) as f:
        return f.read()


def write_model(s):
    with open(MODEL, 'w', encoding='utf-8', newline='\n') as f:
        f.write(s)


def build():
    r = subprocess.run(['lake', 'build', 'fasttool'], cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0:
        print(r.stdout[-3000:], r.stderr[-2000:])
        raise SystemExit('build failed')


def replay():
    t0 = time.time()
    r = subprocess.run([EXE, 'replay', ROM, PADS, OUT], capture_output=True, text=True)
    dt = time.time() - t0
    m = re.search(r'cycles (\d+)', r.stderr)
    cyc = int(m.group(1)) if m else 0
    return dt, os.path.getsize(PADS), cyc, (r.stderr.strip().splitlines() or [''])[-1]


def main():
    if '--restore' in sys.argv:
        subprocess.run(['git', 'checkout', '--', MODEL], cwd=ROOT)
        return
    names = [a for a in sys.argv[1:]] or (['base'] + list(PATCHES))
    orig = read_model()
    try:
        for name in names:
            s = orig
            if name != 'base':
                for old, new in PATCHES[name]:
                    if old not in s:
                        raise SystemExit(f'patch {name}: pattern not found:\n{old[:200]}')
                    s = s.replace(old, new, 1)
            write_model(s)
            build()
            dt, n, cyc, msg = replay()
            print(f'{name:12s} {dt:7.2f}s {dt * 1000 / n:7.2f} ms/frame '
                  f'{dt * 1e9 / max(cyc, 1):7.1f} ns/cycle  [{msg}]')
            sys.stdout.flush()
    finally:
        write_model(orig)
        build()
        print('restored+build')


if __name__ == '__main__':
    main()
