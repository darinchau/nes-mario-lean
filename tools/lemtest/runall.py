"""Run both differential tests against the real ROM and print one summary line.

  sweep.py -- replay the HappyLee 4:54.032 TAS frame by frame and check every airborne frame
              of the real ROM against the Lean equations in `NesMario/Bounds/Jump.lean`.
  grid.py  -- inject a controlled `(Y_Speed, Y_MoveForce, YMF_Dummy, Y_Position, force)` state
              into the real ROM and compare one frame of `ImposeGravity`.
  apex.py  -- split the TAS into jump windows and check the *integral*, `jump_apex_le`.

Usage: python tools/lemtest/runall.py [movie.fm2]
Prints: lemtest: 12823/12823 states matched
Exit code 1 if any state is unexplained.
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def run(script, *args):
    p = subprocess.run([sys.executable, os.path.join(HERE, script), *args],
                       capture_output=True, text=True)
    sys.stdout.write(p.stdout)
    if p.stderr:
        sys.stderr.write(p.stderr)
    return p.stdout, p.returncode


def main():
    movie = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        HERE, '..', '..', 'happylee_4m54_032_official.fm2')
    out1, rc1 = run('sweep.py', movie)
    out2, rc2 = run('grid.py', movie)
    out3, rc3 = run('apex.py', movie)

    m1 = re.search(r'lemtest/sweep: (\d+)/(\d+) airborne frames matched', out1)
    m2 = re.search(r'lemtest/grid: (\d+)/(\d+) states matched', out2)
    m3 = re.search(r'lemtest/apex: (\d+)/(\d+) impulses within bound', out3)
    if not m1 or not m2 or not m3:
        print('lemtest: FAILED to parse sub-test output')
        return 1
    exact1, tot1 = int(m1.group(1)), int(m1.group(2))
    exact2, tot2 = int(m2.group(1)), int(m2.group(2))
    exact3, tot3 = int(m3.group(1)), int(m3.group(2))
    exact = exact1 + exact2 + exact3
    tot = tot1 + tot2 + tot3
    print()
    print('lemtest: %d/%d states matched (%d/%d airborne TAS frames, %d/%d injected states,'
          ' %d/%d jump apexes)' % (exact, tot, exact1, tot1, exact2, tot2, exact3, tot3))
    return 0 if rc1 == 0 and rc2 == 0 and rc3 == 0 and exact == tot else 1


if __name__ == '__main__':
    sys.exit(main())
