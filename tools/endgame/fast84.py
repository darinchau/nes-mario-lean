#!/usr/bin/env python3
"""Driver + differential test for the native SMB engine (tools/endgame/gen84.rs).

The native engine is a straight transpilation of the PRG (see cgen84.py); it is fast enough
(~1e4-1e5 frames/s) to brute-force 8-4, but it has to be shown to agree with cynes before any
of its numbers may be trusted.  `difftest` replays the TAS on both emulators frame by frame over
[a, b) and compares the full 2 KiB of RAM after every frame.

Usage:
    python tools/endgame/fast84.py --difftest 15222 17866
    python tools/endgame/fast84.py --bench 2000
"""
import argparse
import os
import subprocess
import sys
import time

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.dirname(_HERE))

EXE = os.path.join(ROOT, '.cache', 'gen84.exe')
RAM_OFF = 11234          # cynes savestate layout (tools/search/nes.py: RAM_OFF/RAM_LEN)
RAM_LEN = 0x800


def ram_of(st):
    return np.asarray(st[RAM_OFF:RAM_OFF + RAM_LEN], dtype=np.uint8).tobytes()


class Fast:
    """One native engine process; state = 2 KiB RAM, `step` = one NMI pass."""

    def __init__(self, exe=EXE):
        self.p = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  text=True, bufsize=1)

    def _cmd(self, line):
        self.p.stdin.write(line + '\n')
        self.p.stdin.flush()
        return self.p.stdout.readline().strip()

    def load(self, ram):
        assert len(ram) == RAM_LEN, len(ram)
        r = self._cmd('LOAD ' + bytes(ram).hex())
        assert r == 'OK', r

    def state(self):
        r = self._cmd('STATE')
        return bytes.fromhex(r.split()[1])

    def run(self, pads):
        r = self._cmd('RUN %d %s' % (len(pads), bytes(pads).hex()))
        return bytes.fromhex(r.split()[1])

    def step(self, pad):
        r = self._cmd('RUNONE %02x' % pad)
        toks = r.split()
        return bytes.fromhex(toks[1]), int(toks[2][1:])

    def oper(self):
        r = self._cmd('OPERMODE').split()
        return int(r[1]), int(r[2])

    def bench(self, n):
        r = self._cmd('BENCH %d' % n).split()
        return int(r[1]), float(r[2])

    def close(self):
        try:
            self._cmd('QUIT')
        finally:
            self.p.kill()


def _common():
    import endgame.common as C
    return C


def difftest(a, b, verbose=True, stop_at_first=True):
    """Compare native vs cynes RAM for every frame in [a, b)."""
    C = _common()
    pads = C.pads()
    emu, st0 = C.replay_to(a)
    f = Fast()
    f.load(ram_of(st0))
    st = st0
    bad = []
    t0 = time.time()
    for fr in range(a, b):
        assert np.array_equal(ram_of(st), f.state()), 'start mismatch at frame %d' % fr
        emu.step(int(pads[fr]))
        st = emu.save()
        got, busted = f.step(int(pads[fr]))
        want = ram_of(st)
        if busted:
            bad.append((fr, 'BUSTED step limit'))
            break
        if got != want:
            diff = [i for i in range(RAM_LEN) if got[i] != want[i]]
            bad.append((fr, diff[:12]))
            if verbose:
                print('frame %d: %d RAM bytes differ, first: %s' % (fr, len(diff), [
                    ('$%04x' % i, '%02x' % want[i], '%02x' % got[i]) for i in diff[:12]]))
            if stop_at_first:
                break
        elif verbose and (fr - a) % 500 == 0:
            print('  frame %d ok (%.1fs)' % (fr, time.time() - t0))
    dt = time.time() - t0
    print('difftest %d..%d: %s (%.1fs, %.0f frames/s)' % (
        a, b, 'MATCH' if not bad else 'DIVERGED %s' % bad[:3], dt, (b - a) / max(dt, 1e-9)))
    f.close()
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--difftest', nargs=2, type=int, metavar=('A', 'B'))
    ap.add_argument('--bench', type=int, default=0)
    args = ap.parse_args()
    if args.difftest:
        difftest(args.difftest[0], args.difftest[1])
    if args.bench:
        C = _common()
        emu, st0 = C.replay_to(16718)
        f = Fast()
        f.load(ram_of(st0))
        print('native bench:', f.bench(args.bench))
        f.close()


if __name__ == '__main__':
    main()
