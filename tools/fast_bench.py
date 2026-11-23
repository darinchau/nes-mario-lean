"""G4: speed of the cycle-exact Lean model (`nesmario`) vs the fast model (`fasttool`).

Both exes do the same work (replay N frames of the TAS, writing 2 KiB RAM per frame), same
machine, same build mode (`lake build`, default). Runs are interleaved A/B/A/B/... so that
load spikes hit both models, and the best run of each is reported (min).

Usage: python tools/fast_bench.py [N_FRAMES] [ROUNDS]
"""
import os, subprocess, sys, time

sys.path.insert(0, os.path.dirname(__file__))
from fast_gate import EXACT, FAST, ROM, CACHE, pads_all


def main(nf=1200, rounds=3):
    pads = pads_all()[:nf]
    pp = os.path.join(CACHE, f'pads_{nf}.bin')
    open(pp, 'wb').write(pads)
    best = {'exact': 1e9, 'fast': 1e9}
    for r in range(rounds):
        for name, exe in (('exact', EXACT), ('fast', FAST)):
            out = os.path.join(CACHE, f'bench_{name}.bin')
            t0 = time.time()
            subprocess.run([exe, 'replay', ROM, pp, out], capture_output=True, check=True)
            dt = time.time() - t0
            best[name] = min(best[name], dt)
            print(f'round {r} {name:6s} {dt:7.2f}s', flush=True)
    e, f = best['exact'], best['fast']
    print(f'\nbest of {rounds}, {nf} frames:')
    print(f'  exact {e:7.2f}s = {e * 1000 / nf:7.3f} ms/frame ({nf / e:7.2f} fps)')
    print(f'  fast  {f:7.2f}s = {f * 1000 / nf:7.3f} ms/frame ({nf / f:7.2f} fps)')
    print(f'  speed-up {e / f:.2f}x   (gate: >= 20x)')
    return e, f


if __name__ == '__main__':
    nf = int(sys.argv[1]) if len(sys.argv) > 1 else 1200
    rounds = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    main(nf, rounds)
