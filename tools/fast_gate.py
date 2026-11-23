"""Gate harness for the fast Lean model (`NesMario/Fast/*.lean`, exe `fasttool`).

G2: fast model vs cynes, RAM after every frame of the TAS replay (OFFSET=0).
G4: ms/frame of `nesmario` (cycle-exact) vs `fasttool` (fast) on the same pad stream.

Usage:
  python tools/fast_gate.py g2 [N_FRAMES]     # default: all 17,868 frames
  python tools/fast_gate.py time [N_FRAMES]   # both exes, reports ms/frame
"""
import os, subprocess, sys, time

import numpy as np

sys.path.insert(0, os.path.dirname(__file__))
from fm2 import parse_fm2
from replay import boot

ROOT = os.path.join(os.path.dirname(__file__), '..')
ROM = os.path.join(ROOT, 'super-mario.nes')
FM2 = os.path.join(ROOT, 'happylee_4m54_032_official.fm2')
CACHE = os.path.join(ROOT, '.cache')
BIN = os.path.join(ROOT, '.lake', 'build', 'bin')
EXACT = os.path.join(BIN, 'nesmario')
FAST = os.path.join(BIN, 'fasttool')


def pads_all():
    fr = parse_fm2(FM2)
    return bytes(m for _, m in fr)


def cynes_dump(pads, path):
    if os.path.exists(path):
        return np.load(path)
    nes = boot()
    out = np.zeros((len(pads), 0x800), dtype=np.uint8)
    for i, p in enumerate(pads):
        nes.controller = p
        nes.step()
        out[i] = [nes[a] for a in range(0x800)]
    np.save(path, out)
    return out


def run(exe, pads, out):
    subprocess.run([exe, 'replay', ROM, pads, out], capture_output=True, text=True, check=True)


def g2(n):
    pads = pads_all()
    n = min(n or len(pads), len(pads))
    pp = os.path.join(CACHE, f'pads_{n}.bin')
    open(pp, 'wb').write(pads[:n])
    lp = os.path.join(CACHE, f'fast_ram_{n}.bin')
    t0 = time.time()
    run(FAST, pp, lp)
    dt = time.time() - t0
    fast = np.frombuffer(open(lp, 'rb').read(), dtype=np.uint8).reshape(-1, 0x800)
    ref = cynes_dump(pads[:n], os.path.join(CACHE, f'cynes_ram_{n}.npy'))
    bad = 0
    for i in range(len(fast)):
        d = np.nonzero(fast[i] != ref[i])[0]
        if len(d):
            print(f'frame {i}: {len(d)} bytes differ; first:',
                  ', '.join(f'${a:03x} fast={fast[i][a]:02x} cynes={ref[i][a]:02x}' for a in d[:12]))
            bad += 1
            if bad >= 5:
                break
    if not bad:
        print(f'G2 OK: {len(fast)} frames RAM-identical to cynes; '
              f'{dt:.1f}s = {dt * 1000 / len(fast):.2f} ms/frame')


def timeit(n):
    pads = pads_all()
    n = min(n or len(pads), len(pads))
    pp = os.path.join(CACHE, f'pads_{n}.bin')
    open(pp, 'wb').write(pads[:n])
    for name, exe in (('exact', EXACT), ('fast', FAST)):
        out = os.path.join(CACHE, f'time_{name}.bin')
        t0 = time.time()
        subprocess.run([exe, 'replay', ROM, pp, out], capture_output=True, text=True, check=True)
        dt = time.time() - t0
        print(f'{name:6s} {n} frames in {dt:8.2f}s = {dt * 1000 / n:7.3f} ms/frame'
              f'  ({n / dt:7.2f} fps)')


KS = ['195','700','1200','1800','2400','3000','3600','4200','4800','5400','6000','6600','7200',
      '7800','8400','9000','9600','10200','10800','11400','12000','12600','13200','13800','14400',
      '15000','15600','16200','17000','17800']


def g3(dir_ex, dir_fa):
    """Compare the fuzz traces of gateexact (cycle-exact model) and gatefast (fast model)."""
    n = len([f for f in os.listdir(dir_fa) if f.startswith('ram_')])
    assert n == len([f for f in os.listdir(dir_ex) if f.startswith('ram_')]), 'snapshot count differs'
    bad = 0
    for i in range(n):
        re_ = np.frombuffer(open(f'{dir_ex}/ram_{i}.bin', 'rb').read(), dtype=np.uint8).reshape(-1, 0x800)
        rf = np.frombuffer(open(f'{dir_fa}/ram_{i}.bin', 'rb').read(), dtype=np.uint8).reshape(-1, 0x800)
        ce = np.frombuffer(open(f'{dir_ex}/cyc_{i}.bin', 'rb').read(), dtype=np.uint64)
        cf = np.frombuffer(open(f'{dir_fa}/cyc_{i}.bin', 'rb').read(), dtype=np.uint64)
        if re_.shape != rf.shape:
            print(f'run {i} (TAS frame {KS[i]}): frame count differs {re_.shape} vs {rf.shape}'); bad += 1; continue
        if ce.tolist() != cf.tolist():
            j = next(k for k in range(len(ce)) if ce[k] != cf[k])
            print(f'run {i} (TAS frame {KS[i]}): cycle count differs at fuzz frame {j}: '
                  f'exact {ce[j]} fast {cf[j]}'); bad += 1; continue
        diff = np.nonzero((re_ != rf).any(axis=1))[0]
        if len(diff):
            j = int(diff[0])
            d = np.nonzero(re_[j] != rf[j])[0]
            print(f'run {i} (TAS frame {KS[i]}): RAM differs at fuzz frame {j} in {len(d)} bytes: '
                  + ', '.join(f'${a:03x} exact={re_[j][a]:02x} fast={rf[j][a]:02x}' for a in d[:8]))
            bad += 1
        else:
            print(f'run {i} (TAS frame {KS[i]}): OK {len(rf)} frames RAM+cycles identical'
                  f' (max cyc {int(cf.max())}, min cyc {int(cf.min())})')
    print(f'G3 {"FAIL" if bad else "OK"}: {n - bad}/{n} runs identical')
    return bad


def cynes_cmp(dir_fa, i, pads_path):
    """Replay one fuzz pad stream in cynes from the TAS prefix and compare with the fast model."""
    pads = pads_all()
    k = int(KS[i])
    fz = open(f'{dir_fa}/pads_{i}.bin', 'rb').read()
    stream = pads[:k] + fz
    ref = cynes_dump(stream, os.path.join(CACHE, f'cynes_fuzz_{i}.npy'))
    rf = np.frombuffer(open(f'{dir_fa}/ram_{i}.bin', 'rb').read(), dtype=np.uint8).reshape(-1, 0x800)
    bad = 0
    for j in range(len(fz)):
        d = np.nonzero(rf[j] != ref[k + j])[0]
        if len(d):
            print(f'cynes run {i} (TAS frame {k}) fuzz frame {j}: {len(d)} bytes differ; first:',
                  ', '.join(f'${a:03x} fast={rf[j][a]:02x} cynes={ref[k + j][a]:02x}' for a in d[:8]))
            bad += 1
            if bad > 3:
                break
    if not bad:
        print(f'cynes run {i} (TAS frame {k}): OK, {len(fz)} fuzz frames RAM-identical to cynes')
    return bad


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'g2'
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    if cmd == 'g3':
        g3(os.path.join(CACHE, 'g3_ex'), os.path.join(CACHE, 'g3_fa'))
    elif cmd == 'cynes':
        for i in [int(a) for a in sys.argv[2:]]:
            cynes_cmp(os.path.join(CACHE, 'g3_fa'), i, None)
    else:
        {'g2': g2, 'time': timeit}[cmd](n)

