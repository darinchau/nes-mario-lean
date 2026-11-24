"""Debugging harness for Lean-model vs cynes divergences on synthetic ROMs.

cynes' save state starts with the CPU: offset 0 `_frozen`, 1 `a`, 2 `x`, 3 `y`, 4 `m`,
5 `sp`, 6-7 `pc` (LE), 8-9 `_target_address` (LE), 10 `_status`  (cynes/src/cpu.cpp
`CPU::stream_state`, and `NES::stream_state` streams the CPU first) -- so the whole CPU
register file is readable from `nes.save()`.

`nesmario cover ROM PADS OUT` prints `crashed <0|1>` and `state <pc> <a> <x> <y> <sp> <p>`
after the last frame, so the same registers are available on the Lean side.

Usage:
  python tools/ace_dbg.py <rom.nes> [--frames N] [--pads HEX]      # register + RAM compare
  python tools/ace_dbg.py --corpus [--roms N] [--frames N]         # rank failing chaos ROMs
  python tools/ace_dbg.py --bisect <rom.nes>                       # shrink a chaos ROM body
"""
import argparse
import os
import subprocess
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(__file__))
import ace_fuzz as F                                        # noqa: E402
import cynes                                                # noqa: E402

REGS = ('frozen', 'a', 'x', 'y', 'm', 'sp', 'pc', 'target', 'status')


def cynes_regs(nes):
    s = bytes(nes.save())
    return dict(frozen=bool(s[0]), a=s[1], x=s[2], y=s[3], m=s[4], sp=s[5],
                pc=s[6] | s[7] << 8, target=s[8] | s[9] << 8, status=s[10])


def lean_state(out):
    for line in out.splitlines():
        p = line.split()
        if p[:1] == ['state']:
            return dict(pc=int(p[1]), a=int(p[2]), x=int(p[3]), y=int(p[4]), sp=int(p[5]),
                        status=int(p[6]))
    return None


def run(rom_bytes, pads):
    """(lean_ram, lean_state, cynes_ram, cynes_regs_per_frame)."""
    rp = os.path.join(F.CACHE, 'dbg.nes')
    pp = os.path.join(F.CACHE, 'dbg.pads')
    lp = os.path.join(F.CACHE, 'dbg.ram')
    os.makedirs(F.CACHE, exist_ok=True)
    open(rp, 'wb').write(rom_bytes)
    open(pp, 'wb').write(pads)
    lean, _, crashed, _ = F.lean_run(rp, pp, lp)
    r = subprocess.run([F.EXE, 'cover', rp, pp, lp], capture_output=True, text=True)
    lstate = lean_state(r.stdout)
    if lean is None:
        print('LEAN FAULT/CASCADE:', r.stdout.strip().splitlines()[-1:] or r.stderr.strip())
    nes = cynes.NES(rp)
    st = nes.save()
    st[24] = 0
    nes.load(st)
    nes.step(1)
    nes.reset()
    out = np.zeros((len(pads), 0x800), dtype=np.uint8)
    regs = []
    for i, p in enumerate(pads):
        nes.controller = int(p)
        nes.step()
        regs.append(cynes_regs(nes))
        out[i] = [nes[a] for a in range(0x800)]
    return lean, lstate, out, regs


def report(rom_bytes, pads, verbose=True):
    lean, lstate, ref, regs = run(rom_bytes, pads)
    if lean is None:
        return None
    first = None
    for i in range(len(pads)):
        d = np.nonzero(lean[i] != ref[i])[0]
        if len(d) and first is None:
            first = i
        if verbose:
            print(f'  frame {i}: {len(d)} diff bytes'
                  + (f' first at ${d[0]:03X} lean={lean[i][d[0]]:02X} cynes={ref[i][d[0]]:02X}'
                     if len(d) else '')
                  + f' cynes regs pc={regs[i]["pc"]:04X} a={regs[i]["a"]:02X} '
                    f'x={regs[i]["x"]:02X} y={regs[i]["y"]:02X} sp={regs[i]["sp"]:02X}')
    print('lean final state:', lstate, ' cynes final:', regs[-1])
    if first is not None:
        print(f'FIRST DIVERGENCE at frame {first}; cynes regs there: {regs[first]}')
    return first


def corpus(n_roms, frames, seed=1234):
    """Rank the failing chaos ROMs by how few bytes differ (easiest to debug first)."""
    rng = np.random.default_rng(seed + 7)
    rows = []
    for k in range(n_roms):
        rom = F.gen_chaos_rom(seed + 100 + k)
        pads = rng.integers(0, 256, size=frames, dtype=np.uint8).tobytes()
        lean, lstate, ref, regs = run(rom, pads)
        if lean is None:
            rows.append((k, -1, 'lean fault'))
            continue
        bad = [(i, int((lean[i] != ref[i]).sum())) for i in range(len(pads))
               if (lean[i] != ref[i]).any()]
        rows.append((k, bad[0][1] if bad else 0, f'first frame {bad[0][0]}' if bad else 'clean'))
    rows.sort(key=lambda r: (r[1] < 0, r[1]))
    for k, n, note in rows[:20]:
        print(f'chaos{k}: diffs {n} {note}')
    print(f'{sum(1 for r in rows if r[1] == 0)}/{len(rows)} clean')


def bisect(rom_path, frames=3):
    """Shrink a chaos ROM body: find the shortest prefix that still diverges (tail -> JMP self)."""
    rom = open(rom_path, 'rb').read()
    prg = bytearray(rom[16:16 + 0x8000])
    body = prg[F.CODE_OFF:F.CODE_OFF + 200]
    pads = bytes(frames)

    def diverges(k):
        p = bytearray(prg)
        jmp_addr = 0x8000 + F.CODE_OFF + k
        p[F.CODE_OFF + k: F.CODE_OFF + 200] = (
            bytes([0x4C, jmp_addr & 0xFF, jmp_addr >> 8]) + bytes(200))[:200 - k]
        new = bytes(rom[:16]) + bytes(p) + rom[16 + 0x8000:]
        lean, lstate, ref, regs = run(new, pads)
        return lean is not None and (lean != ref).any()

    lo, hi = 0, 200
    print(f'diverges(full body)={diverges(200)}')
    while lo < hi:
        mid = (lo + hi) // 2
        if diverges(mid):
            hi = mid
        else:
            lo = mid + 1
    print(f'minimal divergent prefix: {lo} bytes of body = {body[:lo].hex()}')
    if lo:
        print(f'  last byte 0x{body[lo - 1]:02X} at PRG ${0x8000 + F.CODE_OFF + lo - 1:04X} '
              f'(decodes as {F.OP[body[lo - 1]]}/{F.MODE[body[lo - 1]]})')

def linear_decode(body, start=0x8200):
    """Decode a byte string as a straight-line cynes-decoded instruction stream."""
    pc, out = 0, []
    while pc < len(body):
        opc = body[pc]
        n = F.MODE_SIZE[F.MODE[opc]]
        out.append((start + pc, opc, bytes(body[pc:pc + n])))
        pc += n
    return out


def split(rom_path, frames=2, limit=60):
    """Truncation bisect on *instruction boundaries*: the first boundary whose halt still
    diverges identifies the instruction that makes the two machines disagree."""
    rom = open(rom_path, 'rb').read()
    prg = bytearray(rom[16:16 + 0x8000])
    body = bytes(prg[F.CODE_OFF:F.CODE_OFF + 200])
    pads = bytes(frames)
    ins = linear_decode(body)[:limit]
    ctl = [i for i, (_, o, _) in enumerate(ins)
           if F.MODE[o] in ('rel', 'ind') or o in (0x00, 0x20, 0x40, 0x4C, 0x60)]
    print(f'{len(ins)} instructions decoded; control-flow at {[hex(a) for a, _, _ in [ins[i] for i in ctl]]}')

    def halts_here(off):
        p = bytearray(prg)
        p[F.CODE_OFF + off:F.CODE_OFF + off + 3] = bytes([0x4C, (0x8000 + F.CODE_OFF + off) & 0xFF,
                                                          (0x8000 + F.CODE_OFF + off) >> 8])
        new = bytes(rom[:16]) + bytes(p) + rom[16 + 0x8000:]
        lean, lstate, ref, regs = run(new, pads)
        if lean is None:
            return None
        return bool((lean != ref).any())

    lo, hi = 0, len(ins) - 1
    print('full-body diverges:', halts_here(200))
    while lo < hi:
        mid = (lo + hi) // 2
        off = ins[mid][0] - 0x8200
        d = halts_here(off)
        if d:
            hi = mid
        else:
            lo = mid + 1
    addr, opc, raw = ins[lo]
    prev = ins[lo - 1] if lo else None
    print(f'first divergent boundary: instruction #{lo} at ${addr:04X}: '
          f'{raw.hex()} = {F.OP[opc]}/{F.MODE[opc]}'
          + (f'  (prev #{lo - 1} at ${prev[0]:04X} {prev[2].hex()} '
             f'{F.OP[prev[1]]}/{F.MODE[prev[1]]})' if prev else ''))
    return ins[lo]


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('rom', nargs='?')
    ap.add_argument('--frames', type=int, default=3)
    ap.add_argument('--pads', default=None)
    ap.add_argument('--corpus', action='store_true')
    ap.add_argument('--roms', type=int, default=40)
    ap.add_argument('--bisect', action='store_true')
    ap.add_argument('--split', action='store_true')
    a = ap.parse_args()
    os.makedirs(F.CACHE, exist_ok=True)
    if a.corpus:
        corpus(a.roms, max(a.frames, 3))
    elif a.bisect:
        bisect(a.rom, a.frames)
    elif a.split:
        split(a.rom, max(a.frames, 2))
    else:
        pads = bytes.fromhex(a.pads) if a.pads else bytes(a.frames)
        report(open(a.rom, 'rb').read(), pads)
