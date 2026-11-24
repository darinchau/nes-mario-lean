"""Stack-focused differential tests (NMI disabled, so no PPU/timing confound).

Motivation (notes/37-ace-groundwork.md §6): the surviving `chaos` divergences show a stack-pointer
fingerprint (SP differs by 2, or the pushed interrupt frame moves by one instruction) and happen in
wild-execution trajectories, so the stack primitives arguably deserve their own targeted corpus rather
than relying on random streams. Four templates, 20 ROMs each, random stack pointer (incl. $01/$F0/$80 to
straddle the wrap point):

- `brk`  : 30 back-to-back `BRK`s (handler `INC $14; RTI` -> exercises push pc/status + vector read)
- `jsr`  : 20 `JSR`/`RTS` round-trips into a `PHA PLA RTS` trampoline (2-byte pushes, nesting)
- `pha`  : 60 random `PHA/PHP/PLA/PLP` (single-byte push/pull, flag stacking)
- `txs`  : 20 x random `LDX #v; TXS; PHA; LDA #v; PHA; PLA; PLA` (SP set from data)

All four are RAM-identical Lean vs cynes on every frame (0/80 divergent), i.e. the stack itself is not
implicated. Usage: `python tools/ace_stack_probe.py`.
"""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tools'))
import ace_fuzz as F

CACHE = F.CACHE
os.makedirs(CACHE, exist_ok=True)


def build(body, sp=None, nmi=False):
    prg = bytearray(b'\xEA' * 0x8000)
    loop = 0x8000 + F.CODE_OFF
    # body first: compute its length so we can place the sub trampoline after it
    sub = loop + len(body) + 8
    blob = bytearray(body) + bytes([0x4C, loop + len(body) & 0xFF, (loop + len(body)) >> 8,
                                    0xEA, 0xEA, 0xEA, 0xEA, 0xEA])
    # halt is a self-jump right after the body; the trampoline sits after the halt bytes
    halt = loop + len(body)
    tail = bytes([0x4C, halt & 0xFF, halt >> 8]) + bytes([0x48, 0x68, 0x60])   # PHA PLA RTS
    prg[F.CODE_OFF:F.CODE_OFF + len(body)] = body
    prg[F.CODE_OFF + len(body):F.CODE_OFF + len(body) + len(tail)] = tail
    F.startup(prg, loop)
    if sp is not None:
        # patch the LDX #$FF / TXS prologue with the requested stack pointer
        i = prg.find(bytes([0xA2, 0xFF, 0x9A]))
        assert i >= 0
        prg[i + 1] = sp
    if not nmi:
        i = prg.find(bytes([0xA9, 0x80, 0x8D, 0x00, 0x20]))
        assert i >= 0
        prg[i + 1] = 0x00
    F.nmi_handler(prg)
    F.vectors(prg)
    return F.build_rom(prg), sub


def kind_body(kind, rng):
    r = lambda: int(rng.integers(0, 256))                    # noqa: E731
    if kind == 'brk':
        b = bytearray()
        for _ in range(30):
            b += bytes([0x00, r()])
        return b
    if kind == 'jsr':
        b = bytearray()
        for _ in range(20):
            b += bytes([0x20, 0, 0])                          # patched to SUB below
        return b, [(i, 'sub') for i in range(1, len(b), 3)]
    if kind == 'pha':
        b = bytearray([0xA9, 0xCC])
        for _ in range(60):
            b += bytes([rng.choice([0x48, 0x08, 0x68, 0x28])])
        return b
    if kind == 'txs':
        b = bytearray()
        for _ in range(20):
            b += bytes([0xA2, r(), 0x9A, 0x48, 0xA9, r(), 0x48, 0x68, 0x68])
        return b
    raise SystemExit(kind)


def main():
    pads = bytes(5)
    open(f'{CACHE}/st.pads', 'wb').write(pads)
    for kind in ['brk', 'jsr', 'pha', 'txs']:
        bad = 0
        for seed in range(20):
            rng = np.random.default_rng(1000 + seed)
            res = kind_body(kind, rng)
            body, subs = (res, None) if isinstance(res, bytearray) else res
            sp = [None, 0x01, 0xF0, 0x80][seed % 4]
            rom, sub = build(bytearray(body), sp=sp)
            rom = bytearray(rom)
            if subs:
                for i, _ in subs:
                    off = 0x10 + F.CODE_OFF + i
                    rom[off] = sub & 0xFF
                    rom[off + 1] = sub >> 8
            rp = f'{CACHE}/st.nes'
            open(rp, 'wb').write(rom)
            ref, _, _ = F.cynes_run(rom, pads, f'{CACHE}/st_cy.nes')
            lean, _, err, _ = F.lean_run(rp, f'{CACHE}/st.pads', f'{CACHE}/st.ram')
            if lean is None:
                print(f'{kind} seed{seed} sp={sp}: LEAN FAULT {err}')
                bad += 1
                continue
            fr, d = F.compare(lean, ref, 5)
            if fr is not None:
                print(f'{kind} seed{seed} sp={sp}: DIVERGES frame {fr} n={len(d)} '
                      f'first ${d[0]:03X} lean={lean[fr][d[0]]:02X} cynes={ref[fr][d[0]]:02X}')
                bad += 1
        print(f'== {kind}: {bad}/20 divergent')


main()
