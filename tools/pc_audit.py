#!/usr/bin/env python3
"""Run the whole-run pc audit (`W`/`S` oracles) over an FM2 or BK2 movie.

    W  (this script, always)          every executed pc is in $8000-$FFFF
    S  (this script + pc_map.py)      every executed pc is a known instruction start

Exit status: 0 = both oracles clean, 3 = only `offmap` hits (control flow left the game's
instructions but stayed in ROM), 4 = `ram`/`io` hits (pc left ROM: the weaker no-ACE invariant
failed). That makes this usable as a fuzz/replay gate.

`--poke FRAME:ADDR:VAL` writes RAM between frames; that is how the audit is *validated* on known
wild dispatches, e.g. `--poke 30:0x073C:0x0F` ($2020) or `--poke 1500:0x0746:0x04` ($D3A2).

Usage: python tools/pc_audit.py <movie.fm2|movie.bk2> [--frames N] [--no-starts] [--maxhits N]
Build first: `CYNES_SRC=... sh tools/cynes_trace/build.sh` (also builds pc_audit.exe).
"""
import argparse
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..')
sys.path.insert(0, HERE)

EXE = os.path.join(ROOT, '.cache', 'cynes-trace', 'pc_audit.exe')
ROM = os.path.join(ROOT, 'super-mario.nes')
STARTS = os.path.join(ROOT, '.cache', 'smb_starts.bin')


def pads_bytes(movie):
    """(per-frame cynes controller byte, per-frame reset flag) for an .fm2 or .bk2 movie."""
    if movie.lower().endswith('.bk2'):
        from bk2 import parse_bk2
        _, frames = parse_bk2(movie)
        return (bytes(f.p1 for f in frames),
                bytes(1 if f.reset else 0 for f in frames))
    from fm2 import parse_fm2
    fr = parse_fm2(movie)
    # The FM2 `|cmd|` column is deliberately ignored: tools/replay.py's verified sync recipe
    # (power on, one boot frame, reset, then frame i on step i) replays this movie without it.
    cmds = [(i, c) for i, (c, _) in enumerate(fr) if c]
    if cmds:
        print(f'note: {len(cmds)} FM2 command frame(s) ignored, e.g. {cmds[:3]}')
    return bytes(m & 0xFF for _, m in fr), bytes(len(fr))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('movie')
    ap.add_argument('--frames', type=int, default=None)
    ap.add_argument('--no-starts', action='store_true')
    ap.add_argument('--maxhits', type=int, default=6)
    ap.add_argument('--poke', action='append', default=[], metavar='FRAME:ADDR:VAL',
                    help='RAM write before that frame (positive controls), e.g. 30:0x073C:0x0F')
    a = ap.parse_args()

    if not os.path.exists(EXE):
        sys.exit(f'missing {EXE}; run: CYNES_SRC=/c/tmp/cynes-src sh tools/cynes_trace/build.sh')
    if not a.no_starts and not os.path.exists(STARTS):
        subprocess.run([sys.executable, os.path.join(HERE, 'pc_map.py')], check=True)

    pads, resets = pads_bytes(a.movie)
    if a.frames is not None:
        pads, resets = pads[:a.frames], resets[:a.frames]
    pads_path = os.path.join(ROOT, '.cache', 'pc_audit_pads.bin')
    resets_path = os.path.join(ROOT, '.cache', 'pc_audit_resets.bin')
    os.makedirs(os.path.dirname(pads_path), exist_ok=True)
    open(pads_path, 'wb').write(pads)
    open(resets_path, 'wb').write(resets)
    n_reset = sum(1 for r in resets if r)

    cmd = [EXE, ROM, pads_path, str(len(pads))]
    if not a.no_starts:
        cmd.append(STARTS)
    cmd.append(resets_path)

    env = dict(os.environ, AUDIT_MAXHITS=str(a.maxhits))
    if a.poke:
        env['AUDIT_POKE'] = ','.join(a.poke)
    # cynes randomises mapper fill ($6000-$7FFF / nametables) at construction, so without the
    # reference fill the same movie boots different memory contents in different processes.
    fill = os.path.join(ROOT, 'tools', 'cynes_trace', 'fill', 'cynes-0.1.2-wheel.fill')
    if os.path.exists(fill):
        env['CYNES_FILL'] = fill
    print(f'{os.path.basename(a.movie)}: {len(pads)} frames, {n_reset} reset frame(s), oracles '
          + ('W only' if a.no_starts else 'W+S'))
    r = subprocess.run(cmd, capture_output=True, text=True, env=env)
    out = r.stdout
    print(out, end='')
    if r.returncode != 0:
        print(r.stderr, file=sys.stderr)
        return r.returncode

    summary = [ln for ln in out.splitlines() if ln.startswith('AUDIT')]
    if not summary:
        print('no AUDIT line', file=sys.stderr)
        return 5
    f = dict(kv.split('=') for kv in summary[-1].split()[1:])
    ram, io, offmap = int(f['ram']), int(f['io']), int(f['offmap'])
    verdict = ('CLEAN: pc stayed in ROM at instruction starts' if not (ram or io or offmap) else
               f'FAILED: {ram} RAM pc hits, {io} I/O-space pc hits, {offmap} off-map pc hits')
    print(f'verdict: {verdict}')
    return 4 if (ram or io) else 3 if offmap else 0


if __name__ == '__main__':
    sys.exit(main())
