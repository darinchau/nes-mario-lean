#!/usr/bin/env python3
"""Measure the dispatch value `A` at every `jsr JumpEngine` in a movie and compare it with the
site's table length: `A < len` is the in-table invariant (note 64 section 1).

Uses `pc_audit`'s `AUDIT_HIST` hook: the tool counts `A` at each site listed in a file.

Usage:
  python tools/dispatch_hist.py MOVIE.fm2 --frames 17868 [--start 0]
Writes `.cache/sites.txt`, runs `tools/cynes_trace/pc_audit.exe` with `AUDIT_HIST`, and prints
one row per site with table length, observed max `A`, and headroom.
"""
import argparse
import os
import re
import subprocess
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..'))
sys.path.insert(0, HERE)

import jumpengine_tables as jt
from page0_provenance import TABLE_LEN


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('movie')
    ap.add_argument('--frames', type=int, default=17868)
    ap.add_argument('--start', type=int, default=0)
    a = ap.parse_args()

    sites = jt.sites()
    site_file = os.path.join(ROOT, '.cache', 'sites.txt')
    os.makedirs(os.path.dirname(site_file), exist_ok=True)
    with open(site_file, 'w') as f:
        f.write('\n'.join(f'{s:04X}' for s in sites) + '\n')

    env = dict(os.environ, AUDIT_HIST=site_file,
               AUDIT_MAP=os.path.join(ROOT, '.cache', 'allstarts_full.bin'),
               AUDIT_OFFMAP='1', AUDIT_END=str(a.frames))
    cmd = [sys.executable, os.path.join(HERE, 'pc_audit.py'), a.movie,
           '--frames', str(a.frames)]
    out = subprocess.run(cmd, env=env, capture_output=True, text=True)
    hist = Counter()
    for line in out.stdout.splitlines():
        m = re.match(r'HIST site=([0-9A-F]+) distinct=(\d+) obs=\[([^\]]*)\]', line)
        if m:
            hist[m.group(1)] = [int(x) for x in m.group(3).split(',') if x]
        elif line.startswith(('AUDIT', 'STACK')):
            print(line)

    print(f"\n{'site':6s} {'len':>4s} {'max':>4s} {'distinct':>8s}  verdict")
    bad = 0
    for site in sites:
        key = f'{site:04X}'
        obs = hist.get(key)
        length = TABLE_LEN.get(site)
        if not obs:
            print(f"${key:5s} {length if length else '?':>4} {'--':>4} {0:8d}  never dispatched")
            continue
        mx = max(obs)
        ok = length is None or mx < length
        bad += 0 if ok else 1
        print(f"${key:5s} {length if length is not None else '?':>4} {mx:4d} {len(obs):8d}  "
              f"{'in-table' if length is not None and ok else 'len ?' if ok else 'OFF-TABLE'}")
    print(f"\noff-table sites: {bad}")
    return 0 if bad == 0 else 3


if __name__ == '__main__':
    sys.exit(main())
