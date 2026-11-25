#!/usr/bin/env python3
"""Provenance of every reachable RAM dispatch target: which site and which dispatch value `A`
produce it, and whether `A` is inside the site's table (in-table entries are routines, so a
low target always means an off-table read).

`A` values above the site's census maximum are already excluded (guard census, notes/60 4b), so
what remains is the *reachable* set: the page-0 liveness question is then per address "can the
index at this site really take that value?".

Usage: python tools/page0_provenance.py [--pages 0,1]
"""
import argparse
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import guard_census
import jumpengine_tables as jt

# Table lengths (`notes/55` 3, cross-checked in `notes/60`): entries *after* the last real
# routine are the off-table reads that make low targets possible.
TABLE_LEN = {
    0x8215: 4, 0x8234: 4, 0x83A3: 5, 0x856A: 15, 0x921B: 3, 0x92C8: 8, 0x9664: 47, 0x9743: 5,
    0xAEDF: 4, 0xB04C: 13, 0xB34E: 4, 0xBDBD: 9, 0xC27F: 55, 0xC7A8: 8, 0xC88F: 34,
    0xC907: 21, 0xC987: 7, 0xD2E5: 5,
}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--pages', default='0,1')
    pages = {int(p) for p in ap.parse_args().pages.split(',')}

    prg, _ = jt.load_rom()
    maxa = {d['site']: d['maxa'] for d in guard_census.census()}

    rows = []
    for site in jt.sites():
        for A in range(maxa[site] + 1):
            t = jt.target_at(prg, site, A)
            if t < 0x2000:   # real RAM; $2000-$7FFF on NROM is open bus, a different class
                eff = t % 0x800
                if eff >> 8 in pages:
                    rows.append((eff >> 8, eff, site, A, t, TABLE_LEN.get(site)))

    for page in sorted(pages):
        sub = [r for r in rows if r[0] == page]
        addrs = sorted({r[1] for r in sub})
        print(f"page {page}: {len(sub)} reachable (site, A) pairs -> {len(addrs)} addresses "
              f"${min(addrs):03X}..${max(addrs):03X}" if addrs else f"page {page}: none")
        by = {}
        for _, eff, site, A, t, ln in sub:
            by.setdefault(eff, []).append((site, A, t, ln))
        for eff in addrs:
            prods = by[eff]
            first = ', '.join(f"${s:04X}/A={A}" for s, A, _, _ in prods)
            lens = {ln for *_, ln in prods}
            state = ('in-table!' if any(ln is not None and A < ln for _, A, _, ln in prods)
                     else f"off-table of {sorted(l for l in lens if l)}")
            print(f"  ${eff:03X}  {state:22s} {first}")
        print()

    print("per-site off-table window [len, maxA] (a liveness proof must show A never lands there):")
    for site in jt.sites():
        ln, ma = TABLE_LEN.get(site), maxa[site]
        if ln is None:
            continue
        print(f"  ${site:04X}  len={ln:2d}  maxA={ma:3d}  window={'empty' if ma < ln else f'{ln}..{ma}'}")


if __name__ == '__main__':
    main()
