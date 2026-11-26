#!/usr/bin/env python3
"""Static census of everything that can touch the 6502 stack page ($0100-$01FF).

The point of this script is to make one claim mechanical: **no game code stores a byte
into the stack page**.  The only writes are the hardware stack operations, and the only
`txs` is the reset-time `ldx #$FD ; txs`.  If that holds, every byte in `$0100-$01FF`
is a pushed ROM return address, a pushed status byte, or a leftover of one - which is
what makes a page-1 wild pc a `BRK` detour rather than ACE.

Classes reported:
  direct-store   `sta/stx/sty/inc/dec/asl/lsr/rol/ror $01xx`
  direct-read    any other instruction with a literal `$01xx` operand
  indirect-store `sta (zp,x)` / `sta (zp),y` (pointer can be pointed at page 1)
  indirect-read  `lda (zp),y` / `lda (zp,x)` / `cmp (...)` / `bit $0100,x` etc.
  stack-ops      tsx txs pha php pla plp jsr rts rti brk

Usage: python tools/stack_census.py [--verbose]
"""
import argparse
import os
import re
import sys

sys.stdout.reconfigure(encoding='utf-8')

HERE = os.path.dirname(os.path.abspath(__file__))
LISTING = os.path.join(HERE, '..', '.cache', 'smb.txt')

STORE_OP = {'sta', 'stx', 'sty', 'inc', 'dec', 'asl', 'lsr', 'rol', 'ror'}
STACK_OP = ['tsx', 'txs', 'pha', 'php', 'pla', 'plp', 'jsr', 'rts', 'rti', 'brk']
LINE = re.compile(r'^([0-9a-f]{4}): ((?:[0-9a-f]{2} )+)\s*(\S+)\s*(.*)$', re.I)


def parse():
    for raw in open(LISTING, encoding='utf-8', errors='replace'):
        m = LINE.match(raw.strip())
        if not m:
            continue
        addr, _bytes, mn, operand = m.group(1), m.group(2), m.group(3).lower(), m.group(4)
        operand = operand.split(';', 1)[0].strip()
        yield int(addr, 16), mn, operand


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--verbose', action='store_true')
    a = ap.parse_args()

    direct_store, direct_read = [], []
    ind_store, ind_read = [], []
    stack = {op: [] for op in STACK_OP}
    for addr, mn, op in parse():
        if mn in stack:
            stack[mn].append((addr, op))
        if mn in STORE_OP:
            if re.fullmatch(r'\$01[0-9a-f]{2}', op):
                direct_store.append((addr, mn, op))
            elif op.startswith('(') and op.endswith('),y'):
                ind_store.append((addr, mn, op))
            elif op.startswith('(') and op.endswith(',x)'):
                ind_store.append((addr, mn, op))
        else:
            if re.fullmatch(r'\$01[0-9a-f]{2}', op):
                direct_read.append((addr, mn, op))
            elif op.startswith('(') and (op.endswith('),y') or op.endswith(',x)')):
                ind_read.append((addr, mn, op))

    print(f"direct stores into $0100-$01FF : {len(direct_store)}")
    for t in direct_store[:20]:
        print(f"   ${t[0]:04X} {t[1]} {t[2]}")
    print(f"indirect stores (pointer store) : {len(ind_store)}")
    for t in ind_store[:20]:
        print(f"   ${t[0]:04X} {t[1]} {t[2]}")
    print(f"other instructions naming $01xx : {len(direct_read)}")
    for t in direct_read[:20]:
        print(f"   ${t[0]:04X} {t[1]} {t[2]}")
    print(f"indirect reads                  : {len(ind_read)}")
    if a.verbose:
        for t in ind_read:
            print(f"   ${t[0]:04X} {t[1]} {t[2]}")
    print("\nstack ops:")
    for op in STACK_OP:
        hits = stack[op]
        sites = ', '.join(f"${h[0]:04X}" for h in hits[:6]) + (' ...' if len(hits) > 6 else '')
        print(f"  {op:4s} {len(hits):4d}   {sites}")
    txs = stack['txs']
    print("\nconclusion:")
    print(f"  * {len(direct_store)} direct stores into the stack page"
          + (" -> the page is written only by pushes" if not direct_store else " -> CHECK"))
    print(f"  * {len(ind_store)} indirect stores exist; each can be pointed at page 1, so the"
          " write proof needs their zp pointer variables bounded")
    if txs:
        print(f"  * txs only at {', '.join(f'${t[0]:04X}' for t in txs)}"
              f" (operand {' ; '.join(t[1] for t in txs)})")


if __name__ == '__main__':
    main()
