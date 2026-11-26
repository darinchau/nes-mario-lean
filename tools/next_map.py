#!/usr/bin/env python3
"""Emit `.cache/nxt.bin`: for every ROM address, the address of the next listed line.

`pc_audit` uses it (`AUDIT_NEXT`) to decide whether a pc change is fall-through (sequential) or a
real control transfer, which is what `AUDIT_XFERS` records.  Addresses that are not listed map to
0, so a transfer into them is always recorded.
"""
import os
import re
import struct

import pc_map

nxt = [0] * 0x10000
addrs = sorted({int(m.group(1), 16) for m in
                (re.match(r'^([0-9a-f]{4}):\s+[0-9a-f]{2}', ln)
                 for ln in open(pc_map.LISTING, encoding='utf-8', errors='replace'))
                if m})
for i, a in enumerate(addrs):
    nxt[a] = addrs[i + 1] if i + 1 < len(addrs) else 0
out = os.path.join(os.path.dirname(pc_map.LISTING), 'nxt.bin')
with open(out, 'wb') as f:
    f.write(struct.pack('<%dH' % 0x10000, *nxt))
print(f'{out}: {len(addrs)} listed lines')
