"""Print a range of the annotated disassembly (`decompiled.html`) as plain text lines.

Addresses at line starts look like `dcbc: dd 62 dc   cmp ...`; label lines look like
`DoFootCheck:`.  Usage: python notes/scratch/romdump.py b4b0 b500 [more ranges...]
"""
import html
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PATH = os.path.join(ROOT, 'decompiled.html')


def lines():
    s = open(PATH, encoding='utf-8', errors='replace').read()
    t = html.unescape(re.sub(r'<[^>]+>', '', s))
    return t.splitlines()


def addr_of(line):
    m = re.match(r'^([0-9a-f]{4}):', line.strip())
    return int(m.group(1), 16) if m else None


def main(argv):
    lo, hi = int(argv[0], 16), int(argv[1], 16)
    ls = lines()
    started = False
    for line in ls:
        a = addr_of(line)
        if a is not None:
            if lo <= a <= hi:
                print(line.rstrip())
                started = True
            elif started and a > hi:
                return
        elif started:
            # label / comment lines between instructions
            print(line.rstrip())
            if line.strip().endswith(':') and addr_of(line) is None:
                pass


if __name__ == '__main__':
    main(sys.argv[1:])
