"""Pin the foot-collision rule against the game's own block buffer, then use it as terrain.

`DoFootCheck` (`$dcf6`) loads `$eb` (the adder index) and calls `BlockBufferColli_Feet`
(`$e3e8`: `iny`, so the index is `$eb + 1`), which runs `BlockBufferCollision` (`$e3f0`)
twice -- bottom left, then bottom right.  The cell it reads is

    col = (x + BlockBuffer_X_Adder[i]) >> 4
    row = ((y + BlockBuffer_Y_Adder[i]) & $f0 - $20) >> 4

with the buffer chosen by the parity of `Player_PageLoc`.  Rather than guess `$eb`, this script
scores every `(x_adder, y_adder)` pair in the ROM's tables against the one fact the trace gives
independently: a frame ends with `Player_State = 0` exactly when the player is standing on
something.  The pair that reproduces that over the whole room is the room's foot rule.
"""

import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from accel_abs import load_csv

CACHE = os.path.join(os.path.dirname(__file__), '..', '..', '.cache', 'endgame')

X_ADDER = [0x08, 0x03, 0x0c, 0x02, 0x02, 0x0d, 0x0d, 0x08, 0x03, 0x0c, 0x02, 0x02, 0x0d, 0x0d,
           0x08, 0x03, 0x0c, 0x02, 0x02, 0x0d, 0x0d, 0x08, 0x00, 0x10, 0x04, 0x14, 0x04, 0x04]
Y_ADDER = [0x04, 0x20, 0x20, 0x08, 0x18, 0x08, 0x18, 0x02, 0x20, 0x20, 0x08, 0x18, 0x08, 0x18,
           0x12, 0x20, 0x20, 0x18, 0x18, 0x18, 0x18, 0x18, 0x14, 0x14, 0x06, 0x06, 0x08, 0x10]


def buffers():
    d = json.load(open(os.path.join(CACHE, 'terrain.json')))
    key = sorted(d, key=int)[0]
    rec = d[key]
    if isinstance(rec, dict):
        return [rec['buf1'], rec['buf2']]
    return rec


def cell(buf, x, y, xa, ya):
    col = ((x + xa) >> 4) & 15
    row = (((y + ya) & 0xF0) - 0x20) >> 4
    return buf[row * 16 + col] if 0 <= row < 13 else 0


def score(rows, bufs, xa, ya, xpage):
    bad = []
    for r in rows:
        x24 = r['p_x24']
        x = x24 & 0xFF
        page = x24 >> 8
        y = r['p_ypos']
        buf = bufs[1] if (page & 1) else bufs[0]
        m = cell(buf, x, y, xa, ya)
        grounded = r['p_state'] == 0
        if (m != 0) != grounded:
            bad.append((r['frame'], r['pad'], m, r['p_state'], y, x))
    return bad


def main():
    rows = load_csv()
    room = [r for r in rows if 17588 <= r['frame'] <= 17866]
    bufs = buffers()
    results = []
    for i, (xa, ya) in enumerate(zip(X_ADDER, Y_ADDER)):
        bad = score(room, bufs, xa, ya, 0)
        results.append((len(bad), i + 1, xa, ya, bad[:6]))
    results.sort()
    for n, idx, xa, ya, bad in results[:6]:
        print(f"index {idx:2d} xa ${xa:02x} ya ${ya:02x}: {len(room) - n}/{len(room)} agree")
        for b in bad:
            print("    frame", b[0], "pad", hex(b[1]), "metatile", hex(b[2]),
                  "state", b[3], "y", b[4], "x", b[5])


if __name__ == '__main__':
    main()
