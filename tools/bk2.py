"""BizHawk .bk2 movie parsing (headless; no emulator dependency).

A `.bk2` is a zip archive. The members we need:

| member | content |
|---|---|
| `Header.txt` | `MovieVersion`, `Core`, `Platform`, `rerecordCount`, `PAL`, `GameName`, `MD5`, `Author`, `emuVersion`, `OriginalEmuVersion` — one `key value` per line |
| `Input Log.txt` | `[Input]`, then `LogKey:<keys>`, then one line per frame, then `[/Input]` |
| `SyncSettings.json` | core settings (for NesHawk: `RegionOverride`, controller ports, `InitialWRamStatePattern`) |
| `Core.bin`/`BizState 1.0` | binary savestate anchor (only if the movie embeds one) |

`LogKey` is `#Reset|Power|#P1 Up|P1 Down|P1 Left|P1 Right|P1 Start|P1 Select|P1 B|P1 A|#P2 …|`.
`#`-prefixed entries are section labels and each group is one space-free field of every
data line, so the data line `|r.|........|........|` is

    field 1 = "r."          -> Reset group: 'r' = reset this frame, '.' = no
                                    ('P' in the Power column = power-on this frame)
    field 2 = "........"    -> P1, in the order Up,Down,Left,Right,Start,Select,B,A
    field 3 = "........"    -> P2, same order

Note the P1 order differs from FCEUX FM2's `RLDUTSBA`; `frame_mask` returns the cynes
controller bitmask so both movie formats land in the same bit space.
"""
import os
import re
import zipfile

# cynes controller bit order (see tools/fm2.py / notes/30).
BIT = {'R': 0x01, 'L': 0x02, 'D': 0x04, 'U': 0x08,
       'T': 0x10, 'S': 0x20, 'B': 0x40, 'A': 0x80}

# BizHawk LogKey per-port field order (Up, Down, Left, Right, Start, Select, B, A).
_BK2_PORT_ORDER = 'UDLRTSBA'
_BK2_PORT_BIT = {'U': BIT['U'], 'D': BIT['D'], 'L': BIT['L'], 'R': BIT['R'],
                 'T': BIT['T'], 'S': BIT['S'], 'B': BIT['B'], 'A': BIT['A']}


class Frame:
    __slots__ = ('reset', 'power', 'p1', 'p2', 'p1_str', 'p2_str')

    def __init__(self, reset, power, p1, p2, p1_str, p2_str):
        self.reset = reset
        self.power = power
        self.p1 = p1
        self.p2 = p2
        self.p1_str = p1_str
        self.p2_str = p2_str

    def __repr__(self):
        flags = ('r' if self.reset else '.') + ('P' if self.power else '.')
        return f'Frame({flags}, p1={self.p1_str}, p2={self.p2_str}, mask={self.p1:#04x})'


def _port_mask(s, order, table):
    m = 0
    for ch, c in zip(order, s):
        if c != '.' and c != ' ':
            m |= table[ch]
    return m


def read_header(bk2_path):
    """Parse `Header.txt` into a dict of str -> str."""
    with zipfile.ZipFile(bk2_path) as z:
        txt = z.read('Header.txt').decode('utf-8', 'replace')
    out = {}
    for line in txt.splitlines():
        if not line.strip():
            continue
        k, _, v = line.partition(' ')
        out[k] = v.strip()
    return out


def read_sync_settings(bk2_path):
    with zipfile.ZipFile(bk2_path) as z:
        names = z.namelist()
        if 'SyncSettings.json' not in names:
            return None
        return z.read('SyncSettings.json').decode('utf-8', 'replace')


def parse_bk2(bk2_path):
    """Return (header_dict, [Frame, ...]).

    Frames are 0-indexed exactly as they appear in `Input Log.txt` (frame 0 is the first
    data line, which in the ACE movie is the one carrying the reset flag).
    """
    with zipfile.ZipFile(bk2_path) as z:
        txt = z.read('Input Log.txt').decode('utf-8', 'replace')
    lines = txt.splitlines()
    keys = None
    frames = []
    for line in lines:
        if line.startswith('LogKey:'):
            keys = line[len('LogKey:'):].split('|')
            keys = [k for k in keys if k]
            continue
        if not line.startswith('|'):
            continue            # [Input], [/Input], blank lines
        f = line.split('|')[1:-1]
        if len(f) < 3:
            raise ValueError(f'bad input line: {line!r}')
        flags = f[0]
        reset = 'r' in flags
        power = 'P' in flags
        frames.append(Frame(reset, power,
                            _port_mask(f[1], _BK2_PORT_ORDER, _BK2_PORT_BIT),
                            _port_mask(f[2], _BK2_PORT_ORDER, _BK2_PORT_BIT),
                            f[1], f[2]))
    return read_header(bk2_path), frames


def summarize(bk2_path):
    hdr, frames = parse_bk2(bk2_path)
    lines = [f'file      {os.path.basename(bk2_path)}',
             f'frames    {len(frames)}',
             f'LogKey P1 order {_BK2_PORT_ORDER} (Up Down Left Right Start Select B A)']
    for k in ('MovieVersion', 'Core', 'Platform', 'GameName', 'MD5', 'PAL',
              'rerecordCount', 'Author', 'emuVersion'):
        if k in hdr:
            lines.append(f'{k:<10}{hdr[k]}')
    tr = [i for i, f in enumerate(frames) if f.reset or f.power]
    lines.append(f'reset/power frames {tr[:10]}')
    # Input run-length summary: how many frames have any button held.
    runs = []
    prev = None
    start = 0
    for i, f in enumerate(frames):
        cur = f.p1
        if cur != prev:
            if prev is not None:
                runs.append((start, i - 1, prev))
            prev, start = cur, i
    runs.append((start, len(frames) - 1, prev))
    lines.append(f'distinct input runs {len(runs)}')
    return '\n'.join(lines), hdr, frames


if __name__ == '__main__':
    import sys
    root = os.path.join(os.path.dirname(__file__), '..')
    p = sys.argv[1] if len(sys.argv) > 1 else os.path.join(root, 'SMB_GameEndGlitch_ACE_TAS.bk2')
    print(summarize(p)[0])
