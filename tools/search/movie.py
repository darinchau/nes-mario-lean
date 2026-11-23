"""FM2 movie and PADS byte-stream I/O.

Formats
-------
FM2 (FCEUX movie v3): plain-text header lines (`key value`) followed by one line
per frame: `|<command>|<p1>|<p2>||`.  Per-port field order is `RLDUTSBA`
(see tools/fm2.py).  Command 1 on the first frame = power/reset, 0 otherwise.
The original HappyLee movie uses CRLF line endings; we preserve the exact header
lines of the source movie and re-emit CRLF.

PADS: raw 1 byte/frame controller-1 bitmask in game order
      R=0x01,L=0x02,D=0x04,U=0x08,Start=0x10,Select=0x20,B=0x40,A=0x80
      (this is the format `nesmario replay ROM PADS OUT` consumes).
"""
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))  # tools/
from fm2 import parse_fm2, mask_str, _FM2, _BIT  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(_HERE))
FM2 = os.path.join(ROOT, 'happylee_4m54_032_official.fm2')


class Movie:
    """An FM2 movie: verbatim header lines + (command, p1, p2) per frame."""

    def __init__(self, header, frames):
        self.header = list(header)      # header lines including newline chars
        self.frames = list(frames)      # list of (cmd, p1, p2)

    # -- reading -----------------------------------------------------------
    @classmethod
    def load(cls, path=FM2):
        header, frames = [], []
        with open(path, 'r', newline='') as f:
            for line in f:
                if line.startswith('|'):
                    p = line.rstrip('\r\n').split('|')
                    cmd = int(p[1] or 0)
                    p1 = _parse_port(p[2]) if len(p) > 2 else 0
                    p2 = _parse_port(p[3]) if len(p) > 3 else 0
                    frames.append((cmd, p1, p2))
                elif frames:
                    # trailing non-frame text (none in the HappyLee movie) - keep
                    header.append(line)
                else:
                    header.append(line)
        return cls(header, frames)

    # -- accessors ---------------------------------------------------------
    @property
    def pads(self):
        return [p1 for _, p1, _ in self.frames]

    def __len__(self):
        return len(self.frames)

    def spliced(self, start, new_pads):
        """Copy with frames [start, start+len(new_pads)) replaced by new_pads."""
        frames = list(self.frames)
        for i, p in enumerate(new_pads):
            cmd = frames[start + i][0] if start + i < len(frames) else 0
            frames[start + i] = (cmd, p, frames[start + i][2] if start + i < len(frames) else 0)
        return Movie(self.header, frames)

    # -- writing -----------------------------------------------------------
    def check_rom(self):
        """Return True if the header's romFilename names the local ROM's game."""
        for line in self.header:
            if line.startswith('romFilename'):
                return 'Super Mario Bros' in line
        return False

    def write(self, path):
        os.makedirs(os.path.dirname(os.path.abspath(path)) or '.', exist_ok=True)
        with open(path, 'w', newline='') as f:
            for line in self.header:
                f.write(line if line.endswith('\n') else line + '\r\n')
            for cmd, p1, p2 in self.frames:
                f.write('|%d|%s|%s||\r\n' % (cmd, mask_str(p1), mask_str(p2)))
        return path

    def write_pads(self, path):
        os.makedirs(os.path.dirname(os.path.abspath(path)) or '.', exist_ok=True)
        with open(path, 'wb') as f:
            f.write(bytes(p1 for _, p1, _ in self.frames))
        return path


def _parse_port(s):
    m = 0
    for ch, c in zip(_FM2, s):
        if c not in ('.', ' '):
            m |= _BIT[ch]
    return m


def read_pads(path):
    with open(path, 'rb') as f:
        return list(f.read())


def write_pads(path, pads):
    os.makedirs(os.path.dirname(os.path.abspath(path)) or '.', exist_ok=True)
    with open(path, 'wb') as f:
        f.write(bytes(pads))
    return path


def tas_pads(path=FM2):
    """HappyLee TAS controller-1 bitmask per frame."""
    return [m for _, m in parse_fm2(path)]
