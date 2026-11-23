"""FM2 parsing + cynes replay helpers."""
import cynes

# FM2 per-port field order is RLDUTSBA (FCEUX docs)
_FM2 = 'RLDUTSBA'
_BIT = {'R': cynes.NES_INPUT_RIGHT, 'L': cynes.NES_INPUT_LEFT, 'D': cynes.NES_INPUT_DOWN,
        'U': cynes.NES_INPUT_UP, 'T': cynes.NES_INPUT_START, 'S': cynes.NES_INPUT_SELECT,
        'B': cynes.NES_INPUT_B, 'A': cynes.NES_INPUT_A}


def parse_fm2(path):
    """Return list of (command, p1_mask) per frame."""
    out = []
    for line in open(path):
        if not line.startswith('|'):
            continue
        f = line.rstrip('\n').split('|')
        cmd = int(f[1] or 0)
        m = 0
        for ch, c in zip(_FM2, f[2]):
            if c != '.' and c != ' ':
                m |= _BIT[ch]
        out.append((cmd, m))
    return out


def mask_str(m):
    return ''.join(ch if m & _BIT[ch] else '.' for ch in _FM2)
