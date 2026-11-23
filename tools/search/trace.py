"""Per-frame instrumented trace of game-state variables (cynes).

`trace(pads)` replays a controller-1 byte stream from power-on and records a fixed
set of RAM variables every frame.  Used by `slack.py` (frame-rule analysis) and the
search tools (segment metrics, milestones).

CLI:
    python tools/search/trace.py [movie.fm2|pads.bin] [--csv PATH]
"""
import os
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

from search import movie as _movie       # noqa: E402
from search import nes as _nes           # noqa: E402
from search.nes import Emu, RAM          # noqa: E402

# (name, RAM address) recorded every frame, in column order.
PROBES = [
    ('f', RAM['FrameCounter']),
    ('world', RAM['WorldNumber']),
    ('level', RAM['LevelNumber']),
    ('area', RAM['AreaNumber']),
    ('oper', RAM['OperMode']),
    ('task', RAM['OperMode_Task']),
    ('ges', RAM['GameEngineSubroutine']),
    ('itc', RAM['IntervalTimerControl']),
    ('screen_t', RAM['ScreenTimer']),
    ('world_end_t', RAM['WorldEndTimer']),
    ('chg_area_t', RAM['ChangeAreaTimer']),
    ('gt0', 0x07F8),            # GameTimerDisplay, BCD (hundreds)
    ('gt1', 0x07F9),            # GameTimerDisplay+1, BCD (tens)
    ('gt2', 0x07FA),            # GameTimerDisplay+2, BCD (ones)
    ('gtctrl', 0x0787),         # GameTimerCtrlTimer ($18 reset -> timer ticks every 24 frames)
    ('sftask', 0x0746),         # StarFlagTaskControl (level-end task machine)
    ('timer_ctrl', 0x0747),     # TimerControl (nonzero freezes all timers)
    ('pl_page', RAM['Player_PageLoc']),
    ('pl_x', RAM['Player_X_Position']),
    ('pl_sub', RAM['Player_X_MoveForce']),
    ('pl_yhi', RAM['Player_Y_HighPos']),
    ('pl_y', RAM['Player_Y_Position']),
    ('pl_xspd', RAM['Player_X_Speed']),
    ('pl_yspd', RAM['Player_Y_Speed']),
    ('pl_state', RAM['Player_State']),
    ('disable_screen', RAM['DisableScreenFlag']),
    ('scroll_lock', RAM['ScrollLock']),
    ('screen_right', RAM['ScreenRight_X_Pos']),
    ('area_type', RAM['AreaType']),
    ('area_ptr', RAM['AreaPointer']),
    ('screen_task', RAM['ScreenRoutineTask']),
    ('lives', RAM['NumberOfLives']),
]
NAMES = [n for n, _ in PROBES]
ADDRS = [a for _, a in PROBES]
COL = {n: i for i, n in enumerate(NAMES)}


def trace(pads, rom=_nes.ROM):
    """Return an (nframes, len(PROBES)) uint8 array of RAM probes per frame."""
    emu = Emu(rom)
    n = emu.nes
    out = np.empty((len(pads), len(ADDRS)), dtype=np.uint8)
    get = n.__getitem__
    addrs = ADDRS
    for i, p in enumerate(pads):
        n.controller = p
        n.step()
        out[i] = [get(a) for a in addrs]
    return out


def tr(tr_, name):
    return tr_[:, COL[name]]


def pos(tr_):
    """Player horizontal position in 1/256 px."""
    return (tr(tr_, 'pl_page').astype(np.int64) * 65536
            + tr(tr_, 'pl_x').astype(np.int64) * 256 + tr(tr_, 'pl_sub'))


def area_events(tr_):
    """Frames where (world, level, area) changed; returns [(frame, w, l, a), ...]."""
    key = (tr(tr_, 'world').astype(np.int32) * 65536
           + tr(tr_, 'level').astype(np.int32) * 256 + tr(tr_, 'area').astype(np.int32))
    delta = np.nonzero(key[1:] != key[:-1])[0] + 1
    return [(int(i), int(tr_[i, COL['world']]), int(tr_[i, COL['level']]), int(tr_[i, COL['area']]))
            for i in delta]


def interval_expiries(tr_):
    """Frames on which the 21-frame interval timer expired (IntervalTimerControl wrapped 0 -> 20).

    $077F is decremented in the NMI; when it goes below 0 it is reset to $14 and the
    interval timers ($0795-$07A3, incl. ScreenTimer/WorldEndTimer) decrement.  So the
    expiry frames are exactly the wrap frames.
    """
    itc = tr(tr_, 'itc').astype(np.int16)
    return np.nonzero((itc[1:] > itc[:-1]) | ((itc[:-1] <= 1) & (itc[1:] >= 19)))[0] + 1


def ges_events(tr_, ges=None):
    """Frames where GameEngineSubroutine changed (optionally into a specific value)."""
    g = tr(tr_, 'ges')
    d = np.nonzero(g[1:] != g[:-1])[0] + 1
    if ges is not None:
        d = [i for i in d if g[i] == ges]
    return [int(i) for i in d]


def first_ges(tr_, ges, start=0):
    g = tr(tr_, 'ges')
    idx = np.nonzero(g[start:] == ges)[0]
    return None if len(idx) == 0 else int(idx[0] + start)


def first_pos_reach(tr_, target_pos, start=0):
    p = pos(tr_)
    idx = np.nonzero(p[start:] >= target_pos)[0]
    return None if len(idx) == 0 else int(idx[0] + start)


def world_end_set(tr_):
    """Frames where WorldEndTimer went from 0 to nonzero (the world-end countdown starts)."""
    w = tr(tr_, 'world_end_t')
    d = np.nonzero((w[:-1] == 0) & (w[1:] != 0))[0] + 1
    return [int(i) for i in d]


def summarize(tr_):
    """Human-readable milestones (mirrors tools/replay.py, plus timer columns)."""
    lines = []
    key = [(tr_[i, COL['world']], tr_[i, COL['level']], tr_[i, COL['area']],
            tr_[i, COL['oper']], tr_[i, COL['task']], tr_[i, COL['ges']]) for i in range(len(tr_))]
    prev = None
    for i, k in enumerate(key):
        if k != prev:
            lines.append('%6d W%d-%d area%d OperMode%d Task%d GES%d ITC%2d WT%2d ST%2d X%d'
                         % (i, k[0] + 1, k[1] + 1, k[2], k[3], k[4], k[5],
                            int(tr_[i, COL['itc']]), int(tr_[i, COL['world_end_t']]),
                            int(tr_[i, COL['screen_t']]),
                            int(tr_[i, COL['pl_page']]) * 256 + int(tr_[i, COL['pl_x']])))
            prev = k
    return lines


def load_pads(path):
    if path.endswith('.fm2'):
        return _movie.tas_pads(path)
    return _movie.read_pads(path)


def main(argv):
    path = argv[1] if len(argv) > 1 and not argv[1].startswith('--') else _nes.FM2
    pads = load_pads(path)
    t = trace(pads)
    if '--csv' in argv:
        out = argv[argv.index('--csv') + 1]
        np.savetxt(out, t, fmt='%d', delimiter=',', header=','.join(NAMES), comments='')
        print('wrote', out)
    for line in summarize(t):
        print(line)
    # objective
    oper = tr(t, 'oper')
    g = tr(t, 'ges')
    task = tr(t, 'task')
    start = axe = None
    for i in range(len(t)):
        if start is None and oper[i] == 1 and task[i] == 3 and g[i] == 8:
            start = i
        if start is not None and oper[i] == 2:
            axe = i
            break
    print('control start', start, 'axe', axe, 'objective', None if axe is None else axe - start)


if __name__ == '__main__':
    main(sys.argv)
