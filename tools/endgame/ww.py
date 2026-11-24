"""Worker side of the 8-4 endgame searches (`bfs.py`, `search84.py`, ...).

Each worker loads the cached frame-boundary savestates of a window
(`common.window`, created once by the parent) and executes tasks expressed as
*pad prefixes played from a cached frame*, which keeps the IPC payload tiny.

Frame convention: `state_at(f)` = the state in which movie frame `f` is played
(see `tools/endgame/common.py`).
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from endgame import common as C            # noqa: E402
from search.nes import Emu, RAM_OFF        # noqa: E402

PADS = None
EMU = None
CP = {}
OPER = RAM_OFF + C.OPER_MODE            # OperMode   $0770
GES = RAM_OFF + 0x000E                  # GameEngineSubroutine
PAGE = RAM_OFF + C.PROBE['page']        # Player_PageLoc        $006D
XPOS = RAM_OFF + C.PROBE['x']           # Player_X_Position     $0086
XMOVE = RAM_OFF + C.PROBE['xsub']       # SprObject_X_MoveForce $0400
YSPD = RAM_OFF + C.PROBE['yspeed']      # Player_Y_Speed        $009F
YPOS = RAM_OFF + C.PROBE['y']           # Player_Y_Position     $00CE
YHIGH = RAM_OFF + C.PROBE['yhigh']      # Player_Y_HighPos      $00B5
XSPD = RAM_OFF + C.PROBE['xspeed']      # Player_X_Speed        $0057
PSTATE = RAM_OFF + C.PROBE['state']     # Player_State          $001D
SIZEFLAG = RAM_OFF + 0x0754             # PlayerSize            $0754
SCROLLLOCK = RAM_OFF + 0x0723           # ScrollLock            $0723

KEYS = {'full': C.full_key, 'masked': C.masked_key}


def init(lo, hi, path=None):
    """Load the cached states of frames [lo, hi] (created by `common.window`)."""
    global PADS, EMU
    PADS = C.pads()
    EMU = Emu()
    CP.clear()
    CP.update(C.window(lo, hi, path))
    return len(CP)


def goal(st):
    """The RTA end: `OperMode == 2` and `WorldNumber == 7` (notes/46, 47)."""
    return int(st[OPER]) == 2 and int(st[WORLD]) == 7


def x24(st):
    return (int(st[PAGE]) << 16) | (int(st[XPOS]) << 8) | int(st[XMOVE])


def yabs(st):
    return (int(st[YHIGH]) << 8) | int(st[YPOS])


def _play(frame0, prefix):
    emu = EMU
    emu.load(CP[frame0])
    for p in prefix:
        emu.step(p)
    return emu


def expand(task):
    """task = (frame0, prefix, pads, key) -> [(key, pad, x24, oper, pstate)]."""
    frame0, prefix, pads_, key = task
    emu = _play(frame0, prefix)
    base = emu.save()
    kf = KEYS[key]
    out = []
    for a in pads_:
        emu.load(base)
        emu.step(a)
        st = emu.save()
        # the 4th field is goal-normalised: 2 only for a real (world-7) axe end
        out.append((kf(st), a, x24(st), 2 if goal(st) else 0, int(st[PSTATE])))
    return out


def expand_leaf(task):
    """task = (frame0, prefixes, pads, key) -> (n, n_goal, best_x24, prefix, x24max).

    Terminal-depth variant: successors are counted only (deduplicated inside the
    shard, which is sound because every distinct successor has a representative
    in this shard).  Stops early on the first goal state.
    """
    frame0, prefixes, pads_, key = task
    kf = KEYS[key]
    emu = EMU
    seen = set()
    ngoal = 0
    best, bestp, xmax = -1, None, -1
    for prefix in prefixes:
        _play(frame0, prefix)
        base = emu.save()
        for a in pads_:
            emu.load(base)
            emu.step(a)
            st = emu.save()
            u = x24(st)
            if u > xmax:
                xmax = u
            if goal(st):
                ngoal += 1
                return (len(seen), ngoal, u, bytes(prefix) + bytes([a]), xmax)
            seen.add(kf(st))
            if u > best:
                best, bestp = u, bytes(prefix) + bytes([a])
    return (len(seen), ngoal, best, bestp, xmax)


def rollout(task):
    """task = (frame0, prefix, tail, horizon, key) -> summary of prefix+tail.

    Plays `prefix`, then `tail` (a pad list) up to `horizon` frames or until the
    goal, and reports the first goal offset (1-based, from frame0) plus the
    x24/y/oper trajectory.  Used to score perturbations by rolling out the TAS
    continuation.
    """
    frame0, prefix, tail, horizon, key = task
    emu = _play(frame0, b'')
    goal = -1
    n = 0
    xs, ys, ops = [], [], []
    for p in list(prefix) + list(tail)[:horizon]:
        emu.step(p)
        n += 1
        st = emu.save()
        xs.append(x24(st))
        ys.append(yabs(st))
        done = goal(st)
        oper = 2 if done else int(st[OPER])
        ops.append(oper)
        if done and goal < 0:
            goal = n
            break
    st = emu.save()
    return dict(goal=goal, n=n, x24=xs[-1] if xs else -1, x24max=max(xs) if xs else -1,
                y=ys[-1] if ys else -1, oper=ops[-1] if ops else -1,
                yspd=int(st[YSPD]), xspeed=int(st[XSPD]), state=int(st[PSTATE]),
                size=int(st[SIZEFLAG]), scrolllock=int(st[SCROLLLOCK]),
                ges=int(st[GES]), ymin=min(ys) if ys else -1)
