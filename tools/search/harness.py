"""TAS replay harness: savestate handles, segment evaluation, objective metrics.

Frame convention (notes/30): FM2 frame i is fed to `step()` i, i.e. "frame i" is
played while the emulator is in the state produced by frames 0..i-1.  `state_at(n)`
is therefore "the state in which frame n is next" and `run(pads)` from `state_at(n)`
plays frames n .. n+len(pads)-1, leaving the emulator in `state_at(n+len(pads))`.

Objective (notes/30): first frame with OperMode=1, OperMode_Task=3,
GameEngineSubroutine=8 (1-1 player control starts) up to the first frame with
OperMode=2 (axe metatile touched).  HappyLee: 195 -> 17866, objective 17671.
"""
import itertools
import os
import sys

import cynes

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

from search import movie as _movie       # noqa: E402
from search import nes as _nes           # noqa: E402
from search.nes import Emu, RAM          # noqa: E402

ROOT = _nes.ROOT
ROM = _nes.ROM
FM2 = _nes.FM2

# baseline numbers (notes/30, re-derived by tests/search_baseline.py)
TAS_CONTROL_START = 195
TAS_AXE_FRAME = 17866
TAS_OBJECTIVE = TAS_AXE_FRAME - TAS_CONTROL_START     # 17671 == 4:54.032


def is_control_start(oper_mode, task, ges):
    return oper_mode == 1 and task == 3 and ges == 8


class TasHarness:
    """Replays the HappyLee TAS in cynes and caches savestates along the way."""

    def __init__(self, pads=None, rom=ROM, max_cache=512):
        self.pads = list(pads) if pads is not None else _movie.tas_pads()
        self.rom = rom
        self.emu = Emu(rom)
        self.max_cache = max_cache
        self._cache = {0: self.emu.save()}
        self._order = [0]
        self.steps = 0

    # -- savestates --------------------------------------------------------
    def _cache_put(self, frame, st):
        if frame in self._cache:
            self._cache[frame] = st
            return
        self._cache[frame] = st
        self._order.append(frame)
        while len(self._order) > self.max_cache:
            old = next((f for f in self._order if f != 0), None)
            if old is None:
                break
            self._order.remove(old)
            self._cache.pop(old, None)

    def state_at(self, frame):
        """Savestate in which movie frame `frame` is the next frame to play."""
        if frame in self._cache:
            return self._cache[frame]
        base = max(f for f in self._cache if f <= frame)
        self.emu.load(self._cache[base])
        for i in range(base, frame):
            self.emu.step(self.pads[i])
            self.steps += 1
        st = self.emu.save()
        self._cache_put(frame, st)
        return st

    def position_at(self, frame):
        """Load state_at(frame) and report the player position / game state then."""
        self.emu.load(self.state_at(frame))
        return self.snapshot()

    # -- observation -------------------------------------------------------
    def snapshot(self):
        n = self.emu.nes
        return dict(
            frame=n[RAM['FrameCounter']],
            world=n[RAM['WorldNumber']], level=n[RAM['LevelNumber']],
            area=n[RAM['AreaNumber']], oper_mode=n[RAM['OperMode']],
            task=n[RAM['OperMode_Task']], ges=n[RAM['GameEngineSubroutine']],
            itc=n[RAM['IntervalTimerControl']],
            pos=n[RAM['Player_PageLoc']] * 65536 + n[RAM['Player_X_Position']] * 256
            + n[RAM['Player_X_MoveForce']],
            x=n[RAM['Player_PageLoc']] * 256 + n[RAM['Player_X_Position']],
            sub=n[RAM['Player_X_MoveForce']],
            y=n[RAM['Player_Y_HighPos']] * 256 + n[RAM['Player_Y_Position']],
            yspeed=n[RAM['Player_Y_Speed']], xspeed=n[RAM['Player_X_Speed']],
            player_state=n[RAM['Player_State']],
        )

    # -- segment evaluation ------------------------------------------------
    def eval_segment(self, start, pads, objective):
        """Play `pads` from `state_at(start)` and return `objective`'s score."""
        self.emu.load(self.state_at(start))
        objective.reset()
        emu = self.emu
        st = 0
        for i, p in enumerate(pads):
            emu.step(p)
            st += 1
            r = objective.update(emu, i)
            if r is not None:
                return r
        self.steps += st
        return objective.finish(emu)

    def traj_segment(self, start, pads, probes):
        """Play `pads` from `state_at(start)`, returning per-frame probe tuples."""
        self.emu.load(self.state_at(start))
        out = []
        n = self.emu.nes
        for p in pads:
            self.emu.nes.controller = p
            self.emu.nes.step()
            out.append(tuple(n[a] for a in probes))
        return out


# ---------------------------------------------------------------------------
# objectives
# ---------------------------------------------------------------------------

class Objective:
    """Higher score is better (`sign` = +1) or lower is better (`sign` = -1)."""

    sign = 1
    name = 'objective'

    def reset(self):
        pass

    def update(self, emu, i):
        """Called after frame i of the segment; return a final score, or None."""
        return None

    def finish(self, emu):
        raise NotImplementedError

    def better(self, a, b):
        return a > b if self.sign > 0 else a < b


class MaxPosAt(Objective):
    """Player horizontal position (1/256 px) at the end of the segment. Higher = better."""

    name = 'max-pos-at-end'
    sign = 1

    def reset(self):
        self.value = None

    def finish(self, emu):
        n = emu.nes
        self.value = (n[RAM['Player_PageLoc']] * 65536 + n[RAM['Player_X_Position']] * 256
                      + n[RAM['Player_X_MoveForce']])
        return self.value


class FirstXReach(Objective):
    """First segment frame at which player x (whole pixels) reaches `target_x`. Lower = better.

    If the target is never reached, the score is a large sentinel minus the max x
    reached, so the objective still ranks partial progress.
    """

    name = 'first-x-reach'
    sign = -1

    def __init__(self, target_x):
        self.target_x = target_x
        self.reset()

    def reset(self):
        self.best = -1          # max x reached
        self.hit = None

    def update(self, emu, i):
        n = emu.nes
        x = n[RAM['Player_PageLoc']] * 256 + n[RAM['Player_X_Position']]
        if x > self.best:
            self.best = x
        if x >= self.target_x:
            self.hit = i
            return self.score(i)
        return None

    def score(self, hit):
        return hit

    def finish(self, emu):
        return self.score(10 ** 6 - self.best)

    def better(self, a, b):
        return a < b


class FirstPredicate(Objective):
    """First segment frame where `pred(emu)` holds.  Lower = better.

    Fallback when the predicate never holds (death, wrong route): a large sentinel
    minus the max x reached, so partial progress still ranks -- and, crucially, a
    short segment that dies can never be mistaken for a fast success.
    """

    name = 'first-predicate'
    sign = -1

    def __init__(self, pred, name=None):
        self.pred = pred
        if name:
            self.name = name
        self.reset()

    def reset(self):
        self.n = 0
        self.hit = None
        self.best = -1

    def update(self, emu, i):
        self.n = i + 1
        p = emu.pos()
        if p > self.best:
            self.best = p
        if self.pred(emu):
            self.hit = self.n
            return self.hit
        return None

    def finish(self, emu):
        if self.hit is not None:
            return self.hit
        return 10 ** 6 - emu.pos() // 256

    def better(self, a, b):
        return a < b


def pred_oper_mode2(emu):
    return emu.nes[RAM['OperMode']] == 2


def pred_ges(ges, area=None):
    def p(emu):
        n = emu.nes
        if n[RAM['GameEngineSubroutine']] != ges:
            return False
        if area is not None and n[RAM['AreaNumber']] != area:
            return False
        return True
    return p


# ---------------------------------------------------------------------------
# full-movie objective (the gate metric)
# ---------------------------------------------------------------------------

def movie_objective(pads, rom=ROM, stop_at_axe=True, want_ram=False):
    """Replay `pads` from power-on; return dict with control-start / axe frames.

    Returns {'control_start': int|None, 'axe': int|None, 'objective': int|None,
             'ram': bytes (final 2 KiB) if want_ram}
    """
    emu = Emu(rom)
    n = emu.nes
    start = axe = None
    O = RAM
    for i, p in enumerate(pads):
        emu.step(p)
        if start is None:
            if n[O['OperMode']] == 1 and n[O['OperMode_Task']] == 3 and n[O['GameEngineSubroutine']] == 8:
                start = i
            continue
        if n[O['OperMode']] == 2:
            axe = i
            if stop_at_axe:
                break
    res = dict(control_start=start, axe=axe,
               objective=None if (start is None or axe is None) else axe - start,
               frames=len(pads))
    if want_ram:
        res['ram'] = emu.ram()
    return res


def dump_ram(pads, rom=ROM, path=None):
    """Replay `pads` and dump 2 KiB RAM after every frame (concatenated)."""
    emu = Emu(rom)
    chunks = []
    for p in pads:
        emu.step(p)
        chunks.append(emu.ram())
    data = b''.join(chunks)
    if path:
        with open(path, 'wb') as f:
            f.write(data)
    return data
