"""cynes wrapper used as the search engine (inner loop).

Key measured facts (Windows, Python 3.12, cynes 0.1.2):

* `NES.step()` costs ~2.3 ms (~440 fps) in-process on this box; savestate
  `save()` 1 us, `load()` 2 us, full-RAM slice ~1 us.
* The savestate is a 13574-byte `numpy.uint8` array; the 2 KiB RAM
  ($0000-$07FF) is a contiguous block at offset `RAM_OFF` = 11234 (verified by
  matching `[nes[a] for a in range(0x800)]` against every 2048-byte window).
  So RAM can be hashed / snapshotted at C speed.
* `boot()` (power on, force savestate byte 24 = 0, step 1, reset) is
  deterministic: identical savestates after identical input streams, in the
  same process and across processes.  See notes/30.
"""
import hashlib
import os
import sys

import cynes

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
ROM = os.path.join(ROOT, 'super-mario.nes')
FM2 = os.path.join(ROOT, 'happylee_4m54_032_official.fm2')

RAM_OFF = 11234          # offset of RAM $0000 in the cynes savestate
RAM_LEN = 0x800
STATE_LEN = 13574

# controller bits (cynes mask == game bit order, see tools/fm2.py)
R, L, D, U = 0x01, 0x02, 0x04, 0x08
START, SELECT, B, A = 0x10, 0x20, 0x40, 0x80

# Useful input alphabet for search: no Select/Start (pause) by default.
ALPHABET_BASIC = [0, R, L, A, B, R | A, R | B, R | A | B, L | A, L | B]
ALPHABET_SMALL = [0, R, A, B, R | A, R | B, R | A | B]

# ---------------------------------------------------------------------------
# RAM symbols (addresses from decompiled.html / .cache/smb.asm, `NesMario` names)
RAM = dict(
    FrameCounter=0x0009,
    GameEngineSubroutine=0x000E,
    Player_State=0x001D,
    Player_MovingDir=0x0045,
    Player_X_Speed=0x0057,
    Player_PageLoc=0x006D,
    Player_X_Position=0x0086,
    Player_Y_Speed=0x009F,
    Player_Y_HighPos=0x00B5,
    Player_Y_Position=0x00CE,
    Player_Rel_XPos=0x03AD,
    Player_Y_MoveForce=0x0433,
    Player_X_MoveForce=0x0705,
    PlayerChangeSizeFlag=0x070B,
    ScreenRight_X_Pos=0x071D,
    ScrollLock=0x0723,
    ScreenRoutineTask=0x073C,
    TimerControl=0x0747,
    JoypadBitMask=0x074A,
    AreaType=0x074E,
    AreaPointer=0x0750,
    NumberOfLives=0x075A,
    LevelNumber=0x075C,
    WorldNumber=0x075F,
    AreaNumber=0x0760,
    OperMode=0x0770,
    OperMode_Task=0x0772,
    DisableScreenFlag=0x0774,
    GamePauseStatus=0x0776,
    IntervalTimerControl=0x077F,
    ScrollIntervalTimer=0x0795,
    EnemyIntervalTimer=0x0796,
    ScreenTimer=0x07A0,
    WorldEndTimer=0x07A1,
    ChangeAreaTimer=0x06DE,
    Player_X_Scroll=0x06FF,
)
_g = globals()
for _k, _v in RAM.items():
    _g[_k] = _v


def boot(rom=ROM):
    """Deterministic power-on: power, force savestate byte 24 = 0, step 1, reset.

    Sync recipe verified in notes/30: FM2 frame i is fed to `step()` i.
    """
    nes = cynes.NES(rom)
    st = nes.save()
    st[24] = 0
    nes.load(st)
    nes.step(1)
    nes.reset()
    return nes


class Emu:
    """A cynes instance with fast state handling.

    States are `numpy.uint8` savestates (13574 B).  `key()` hashes the 2 KiB RAM
    block, which is the game state (PPU/APU internals are frame-synchronous here:
    `step` always returns at PPU dot (241,1), so RAM determines the next RAM).
    """

    __slots__ = ('nes',)

    def __init__(self, rom=ROM):
        self.nes = boot(rom)

    # -- state -------------------------------------------------------------
    def save(self):
        return self.nes.save()

    def load(self, st):
        self.nes.load(st)

    @property
    def state_len(self):
        return STATE_LEN

    def ram(self, st=None):
        """2 KiB RAM as bytes."""
        s = self.nes.save() if st is None else st
        return s[RAM_OFF:RAM_OFF + RAM_LEN].tobytes()

    def key(self, st=None):
        """State key: blake2b of the 2 KiB RAM block (8 bytes)."""
        s = self.nes.save() if st is None else st
        return hashlib.blake2b(s[RAM_OFF:RAM_OFF + RAM_LEN].tobytes(), digest_size=8).digest()

    def key_full(self, st=None):
        """Exact key: blake2b of the whole savestate (PPU/APU phase included)."""
        s = self.nes.save() if st is None else st
        return hashlib.blake2b(s.tobytes(), digest_size=8).digest()

    # -- stepping ----------------------------------------------------------
    def step(self, pad=0):
        self.nes.controller = pad
        self.nes.step()

    def run(self, pads):
        ctl = self.nes.controller
        try:
            for p in pads:
                self.nes.controller = p
                self.nes.step()
        finally:
            self.nes.controller = ctl

    # -- RAM access --------------------------------------------------------
    def r(self, addr):
        return self.nes[addr]

    def pos(self):
        """Player horizontal position in 1/256 pixel units (page,x,subpixel)."""
        n = self.nes
        return n[Player_PageLoc] * 65536 + n[Player_X_Position] * 256 + n[Player_X_MoveForce]

    def ypos(self):
        n = self.nes
        return n[Player_Y_HighPos] * 256 + n[Player_Y_Position]

    def probe(self, addrs):
        n = self.nes
        return bytes([n[a] for a in addrs])
