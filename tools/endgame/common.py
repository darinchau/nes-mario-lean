"""Shared plumbing for the 8-4 endgame analysis (task B1).

Frame convention (notes/30, notes/31): FM2 frame `i` is the pad byte played while
the emulator is in `state_at(i)`; after `step()` the emulator is in `state_at(i+1)`.
A RAM dump at "frame i" is read *after* frames 0..i-1 have been played, i.e. it is
the state in which frame i is about to be played.  `OperMode == 2` is first visible
in the dump of frame 17866 -> the axe frame is 17866 (notes/46).

Everything here reads the TAS input stream and cynes states; nothing writes to the
repository outside `.cache/`.
"""
import hashlib
import os
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.dirname(_HERE))

from search import nes as N          # noqa: E402
from search.nes import Emu, RAM      # noqa: E402
from search import movie as _movie   # noqa: E402

CACHE = os.path.join(ROOT, '.cache')
os.makedirs(CACHE, exist_ok=True)

ROM = N.ROM
FM2 = N.FM2
AXE_FRAME = 17866          # first frame with OperMode == 2 (notes/35, notes/46)
CONTROL_FRAME = 195
OBJECTIVE = AXE_FRAME - CONTROL_FRAME       # 17671

# 8-4 segment boundaries from the milestone table of notes/35 section 4.1
CTRL_15222, CTRL_15916, CTRL_16353, CTRL_16718, CTRL_17588 = 15222, 15916, 16353, 16718, 17588

OPER_MODE = 0x0770
# bytes that describe the player's motion/collision, for traces and potentials
PROBE = dict(
    oper=0x0770, task=0x0772, ges=0x000E, itc=0x077F,
    page=0x006D, x=0x0086, xsub=0x0400, xspeed=0x0057, xspdabs=0x0700,
    yhigh=0x00B5, y=0x00CE, yspeed=0x009F, ysub=0x0433, xsubv=0x0705,
    state=0x001D, movingdir=0x0045, facing=0x0033, crouch=0x0714,
    sizeflag=0x0754, scrolllock=0x0723, relx=0x03AD,
    screenright=0x071D, lives=0x075A, world=0x075F, level=0x075C, area=0x0760,
    changeareatimer=0x06DE, scrollint=0x0795, collide=0x0490,
    enemy0state=0x000F, blocksize=0x0753,
)


def pads():
    """The TAS input stream, 17868 bytes (one pad byte per frame)."""
    return list(_movie.tas_pads())


def replay_to(frame, pads_=None, emu=None):
    """Boot cynes and play the TAS up to (not including) movie frame `frame`.

    Returns (emu, state) with `state` = `state_at(frame)` (a copy).
    """
    ps = pads_ if pads_ is not None else pads()
    emu = emu or Emu()
    for i in range(frame):
        emu.step(ps[i])
    return emu, emu.save()


def states_near_end(ns, pads_=None):
    """`{N: savestate}` for the state at frame `AXE_FRAME - N`, for N in `ns`."""
    ps = pads_ if pads_ is not None else pads()
    want = sorted(set(ns))
    emu = Emu()
    out = {}
    for i in range(max(want) and max(want)):
        emu.step(ps[i])
        n = AXE_FRAME - (i + 1)
        if n in want:
            out[n] = emu.save()
    return out


def is_axe(st):
    """Goal predicate on a cynes savestate: OperMode == 2 (only $DE15 writes it)."""
    return int(st[N.RAM_OFF + OPER_MODE]) == 2


def is_axe_end(st):
    """The RTA end (notes/46, 47): `OperMode == 2` **and** `WorldNumber ($075F) == 7`.

    `OperMode = 2` alone is not sufficient; the axe sets it while the world number is 7.
    """
    return (int(st[N.RAM_OFF + OPER_MODE]) == 2
            and int(st[N.RAM_OFF + 0x075F]) == 7)


def ram_of(st):
    return st[N.RAM_OFF:N.RAM_OFF + N.RAM_LEN]


def full_key(st):
    """Sound dedupe key: blake2b of the *whole* 13574-byte cynes savestate.

    The savestate is by definition a complete emulator state (cynes restores it
    with `load()`), so identical keys ⇒ identical futures.  Unlike `Emu.key()`
    (2 KiB of RAM only) this does not assume RAM determines the next frame.
    """
    return hashlib.blake2b(st.tobytes(), digest_size=16).digest()


# Pad-echo bytes: rewritten by `ReadJoypads` ($8E5C) from the controller ports
# every frame, *before* any gameplay code reads them (the NMI at $80E7 calls it
# right after the PPU/APU housekeeping), and nothing else in the state is derived
# from them (`A_B_Buttons` $000A is recomputed at $B104-$B117 from the fresh
# value; `PreviousA_B_Buttons` $000D is history and is *not* masked).
ECHO = (0x06FC, 0x06FD)             # SavedJoypad1Bits/2Bits: write-before-read, dead
EDGE = 0x074A                       # JoypadBitMask (x=1 -> $074B)
EDGE_KEEP = 0x30                    # Start_Button|Select_Button: live edge state
# Button-history bytes.  $000A/$000B/$000C are recomputed from the *fresh* `$06FC`
# by `$B107-$B117` (PlayerCtrlRoutine) before anything reads them, so they are a
# second copy of the pad we already mask.  `$000D`/`$000E` (`PreviousA_B_Buttons`,
# `PreviousUp_Down`, `PreviousLeft_Right`) are written from that same fresh copy at
# `SaveAB $AF69` and then overwritten *before* the next frame's `SaveAB`, so they are
# dead too -- but they are live *within* the frame that follows, which is why
# `masked_key_hist` is experimental: keycheck 4-frame fuzz passes, no proof yet.
AB, UD, LR, PREV = 0x000A, 0x000B, 0x000C, 0x000D
HIST = (AB, UD, LR)
DIRS = (UD, LR)                     # directional copies only; `$000A` kept (live early)
_ECHO_OFF = [N.RAM_OFF + a for a in ECHO]
_EDGE_OFF = [N.RAM_OFF + EDGE, N.RAM_OFF + EDGE + 1]
_HIST_OFF = [N.RAM_OFF + a for a in HIST]
_DIR_OFF = [N.RAM_OFF + a for a in DIRS]
# Bytes that *drift* while the game is paused: a paused frame runs the NMI (APU
# frame counter, PPU scroll/tile cache, status timers) but not the game loop.
# Measured as the union, over all 32 window states, of the savestate offsets that
# differ between 1 and 8 frames of held pause (`.cache/endgame/drift3.py`,
# notes/60): **37 bytes** of a 13 574-byte state, 18 of them in RAM
# ($0000, $00F1, $00FA, $01F7-$01F8, $06FC, $074A, $0777, $07A7-$07AD, $07B2,
# $07BB, $07C6) and 19 emulator-internal (PPU/APU/CPU).  Per state at most 35 of
# the 37 differ, so the drift set is stable across the room.
# Dropping them is the `pause` experiment: a frozen copy of a state then dedupes
# with the state, and `bfs2 --drop-frozen` can skip pause-only successors.
DRIFT = (5, 6, 19, 20, 46, 148, 152, 153, 160, 161, 162, 163, 165, 166, 167,
         184, 185, 188, 11234, 11475, 11484, 11737, 11738, 13022, 13100, 13145,
         13193, 13194, 13195, 13196, 13197, 13198, 13199, 13204, 13213, 13224,
         13570)
_DRIFT_OFF = list(DRIFT)


def _make_strip(offsets):
    """Return f(bytes) -> the same bytes with ``offsets`` deleted (C-speed slices)."""
    chunks = []
    for o in sorted(offsets):
        if chunks and o == chunks[-1][1]:
            chunks[-1] = (chunks[-1][0], o + 1)
        else:
            chunks.append((o, o + 1))
    spans = []
    prev = 0
    for lo, hi in chunks:
        spans.append((prev, lo))
        prev = hi
    spans.append((prev, None))

    def strip(b):
        out = bytearray()
        for lo, hi in spans:
            out += b[lo:hi] if hi is not None else b[lo:]
        return bytes(out)
    return strip


_strip_drift = _make_strip(DRIFT)


def frozen_copy(parent, child):
    """True iff ``child`` is ``parent`` plus paused-frame drift only.

    Used by ``bfs2 --drop-frozen``: a pad that does nothing but pause produces a
    state whose every non-drift byte equals its parent's, so any continuation from
    it is available from the parent one or more frames earlier and it can never be
    needed for a ``<= M``-frame claim.  Soundness rests on the drift bytes being
    unreadable by gameplay code (keycheck tests exactly those 37 bytes).
    """
    a = _tb(parent)
    b = _tb(child)
    return len(a) == len(b) and _strip_drift(a) == _strip_drift(b)


def _tb(st):
    """Raw savestate bytes, for numpy arrays *and* bytearray/bytes inputs."""
    return st.tobytes() if hasattr(st, 'tobytes') else bytes(st)


def _digest(b):
    return hashlib.blake2b(b, digest_size=16).digest()


def _mask(st, edge_keep=EDGE_KEEP, hist=False, dirs=False, drift=False):
    ba = bytearray(_tb(st))
    for o in _ECHO_OFF:
        ba[o] = 0
    for o in _EDGE_OFF:
        ba[o] &= edge_keep
    if hist or dirs:
        for o in (_HIST_OFF if hist else _DIR_OFF):
            ba[o] = 0
    if drift:
        for o in _DRIFT_OFF:
            ba[o] = 0
    return bytes(ba)


def _cached(name, st, mk):
    b = _tb(st)
    last = _cached.last.get(name)
    if last is None or last[0] != b:
        last = (b, _digest(mk(b)))
        _cached.last[name] = last
    return last[1]


_cached.last = {}


def masked_key(st):
    """Dedupe key: drop the dead pad echo, keep only the live Start/Select bits.

    `$074A/$074B` is read at exactly one instruction, `$8E81 and #%00110000`,
    *before* it is conditionally rewritten at `$8E8E`, i.e. it holds the previous
    frame's Start/Select buttons for edge detection.  Only bits 4-5 can be seen,
    so the key keeps exactly those two bits and drops the (unobservable) dpad/A/B
    bits of the old pad.  Zeroing `$074A` entirely (the pre-notes/57 mask)
    merges states that pause differently.
    """
    return _cached('pad2', st, lambda b: _mask(b))


def masked_key_hist(st):
    """`masked_key` plus the derived button bytes `$000A-$000C` (EXPERIMENTAL).

    Measured sound on `keycheck --mode fuzz --k 4` (60/60 pairs, three bytes
    perturbed at random) and justified by `$B107-$B117` recomputing them from the
    fresh pad; not proved, because a player state that skips the recompute would
    let the stale copy through.
    """
    return _cached('hist', st, lambda b: _mask(b, hist=True))


def masked_key_pause(st):
    """EXPERIMENTAL: `masked_key_dir` plus the 18 NMI-drift bytes of a pause span.

    A paused frame runs the NMI but not the game loop, so it produces the parent
    state plus drift in `DRIFT` only (measured: 18 bytes, none of the PROBE
    registers; `notes/60`).  Dropping those bytes makes the frozen copy of a state
    dedupe with the state itself, which removes the 192 Start/Select pads from the
    *frontier* without shrinking the alphabet -- i.e. it is the 256-pad version of
    the `--alphabet 64` screen.  Not proved: the argument needs that no later
    gameplay path reads one of those bytes, which is what `keycheck` tests.
    """
    return _cached('pause', st, lambda b: _mask(b, dirs=True, drift=True))


def masked_key_legacy(st):
    """Pre-notes/57 mask (zeroes `$074A/$074B` too): **unsound**; A/B only."""
    return _cached('legacy', st, lambda b: _mask(b, edge_keep=0))


def masked_key_dir(st):
    """`masked_key` plus the *directional* button copies `$000B/$000C` (EXPERIMENTAL).

    Stronger than `masked_key_hist` in one specific way: it keeps `$000A` (and
    therefore `$000D`, its `SaveAB $AF67` twin), because the full-run fuzz shows
    `$000A` **is** live outside the final room -- engine subroutines 3/4/5/7/8
    (pipe, death, end-of-level, entrance) skip the `$B104` rewrite, and `SaveAB`
    then copies the stale byte into `$000D`, which the key does keep.  `$000B`
    and `$000C` have no such propagator and pass the full-run fuzz.
    """
    return _cached('dir', st, lambda b: _mask(b, dirs=True))


def trace(st):
    """(dict of probe values, x24, y) for one savestate."""
    ram = ram_of(st)
    d = {k: int(ram[a]) for k, a in PROBE.items()}
    # NB: the *position* low byte is SprObject_X_MoveForce ($0400); $0705
    # (Player_X_MoveForce) is the speed accumulator used by ImposeFriction.
    d['x24'] = d['page'] * 65536 + d['x'] * 256 + d['xsub']
    d['yabs'] = d['yhigh'] * 256 + d['y']
    return d


def dump_ram_list(states):
    """Concatenated 2 KiB RAM for a list of savestates (smbtool input)."""
    return b''.join(bytes(ram_of(s)) for s in states)


def window(lo, hi, path=None):
    """`{frame: savestate}` for frames lo..hi, cached in `.cache/` as an npz.

    Replaying the movie once (~40 s) and sharing the file is much cheaper than
    letting every worker replay it.  The cache is keyed by (lo, hi) and the ROM
    size/content hash, and is *verified* cheaply by re-deriving frame `hi` from
    frame `lo` (see `window_ok`).
    """
    import numpy as np
    path = path or os.path.join(CACHE, 'endgame', 'window_%d_%d.npz' % (lo, hi))
    if os.path.exists(path):
        with np.load(path) as z:
            return {int(k): z[k] for k in z.files}
    os.makedirs(os.path.dirname(path), exist_ok=True)
    ps = pads()
    emu = Emu()
    out = {}
    for f in range(hi + 1):
        if lo <= f <= hi:
            out[f] = emu.save()
        if f < hi:
            emu.step(ps[f])
    np.savez_compressed(path, **{str(f): st for f, st in out.items()})
    return out


def key_fingerprint(name, kf):
    """Stable id of a dedupe key's *behaviour*: hash its outputs on the window.

    `bfs2` writes this beside its level checkpoints and refuses to resume a
    directory written by a different mask: a resumed level is trusted verbatim,
    and a leaf `.part` cache is even more expensive to redo, so a silent mask
    edit must be loud.

    Hashing the outputs (not the source or the offset lists) is deliberate: a
    refactor that adds a new key without touching an old one must not invalidate
    every cache, while any change to what an old key *does* shows up as a
    different digest.  The window states (`bfs2.A-32 .. bfs2.A`) exercise every
    kept byte on every frame, so this pins the mask on the states the search
    actually starts from.
    """
    h = hashlib.sha256()
    for f, st in sorted(window(17835, 17867).items()):
        h.update(int(f).to_bytes(4, 'little'))
        h.update(kf(st))
    h.update(name.encode())
    return h.hexdigest()[:16]
