"""S7/G3 experiments: can the VRAM-buffer overflow be converted into time?

Subcommands
-----------
  flush    Validate the static flush model against the ROM (cynes) on the TAS:
           every frame's $0300 growth must be explained by AddrCtrl of the
           previous frame plus the decoded number of appended bytes.
  reach    Local search for the largest buffer-1 occupancy reachable at a frame
           (hill-climb over pad mutations in a window, objective = $0300).
  inject   Mechanism test: place $0300 (or $0340) at a value the ROM cannot
           reach, let the column render / HUD update run, and report exactly
           which bytes at $0360-$0448 changed -- i.e. what the primitive WOULD
           buy if it were reachable.
  value    Value ceiling: overwrite $0400-$0408 / $0433 (the sub-pixel
           accumulators the primitive can reach) at frame f, replay the rest of
           the FM2 and report the objective. Any improvement here would be an
           upper bound on the primitive's value, not a legitimate improvement.

Frame convention (notes/30): FM2 frame i is fed to step() i; RAM trace index i is
the state after frame i.  Objective = (first OperMode=2 frame) - 195.

Usage (repo root, PYTHONUTF8=1):
  python tools/vram/exp.py flush
  python tools/vram/exp.py reach --targets 713 3719 7606 --window 24
  python tools/vram/exp.py inject --frame 400 --mode buf1 --val 240
  python tools/vram/exp.py value --frames 17500-17865 --step 5 --vals 0 255
"""
import argparse
import os
import sys

import numpy as np

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _HERE)
sys.path.insert(0, os.path.dirname(_HERE))

from search.harness import TasHarness                     # noqa: E402
from search.nes import RAM_OFF, ALPHABET_SMALL             # noqa: E402

CTRL = 0x0773
OFF1 = 0x0300
BUF1 = 0x0301
OFF2 = 0x0340
OPMODE = 0x0770
CONTROL_START = 195


def ram_trace(path=None):
    path = path or os.path.join(os.path.dirname(os.path.dirname(_HERE)),
                                '.cache', 'cynes_ram_17868.npy')
    return np.load(path)


# ---------------------------------------------------------------------------
def cmd_flush(a):
    """Validate the NMI offset-clearing rule of $80b6-$80db against the ROM.

    The rule ($80c6-$80db) is a two-way switch: y = 1 only when
    VRAM_Buffer_AddrCtrl == 6, and VRAM_Buffer_Offset,y selects which offset the
    NMI clears.  So exactly one of $0300/$0340 survives each NMI:

      ctrl[f-1] == 6  ->  $0340 wiped, $0300 carries  (so $0300[f] >= $0300[f-1])
      ctrl[f-1] != 6  ->  $0300 wiped, $0340 carries  (so $0340[f] >= $0340[f-1])

    Violations of either half would falsify the model used by tools/vram/static.py.
    """
    R = ram_trace(a.npy)
    off1, off2, ctrl = (R[:, OFF1].astype(int), R[:, OFF2].astype(int),
                        R[:, CTRL].astype(int))
    bad1 = bad2 = 0
    carry1 = carry2 = 0
    for f in range(1, len(R)):
        if ctrl[f - 1] == 6:
            carry1 += 1
            if off1[f] < off1[f - 1]:
                bad1 += 1
                if bad1 <= 8:
                    print('  $0300 shrank after a ctrl==6 NMI: frame %d %d -> %d'
                          % (f, off1[f - 1], off1[f]))
        else:
            if off1[f] > a.maxgrow:
                bad2 += 1
                if bad2 <= 8:
                    print('  $0300 > %d after a ctrl!=6 NMI (not wiped): frame %d -> %d'
                          % (a.maxgrow, f, off1[f]))
            carry2 += 1
    print('frames: %d ; ctrl[f-1]==6 (buffer 1 carries): %d ; otherwise: %d'
          % (len(R), carry1, carry2))
    print('violations of "$0300 carries when ctrl==6": %d' % bad1)
    print('violations of "$0300 is wiped when ctrl!=6" (offset > %d): %d'
          % (a.maxgrow, bad2))
    d1 = np.diff(off1)
    print('max single-frame growth of $0300: %d (frame %d); observed maxima %d at %s'
          % (d1.max(), int(np.argmax(d1)) + 1, off1.max(),
             list(np.nonzero(off1 == off1.max())[0])))
    print('offsets needed for the overflow to write $0400: $0300 >= 240 (16-byte HUD entry),'
          ' $0340 >= 162 (RenderAreaGraphics) / 163 (RenderAttributeTables)')


# ---------------------------------------------------------------------------
class MaxOffset:
    """Objective for the reach search: maximise $0300 (RAM) at the end of the run."""

    def __init__(self):
        self.best = 0
        self.frame = None

    def reset(self):
        self.best = 0
        self.frame = None

    def update(self, emu, i):
        v = emu.r(OFF1)
        if v > self.best:
            self.best, self.frame = v, i

    def finish(self, emu):
        return self.best

    def score(self, emu):
        return emu.r(OFF1)


def cmd_reach(a):
    h = TasHarness()
    print('TAS pads %d, control start %d' % (len(h.pads), CONTROL_START))
    for target in a.targets:
        R = ram_trace(a.npy)
        base = R[target, OFF1]
        # window = the frames before `target` that we are allowed to change
        start = target - a.window + 1
        best_off, best_pads = base, list(h.pads[start:target + 1])
        h.emu.load(h.state_at(start))
        # greedily hill-climb each frame of the window, keeping the max $0300
        # seen anywhere up to and including `target`
        for sweep in range(a.sweeps):
            improved = False
            for i in range(len(best_pads)):
                for cand in ALPHABET_SMALL:
                    trial = list(best_pads)
                    if trial[i] == cand:
                        continue
                    trial[i] = cand
                    val = h.eval_segment(start, trial + h.pads[target + 1:target + 1 + a.tail],
                                         MaxOffset())
                    if val > best_off:
                        best_off, best_pads, improved = val, trial, True
            if not improved:
                break
        print('target frame %d: TAS $0300 = %d, best found = %d (window %d frames, %d sweeps)'
              % (target, base, best_off, a.window, sweep + 1))


# ---------------------------------------------------------------------------
def poke(h, frame, addr, val):
    st = h.state_at(frame).copy()
    st[RAM_OFF + addr] = val & 0xFF
    h.emu.load(st)


def cmd_inject(a):
    """Force $0300 / $0340 to an unreachable value, run one or more frames with the
    TAS pads, and diff RAM $0360-$0448 against the unmodified run."""
    h = TasHarness()
    f = a.frame
    n = a.frames
    pads = h.pads[f:f + n]
    h.emu.load(h.state_at(f))
    for p in pads:
        h.emu.step(p)
    before = bytes(h.emu.nes[i] for i in range(0x800))
    base350_44f = before[0x360:0x450]

    poke(h, f, OFF1 if a.mode == 'buf1' else OFF2, a.val)
    for p in pads:
        h.emu.step(p)
    after = bytes(h.emu.nes[i] for i in range(0x800))
    diff = [(0x360 + i, base350_44f[i], after[0x360 + i])
            for i in range(0x450 - 0x360) if base350_44f[i] != after[0x360 + i]]
    print('inject %s = %d at frame %d, run %d frames (%s):'
          % (a.mode, a.val, f, n, ' '.join('%02x' % p for p in pads)))
    print('  $0300 = %d  $0340 = %d  $0773 = %d' % (after[OFF1], after[OFF2], after[CTRL]))
    print('  %d bytes differ in $0360-$044f' % len(diff))
    for addr, x, y in diff[:40]:
        print('    $%04x: %02x -> %02x' % (addr, x, y))
    if a.full_diff:
        d2 = [i for i in range(0x800) if before[i] != after[i]]
        print('  %d bytes differ in all RAM; first: %s' % (len(d2), d2[:20]))


# ---------------------------------------------------------------------------
def axe_frame(h, frame, tail_pads=None):
    """Replay from `frame` (state already loaded) and return the first frame with
    OperMode == 2, in absolute FM2 frame numbers."""
    n = h.emu.nes
    i = frame
    while i < len(h.pads):
        h.emu.step(h.pads[i])
        i += 1
        if n[OPMODE] == 2:
            return i - 1
    return None


def cmd_value(a):
    """Upper bound on the primitive's value: overwrite the reachable sub-pixel
    bytes at frame f, replay the rest of the movie, report the axe frame."""
    h = TasHarness()
    R = ram_trace(a.npy)
    base_axe = None
    frames = []
    for part in a.flist.split(','):
        if '-' in part:
            lo, hi = part.split('-')
            frames += list(range(int(lo), int(hi) + 1, a.step))
        else:
            frames.append(int(part))
    addrs = [0x0400, 0x0401, 0x0402, 0x0403, 0x0404, 0x0405, 0x0406, 0x0407, 0x0408]
    if a.addr:
        addrs = [int(x, 0) for x in a.addr.split(',')]
    hits = 0
    for f in frames:
        h.emu.load(h.state_at(f))
        base = axe_frame(h, f)
        if base_axe is None:
            base_axe = base
        for val in a.vals:
            st = h.state_at(f).copy()
            for ad in addrs:
                st[RAM_OFF + ad] = val
            h.emu.load(st)
            got = axe_frame(h, f)
            flag = 'IMPROVED' if got is not None and got < base else (
                'worse' if got is not None and got > base else 'same')
            if flag == 'IMPROVED':
                hits += 1
            if a.verbose or flag != 'same':
                print('  frame %5d val $%02x: axe frame %s (baseline %s) objective %s  %s'
                      % (f, val, got, base,
                         None if got is None else got - CONTROL_START, flag))
    print('value sweep: %d frames x %d values = %d replays, baseline axe frame %s '
          '(objective %s)' % (len(frames), len(a.vals), len(frames) * len(a.vals), base_axe,
                              None if base_axe is None else base_axe - CONTROL_START))
    print('  improvements: %d' % hits)


# ---------------------------------------------------------------------------
def cmd_render(a):
    """Table: VRAM_Buffer2_Offset value -> RAM bytes the NMI renderer writes.

    The NMI at the start of frame g renders whatever queue the game built during
    frame g-1 ($0773 at the end of frame g-1 selects the routine).  We replay
    frame g from state_at(g) with $0340 forced to each candidate value and diff
    $0340-$044f against the natural run, so the diff IS the renderer's writes.
    """
    h = TasHarness()
    R = ram_trace(a.npy)
    g = a.frame
    ctrl_prev = R[g - 1, CTRL]
    natural = R[g - 1, OFF2]
    print('frame %d: ctrl[%d]=%d, natural $0340=%d' % (g, g - 1, ctrl_prev, natural))
    if ctrl_prev != 6:
        print('  WARNING: the NMI of this frame does not render a column set')

    def run(val, off=None):
        st = h.state_at(g).copy()
        st[RAM_OFF + (off or OFF2)] = val & 0xFF
        h.emu.load(st)
        h.emu.step(h.pads[g])
        return bytes(h.emu.nes[i] for i in range(0x800))

    base = run(natural)
    print('  baseline run (natural queue): $0340 = %d after the frame' % base[OFF2])
    print('  %6s %6s  %s' % ('val', 'maxaddr', 'bytes changed vs natural (in $0340-$044f)'))
    rows = []
    for val in a.vals:
        out = run(val)
        d = [0x340 + i for i in range(0x450 - 0x340) if out[0x340 + i] != base[0x340 + i]]
        rows.append((val, max(d) if d else None, d))
        print('  %6d %6s  %s' % (val, ('$%04x' % max(d)) if d else '-',
                                 ' '.join('%04x:%02x' % (k, out[k]) for k in d[:26])))
    print()
    print('  reach summary (addresses >= $0400 touched):')
    for val, mx, d in rows:
        hi = [k for k in d if k >= 0x400]
        if hi:
            print('    off2=%d -> %s' % (val, ' '.join('%04x<=%02x' % (k, base[k] if False else run(val)[k])
                                                        for k in hi[:12])))


# ---------------------------------------------------------------------------
def level_loads(R, thresh=200):
    """Frames where RAM changes wholesale (area load)."""
    d = (R[1:] != R[:-1]).sum(axis=1)
    return [int(i) + 1 for i in np.nonzero(d > thresh)[0]]


def cmd_milestones(a):
    """Does overwriting the bytes the overflow would hit ($0400-$0408, $0433)
    shift any route milestone (area load) by >= 1 frame?"""
    h = TasHarness()
    R = ram_trace(a.npy)
    loads = level_loads(R)
    addrs = [0x400, 0x401, 0x402, 0x403, 0x404, 0x405, 0x406, 0x407, 0x408, 0x433]
    print('level-load frames on the route (RAM diff > 200 bytes): %s' % loads[:20])
    print('injecting %d bytes %s with 0x%02x / 0x%02x'
          % (len(addrs), [hex(x) for x in addrs], a.vals[0], a.vals[-1]))

    def reframe(f, first_step=None):
        """Return the first frame in [f, f+look) whose step changes > 200 bytes."""
        h.emu.load(h.state_at(f))
        last = bytes(h.emu.nes[j] for j in range(0x800))
        for i in range(f, min(f + a.look, len(h.pads))):
            h.emu.step(h.pads[i])
            cur = bytes(h.emu.nes[j] for j in range(0x800))
            if sum(1 for j in range(0x800) if cur[j] != last[j]) > 200:
                return i
            last = cur
        return None

    hits = 0
    n = 0
    for L in loads[:a.max_loads]:
        for k in range(0, a.back + 1):
            f = L - k
            if f < 0:
                continue
            base_first = reframe(f)
            for v in (a.vals[0], a.vals[-1]):
                st = h.state_at(f).copy()
                for ad in addrs:
                    st[RAM_OFF + ad] = v
                h.emu.load(st)
                first = reframe(f)
                n += 1
                moved = first is not None and base_first is not None and first < base_first
                if moved:
                    hits += 1
                if a.verbose or moved:
                    print('  inject at %d=0x%02x -> load at %s (unmodified %s)%s'
                          % (f, v, first, base_first, '  EARLIER' if moved else ''))
    print('milestone sweep: %d loads x %d back-steps x 2 values = %d replays; '
          'earlier loads: %d' % (len(loads[:a.max_loads]), a.back + 1, n, hits))


# ---------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['flush', 'reach', 'inject', 'value', 'render', 'milestones'])
    ap.add_argument('--npy', default=None)
    ap.add_argument('--frame', type=int, default=400)
    ap.add_argument('--frames', type=int, default=1, help='inject: frames to run after the poke')
    ap.add_argument('--step', type=int, default=5)
    ap.add_argument('--flist', default='17750-17860',
                    help='value: comma list of frames and lo-hi ranges')
    ap.add_argument('--mode', default='buf1', choices=['buf1', 'buf2'])
    ap.add_argument('--val', type=int, default=240)
    ap.add_argument('--vals', type=int, nargs='+', default=[0, 255])
    ap.add_argument('--addr', default=None, help='value: comma list of RAM addrs, e.g. 0x400,0x433')
    ap.add_argument('--full-diff', action='store_true')
    ap.add_argument('--maxgrow', type=int, default=44, help='flush: largest legal one-frame $0300 growth')
    ap.add_argument('--verbose', action='store_true')
    ap.add_argument('--targets', type=int, nargs='+', default=[713, 3719, 7606])
    ap.add_argument('--window', type=int, default=16)
    ap.add_argument('--tail', type=int, default=8)
    ap.add_argument('--sweeps', type=int, default=2)
    ap.add_argument('--max-loads', type=int, default=20)
    ap.add_argument('--back', type=int, default=3)
    ap.add_argument('--look', type=int, default=10)
    a = ap.parse_args()
    {'flush': cmd_flush, 'reach': cmd_reach, 'inject': cmd_inject, 'value': cmd_value,
     'render': cmd_render, 'milestones': cmd_milestones}[a.cmd](a)


if __name__ == '__main__':
    main()
