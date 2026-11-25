"""Gate probes for notes/59 section 7: can the 8-4 final room's axe be touched before
the TAS's 279th played frame?

Two probes, both starting from the TAS's room entry:

  posgrid   hold R for `xf` frames, then R+Down for the rest ("hover": R+Down keeps
            `Player_State` in 0x01 while blocking the grab/climb, so the player is off
            the ground and cannot jump).  Sweeps xf, yf and reports the (x24, y)
            plateau reached plus whether the foot block ever satisfies the axe
            trigger (`notes/47` section 6: column 12, row 8, `Y_Speed >= 0`).
  bounce    hold R (no jump) from the room's second frame and let the room's red Koopa
            bounce the player; reports the vertical/horizontal state per frame and the
            same trigger.

Frame convention (`tools/endgame/common.py`): `pads[i]` is played in `state_at(i)`; a RAM
dump after `n` steps is the state in which frame `n` is about to be played.  `t` below is
the number of room frames *played* (t = 1 is movie frame 17588), so `t = 279` is the TAS's
axe frame; `common.AXE_FRAME = 17866` is the same event in dump convention.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from common import OPER_MODE, replay_to                      # noqa: E402
from accel_abs import read, R, D                              # noqa: E402

ROOM = 17588            # movie frame of the room's first pad
AXE_COL, AXE_ROW = 12, 8


def foot(s):
    return (s['xpos'] + 3) >> 4, (s['ypos'] + 0x20) >> 4


def play(emu, n, pad_of):
    """Step `n` frames; `pad_of(t, s)` returns the pad byte.  Returns the trace and
    the played-frame index at which `OperMode == 2` first shows."""
    out, axe = [], None
    for t in range(1, n + 1):
        s = read(emu)
        s['yspeed'] = emu.r(0x009F)
        col, row = foot(s)
        out.append(dict(t=t, frame=ROOM + t - 1, pad=pad_of(t, s), **s,
                        col=col, row=row))
        if s['ges'] != 8 and t > 3:
            break
        emu.step(pad_of(t, s))
        if emu.r(OPER_MODE) == 2 and axe is None:
            axe = t
            break
    return out, axe


def posgrid():
    """R for `xf` frames, then R+Down for the rest; report the plateau grid."""
    print(f"{'xf':>3} {'yf':>3} {'x24':>9} {'pos':>7} {'y':>4} {'plateau':>8} "
          f"{'col':>4} {'row':>4} {'0xC5':>5}")
    hits = []
    emu, st = replay_to(ROOM + 4)      # one replay; every cell is a restore
    for xf in range(0, 11):
        for yf in range(0, 13):
            emu.load(st)
            tr, axe = play(emu, 70, lambda t, s: R if t <= xf else (R | D))
            tail = tr[-12:]
            x24s = {r['x24'] for r in tail}
            ys = {r['ypos'] for r in tail}
            plateau = len(x24s) == 1 and len(ys) == 1
            c5 = [r for r in tr if (r['col'], r['row']) == (AXE_COL, AXE_ROW)]
            if c5:
                hits.append((xf, yf, c5[0]['t'], c5[0]['x24'], c5[0]['ypos']))
            last = tr[-1]
            print(f"{xf:>3} {yf:>3} {last['x24']:>9} {last['x24']/256:>7.1f} "
                  f"{last['ypos']:>4} {str(plateau):>8} {last['col']:>4} {last['row']:>4} "
                  f"{bool(c5):>5}  axe={axe}")
    print("\n0xC5 hits (xf, yf, t, x24, y):")
    for h in hits:
        print(" ", h)
    if not hits:
        print("  none")


def bounce(n=200):
    emu, _st = replay_to(ROOM + 1)
    tr, axe = play(emu, n, lambda t, s: R)
    print(f"{'t':>3} {'pad':>3} {'state':>5} {'y':>4} {'yspd':>5} {'speed':>5} "
          f"{'x24':>9} {'col':>4} {'row':>4} {'0xC5':>5}")
    for r in tr:
        c5 = (r['col'], r['row']) == (AXE_COL, AXE_ROW) and r['yspeed'] >= 0
        print(f"{r['t']:>3} {r['pad']:>3} {r['state']:>5} {r['ypos']:>4} "
              f"{r['yspeed']:>5} {r['speed']:>5} {r['x24']:>9} {r['col']:>4} "
              f"{r['row']:>4} {str(c5):>5}")
    print("axe frame (played frames):", axe)


def bounce2(n=120):
    """The TAS pads, but the first jump (t = 2..24) traded for R: is the red Koopa
    bounce a substitute for the TAS's 21-frame cap-24 flight?"""
    from common import pads
    ps = pads()
    emu, _st = replay_to(ROOM + 1)

    def pad_of(t, s):
        f = ROOM + t
        p = ps[f]
        return (p & ~0x80) | R if 2 <= t <= 24 else p

    tr, axe = play(emu, n, pad_of)
    print(f"{'t':>3} {'pad':>3} {'state':>5} {'y':>4} {'yspd':>5} {'speed':>5} "
          f"{'x24':>9} {'col':>4} {'row':>4} {'0xC5':>5}")
    for r in tr:
        c5 = (r['col'], r['row']) == (AXE_COL, AXE_ROW) and r['yspeed'] >= 0
        print(f"{r['t']:>3} {r['pad']:>3} {r['state']:>5} {r['ypos']:>4} "
              f"{r['yspeed']:>5} {r['speed']:>5} {r['x24']:>9} {r['col']:>4} "
              f"{r['row']:>4} {str(c5):>5}")
    print("axe frame (played frames):", axe)


def noa(n=290):
    """The TAS pads with `A` cleared on every room frame (all jumps suppressed)."""
    from common import pads
    ps = pads()
    emu, _st = replay_to(ROOM + 1)

    def pad_of(t, s):
        f = min(ROOM + t, len(ps) - 1)
        return ps[f] & ~0x80

    tr, axe = play(emu, n, pad_of)
    first_c5 = next((r for r in tr
                     if (r['col'], r['row']) == (AXE_COL, AXE_ROW) and r['yspeed'] >= 0),
                    None)
    print("played frames:", len(tr), "axe:", axe,
          "first 0xC5 t:", None if first_c5 is None else first_c5['t'],
          "x24:", None if first_c5 is None else first_c5['x24'],
          "y:", None if first_c5 is None else first_c5['ypos'])
    for r in tr:
        if (r['col'], r['row']) == (AXE_COL, AXE_ROW):
            print(f"  t={r['t']} frame={r['frame']} pad={r['pad']:02x} state={r['state']} "
                  f"x24={r['x24']} pos={r['x24']/256:.1f} y={r['ypos']} "
                  f"yspd={r['yspeed']} 0xC5={(r['col'], r['row']) == (AXE_COL, AXE_ROW)}")


if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'posgrid'
    if what == 'posgrid':
        posgrid()
    elif what == 'bounce2':
        bounce2()
    elif what == 'noa':
        noa()
    else:
        bounce()
