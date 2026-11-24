"""Per-room x-progress audit of the 8-4 section of the TAS.

Why only a *translation* bound: the axe room has continuous scroll and no warp, so
notes/47 §2 turns "x24 distance to the axe" into a hard frame lower bound.  The
earlier 8-4 rooms end in warp pipes, which teleport Mario into another area (page
and x reset), so x24 is not comparable across a room boundary.  Within a room,
however, x24 advances by at most 640 per frame (notes/47 §2), so for the part of
the room that runs from the entry position to the *rightmost* position reached
(which is where the pipe is entered) the frame count is bounded below by

    ceil((max_x24_in_room - entry_x24) / 640).

Any gap between that bound and what the TAS spends is slack for that room's
travel; it is a *lower* bound on the TAS's own inefficiency, not an upper bound on
what is achievable (jumps, turning and pipe animation are not in the model).

    python tools/endgame/rooms84.py
"""
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)

from tools.endgame import common as C  # noqa: E402

PAGE, XPOS, XMOVE = 0x6D, 0x86, 0x0400

ROOMS = [
    ("8-4 room 1", 15222, 15916),
    ("8-4 room 2", 15916, 16353),
    ("8-4 room 3", 16353, 16718),
    ("8-4 room 4", 16718, 17588),
    ("8-4 axe room", 17588, C.AXE_FRAME + 1),   # state_at(17867) = first OperMode=2 state
]
CAP = 640


def x24(st):
    ram = C.ram_of(st)
    return (int(ram[PAGE]) << 16) | (int(ram[XPOS]) << 8) | int(ram[XMOVE])


def time_str(frames):
    s = frames / 60.0988
    return f"{int(s // 60)}:{s % 60:06.3f}"


def main():
    lo = ROOMS[0][1] - 1
    hi = ROOMS[-1][2]
    states = C.window(lo, hi + 1)
    print(f"{'room':12s} {'frames':>6s} {'entry x24':>10s} {'max x24':>9s} {'@f':>5s} "
          f"{'dist':>7s} {'bound':>6s} {'slack':>6s} {'at-cap':>7s} {'below':>6s} {'maxdx':>6s}")
    for name, a, b in ROOMS:
        frames = b - a
        xs = [x24(states[a + i]) for i in range(frames + 1)]
        rel = xs[0]
        # rightmost position reached *before* the room's own warp (monotone prefix)
        best, bi = rel, 0
        for i in range(1, frames + 1):
            if xs[i] >= best:
                best, bi = xs[i], i
            else:
                break                      # x24 dropped: warp/teleport
        dist = best - rel
        bound = -(-dist // CAP)            # ceil
        at_cap = sum(1 for i in range(1, bi + 1) if xs[i] - xs[i - 1] == CAP)
        below = bi - at_cap
        maxdx = max([xs[i] - xs[i - 1] for i in range(1, bi + 1)])
        print(f"{name:12s} {frames:6d} {rel:10d} {best:9d} {bi:5d} {dist:7d} "
              f"{bound:6d} {bi - bound:6d} {at_cap:7d} {below:6d} {maxdx:6d}")
    print("\n`bound` = ceil(dist/640) is a hard lower bound on the frames needed for that room's")
    print("travel; `slack` = frames the TAS spent minus that bound (jump/turn/pipe overhead).")


if __name__ == "__main__":
    sys.exit(main())
