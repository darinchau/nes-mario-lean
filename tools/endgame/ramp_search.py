"""L1 -- is the final room's 278 frames optimal?  Schedule search.

`accel_abs.py` is a frame-exact horizontal map (validated on all 278 movement
frames of the TAS room).  `ramp.py` runs it as a DP over the horizontal state for
a *given* ground/air schedule.  For the TAS's own schedule the DP says the room
needs 279 frames -- the TAS's own number -- with only 352 units to spare, i.e.
0.55 frame.

The remaining freedom is the *vertical* schedule: which frames run the ground
rules (`OnGroundStateSub`) and which run the air rules (`LRAir`).  The player
changes it by jumping (A on the ground -> `ProcJumping` sets `Player_State = 1`,
so the jump frame itself already runs the air rules).

So: mutate one pad byte in the room, replay the room with cynes, take the
resulting schedule, and ask the DP how fast *that* schedule could be.  A schedule
whose DP optimum is 278 or less is a candidate 277; a schedule whose optimum is
279 everywhere settles the room as optimal.
"""
import os
import sys
import time

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, _HERE)
sys.path.insert(0, os.path.dirname(_HERE))

from common import AXE_FRAME, OPER_MODE, replay_to  # noqa: E402
import search.nes as N  # noqa: E402
from accel_abs import ENTRY_X24, THRESH_X24, load_csv  # noqa: E402
from ramp import dp, first_cross, sched_eff  # noqa: E402

ROOM = (17588, AXE_FRAME)          # state_at(17588) .. state_at(17866) is the room
STOP = AXE_FRAME + 40


class Room:
    """Savestates for every frame of the room plus the TAS pad stream."""

    def __init__(self):
        self.pads = N.movie.tas_pads() if hasattr(N, 'movie') else None
        from common import pads as _pads
        self.pads = _pads()
        emu, _ = replay_to(ROOM[0])
        self.emu = emu
        self.states = [emu.save()]
        for f in range(ROOM[0], ROOM[1]):
            emu.step(self.pads[f])
            self.states.append(emu.save())

    def run(self, mut_frame=None, mut_pad=None, extra=None):
        """Play the room from state_at(17588), return (rows, axe_frame)."""
        emu = self.emu
        emu.load(self.states[0])
        rows = []
        axe = None
        for f in range(ROOM[0], STOP):
            if extra and f in extra:
                pad = extra[f]
            elif f == mut_frame:
                pad = mut_pad
            elif f < len(self.pads):
                pad = self.pads[f]
            else:
                pad = 0
            ram = emu.nes
            if int(ram[OPER_MODE]) == 2:
                axe = f
                break
            rows.append(dict(pad=pad, ges=int(ram[0x0E]), area=int(ram[0x74E]),
                             state=int(ram[0x1D]), facing=int(ram[0x33]),
                             movingdir=int(ram[0x45]),
                             x24=ram[0x6D] * 65536 + ram[0x86] * 256 + ram[0x400]))
            emu.step(pad)
        return rows, axe


def sweep(room, mode='flipA', lo=ROOM[0], hi=ROOM[1] + 1):
    out = []
    t0 = time.time()
    for f in range(lo, hi):
        base = room.pads[f]
        if mode == 'flipA':
            if not (base & 0x80) and not any_collision_risk(base):
                pad = base | 0x80
            else:
                pad = base & ~0x80
        elif mode == 'clearLR':
            pad = base & ~0x03
        else:
            raise SystemExit(mode)
        if pad == base:
            continue
        rows, axe = room.run(f, pad)
        if not rows:
            continue
        modes = sched_eff(rows)
        traj = dp(rows)
        cross = first_cross(traj)
        out.append(dict(frame=f, pad=pad, base=base, axe=axe, dp=cross,
                        air=modes.count('a'), ground=modes.count('g')))
        if len(out) % 25 == 0:
            best = min(out, key=lambda d: (d['dp'] if d['dp'] is not None else 10 ** 6))
            print(f'  {mode} {f - lo + 1}/{hi - lo} '
                  f'best dp={best["dp"]} (mut@{best["frame"]}) '
                  f'{time.time() - t0:.0f}s', flush=True)
    return out


def any_collision_risk(pad):
    return False


def jump_starts(rows):
    """Frames where the TAS jumps from the ground (A pressed while grounded)."""
    return [i for i, r in enumerate(rows) if r['state'] == 0 and (r['pad'] & 0x80)]


def shift_sweep(room, control_rows, k=6):
    """Move each TAS jump by -k..+k frames (two-frame mutation) and re-run."""
    out = []
    for i in jump_starts(control_rows):
        j = ROOM[0] + i
        for d in list(range(-k, 0)) + list(range(1, k + 1)):
            t = j + d
            if t <= j - 8 or t >= ROOM[1]:
                continue
            extra = {j: room.pads[j] & ~0x80}
            if d < 0:                       # earlier: keep A held from t to j-1
                for f in range(t, j):
                    extra[f] = room.pads[f] | 0x80
            else:
                extra[t] = room.pads[t] | 0x80
            rows, axe = room.run(extra=extra)
            if not rows:
                continue
            traj = dp(rows)
            out.append(dict(jump=j, shift=d, axe=axe, dp=first_cross(traj),
                            x=trav_last(traj), n=len(rows)))
    return out


def trav_last(traj):
    return traj[-1]


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else 'flipA'
    room = Room()
    print(f'room: {len(room.states)} states, pads {ROOM[0]}..{ROOM[1]}', flush=True)
    # control: the unmutated room must reproduce the TAS exactly
    rows, axe = room.run()
    modes = sched_eff(rows)
    traj = dp(rows)
    print(f'control: axe={axe} frames={len(rows)} air={modes.count("a")} '
          f'ground={modes.count("g")} dp_cross={first_cross(traj)} '
          f'x279={traj[-1]}', flush=True)
    if which == 'shift':
        res = shift_sweep(room, rows)
        res.sort(key=lambda d: (d['dp'] is None, d['dp'] if d['dp'] else 0))
        print('shift: %d mutations' % len(res))
        for d in res[:20]:
            print(f'  jump@{d["jump"]} shift={d["shift"]:+d} axe={d["axe"]} '
                  f'dp={d["dp"]}')
        with open(os.path.join(ROOT, '.cache', 'endgame', 'ramp_shift.txt'),
                  'w') as fh:
            fh.write('jump shift axe dp frames\n')
            for d in res:
                fh.write(f'{d["jump"]} {d["shift"]} {d["axe"]} {d["dp"]} '
                         f'{d["n"]}\n')
        return
    res = sweep(room, which)
    res.sort(key=lambda d: (d['dp'] is None, d['dp'] if d['dp'] else 0))
    print(f'\n{which}: {len(res)} mutations')
    for d in res[:15]:
        print(f'  mut@{d["frame"]} pad={d["pad"]:02x} (tas {d["base"]:02x}) '
              f'axe={d["axe"]} dp={d["dp"]} air={d["air"]} ground={d["ground"]}')
    with open(os.path.join(ROOT, '.cache', 'endgame', f'ramp_{which}.txt'), 'w') as fh:
        fh.write('frame pad base axe dp air ground\n')
        for d in sorted(res, key=lambda d: d['frame']):
            fh.write(f'{d["frame"]} {d["pad"]:02x} {d["base"]:02x} {d["axe"]} '
                     f'{d["dp"]} {d["air"]} {d["ground"]}\n')


if __name__ == '__main__':
    main()
