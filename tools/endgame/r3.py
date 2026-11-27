"""8-4 room 3 (movie frames 16353-16718): earliest pipe trigger search.

The room-3 exit is the *vertical pipe* at absolute x 3392-3423 (page 13, block
columns 4-5, lip row 5 => standing y = 80).  Entering it needs, on one frame,
`GameEngineSubroutine ($000E) == 3` via `VerticalPipeEntry $b1e5`, which fires
from `ChkPBtm`/`HandlePipeEntry` when the pad holds Down and the two foot cells
`(x+3, y+$20)` / `(x+12, y+$20)` are pipe-lip metatiles ($10/$11 for this pipe).

`state_at(16354)` is the first frame with control in room 3 (GES = 8, y = 144 on
the *entry* pipe lip at x = 3128, speed 0).  The TAS first reaches GES = 3 at
frame 16549 => 195 play frames.  This tool measures alternatives by the same
metric: the number of played frames until GES = 3.

Usage
    python tools/endgame/r3.py --sweep            # jump-timing sweep (the TAS shape)
    python tools/endgame/r3.py --run 16455:14    # one candidate, with a trace
    python tools/endgame/r3.py --verify 16455:14 # follow it through the load

Nothing here writes outside `.cache/`.
"""
import argparse
import itertools
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.dirname(_HERE))

from endgame import common as C  # noqa: E402
from search.nes import Emu       # noqa: E402

START = C.CTRL_16353 + 1          # 16354: first frame with GES = 8 in room 3
TAS_TRIG = 16549                  # first frame with GES = 3 in the TAS
LOAD = 74                         # 16549..16622 = pipe + load, room 4 at 16623
R4_CTRL = C.CTRL_16718            # first frame with control in the water room

BUF1, BUF2 = 0x0500, 0x05D0


# ---------------------------------------------------------------- state helpers
def load_start():
    emu, st = C.replay_to(START)
    return st


def x24(ram):
    return (int(ram[0x6D]) << 16) | (int(ram[0x86]) << 8) | int(ram[0x400])


def foot(ram, x, y, adder):
    page = int(ram[0x6D])
    buf = BUF1 if (page & 1) == 0 else BUF2
    col = ((x + adder) & 0xF0) >> 4
    row = (((y + 0x20) & 0xF0) - 0x20) >> 4
    return col, int(ram[buf + row * 16 + col])


def snap(st):
    ram = C.ram_of(st)
    x, y = int(ram[0x86]), int(ram[0xCE])
    cl, ml = foot(ram, x, y, 0x03)
    cr, mr = foot(ram, x, y, 0x0C)
    s = int(ram[0x57])
    return dict(f=x24(ram), y=y, st=int(ram[0x1D]), s=s - 256 if s > 127 else s,
                ges=int(ram[0x0E]), cl=cl, ml=ml, cr=cr, mr=mr,
                itc=int(ram[0x077F]))


# ---------------------------------------------------------------- simulation
def first_trigger(pads, st0, start=START, limit=16700, trace=False):
    """Play `pads` (indexed by absolute movie frame) from `st0`; first GES = 3 frame."""
    emu = Emu()
    emu.load(st0)
    for f in range(start, limit):
        d = snap(emu.save())
        if trace:
            print(f"  {f} {pads[f]:02x} y{d['y']:4d} st{d['st']} s{d['s']:4d} x24 {d['f']:7d} "
                  f"[{d['cl']}/{d['ml']:x} {d['cr']}/{d['mr']:x}] ges{d['ges']} itc{d['itc']}")
        if d['ges'] == 3:
            return f, d
        emu.step(pads[f])
    return None, None


def candidate(base, L, hold, pre=None, post=0x05, jump=0x85):
    """`base` up to L, then `jump` for `hold`, then `post` up to 16700."""
    p = list(base)
    for f in range(L, 16700):
        p[f] = jump if f < L + hold else post
    return p


def sweep(base, st0, ls, holds, pre=0x05, post=0x05, jump=0x85, quiet=False):
    out = []
    best = None
    for L, hold in itertools.product(ls, holds):
        p = candidate(base, L, hold, post=post, jump=jump)
        t, d = first_trigger(p, st0)
        out.append((L, hold, t))
        if t is not None and (best is None or t < best[0]):
            best = (t, L, hold, d)
        if not quiet and t is not None:
            print(f"  L={L} hold={hold:2d} -> trigger {t} ({t - START} play frames)")
    if best:
        t, L, hold, d = best
        end = d['f']
        print(f"\nBEST: L={L} hold={hold} trigger={t} -> {t - START} play frames "
              f"(TAS {TAS_TRIG - START}), x24={end} "
              f"({(end >> 16) * 256 + ((end >> 8) & 0xFF)}px), y={d['y']}")
    else:
        print("\nno trigger found in the sweep")
    return best, out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--sweep', action='store_true')
    ap.add_argument('--lrange', default='16445:16463')
    ap.add_argument('--holds', default='6:22')
    ap.add_argument('--post', default='05')
    ap.add_argument('--jump', default='85')
    ap.add_argument('--run', default=None, help='L:hold')
    ap.add_argument('--from', dest='frm', type=int, default=16444,
                    help='frame whose canonical state is the branch point (default 16444)')
    ap.add_argument('--frames', type=int, default=200)
    ap.add_argument('--grid', default=None, help='L0:L1:hold0:hold1 outcome matrix')
    ap.add_argument('--slots', default=None, help='L:hold slot telemetry')
    ap.add_argument('--verify', default=None, help='L:hold, replay through the load')
    args = ap.parse_args()
    base = C.pads()
    st0 = load_start()

    if args.run:
        L, hold = (int(v) for v in args.run.split(':'))
        p = candidate(base, L, hold, post=int(args.post, 16), jump=int(args.jump, 16))
        t, d = first_trigger(p, st0, trace=True)
        print(f"\ntrigger={t} play={None if t is None else t - START}")
        return

    if args.grid:
        a, b, c, e = (int(v) for v in args.grid.split(':'))
        _, st0 = C.replay_to(args.frm)
        print('       ' + ''.join(f'{h:>6d}' for h in range(c, e)))
        for L in range(a, b):
            row = []
            for hold in range(c, e):
                p = candidate(base, L, hold, post=int(args.post, 16), jump=int(args.jump, 16))
                r = classify(p, st0, start=args.frm, frames=args.frames)
                tag = {'TRIG': 'T%d', 'DEAD': 'D%d', 'TO': '..%d'}[r['out']] % r['play']
                row.append(f'{tag:>6s}')
            print(f'L{L} ' + ''.join(row))
        return

    if args.slots:
        L, hold = (int(v) for v in args.slots.split(':'))
        p = candidate(base, L, hold, post=int(args.post, 16), jump=int(args.jump, 16))
        _, st0 = C.replay_to(args.frm)
        emu = Emu()
        emu.load(st0)
        for f in range(args.frm, args.frm + args.frames):
            d = fast(emu)
            sl = ' | '.join(f"{q['s']}:id{q['id']:02x} st{q['st']} ({q['page']},{q['x']},{q['y']}) c{q['coll']:02x}"
                            for q in slots(emu))
            print(f"{f} y{d['y']:4d} x{d['page'] * 256 + d['x']:5d} ges{d['ges']:2d} "
                  f"pcb{int(emu.nes[0x0490]):02x} | {sl}")
            if d['ges'] == 11:
                print('DEATH')
                break
            emu.step(p[f])
        return

    if args.verify:
        L, hold = (int(v) for v in args.verify.split(':'))
        p = candidate(base, L, hold, post=int(args.post, 16), jump=int(args.jump, 16))
        t, d = first_trigger(p, st0)
        print(f"trigger={t} play={None if t is None else t - START} x24={None if not d else d['f']}")
        if t is None:
            return
        # full replay with the patched pads, watching the load and the water-room entry
        emu = Emu()
        for f in range(t + LOAD + 4):
            if f >= t - 2:
                ram = C.ram_of(emu.save())
                print(f"  {f} ges{int(ram[0x0E])} area{int(ram[0x760])}"
                      f" page{int(ram[0x6D])} x{int(ram[0x86])} y{int(ram[0xCE])}"
                      f" areaptr{int(ram[0x750]):02x}")
            emu.step(p[f])
        return

    if args.sweep:
        a, b = (int(v) for v in args.lrange.split(':'))
        c, e = (int(v) for v in args.holds.split(':'))
        best, out = sweep(base, st0, range(a, b), range(c, e),
                          post=int(args.post, 16), jump=int(args.jump, 16))
        return
    ap.print_help()




# ---------------------------------------------------------------- fast classify
SLOT_FIELDS = dict(id=0x16, st=0x1E, x=0x86, y=0xCE, page=0x6D, xs=0x57, ys=0x9F,
                   flag=0x0F, coll=0x0491)


def fast(emu):
    n = emu.nes
    x = int(n[0x86]); y = int(n[0xCE]); page = int(n[0x6D])
    s = int(n[0x57])
    return dict(x24=(page << 16) | (x << 8) | int(n[0x400]), x=x, y=y, page=page,
                s=s - 256 if s > 127 else s, st=int(n[0x1D]), ges=int(n[0x0E]),
                yhi=int(n[0xB5]), itc=int(n[0x077F]), timer=int(n[0x0747]))


def slots(emu):
    n = emu.nes
    out = []
    for s in range(1, 0x0C):
        i = int(n[0x16 + s])
        if i == 0 and int(n[0x0F + s]) == 0:
            continue
        out.append(dict(s=s, id=i, st=int(n[0x1E + s]), page=int(n[0x6D + s]),
                        x=int(n[0x86 + s]), y=int(n[0xCE + s]),
                        coll=int(n[0x0491 + s])))
    return out


def classify(pads, st0, start=START, frames=140, limit_trigger=True):
    """Play `frames` frames from st0; report TRIGGER / DEATH / TIMEOUT."""
    emu = Emu()
    emu.load(st0)
    for f in range(start, start + frames):
        d = fast(emu)
        if d['ges'] == 3:
            return dict(out='TRIG', f=f, play=f - START, x24=d['x24'], y=d['y'], x=d['x'])
        if d['ges'] == 11:
            return dict(out='DEAD', f=f, play=f - START, x24=d['x24'], y=d['y'], x=d['x'],
                        slots=slots(emu))
        emu.step(pads[f])
    d = fast(emu)
    return dict(out='TO', f=start + frames, play=frames, x24=d['x24'], y=d['y'], x=d['x'])


if __name__ == "__main__":
    main()
