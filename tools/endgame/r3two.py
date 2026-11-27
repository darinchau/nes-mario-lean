"""8-4 room 3: two-jump search (first arc over the pipe, second arc back onto the lip).

Phase A  hold 0x85 (A+Right+Down) for `h1` frames from the canonical state at `L1`,
         then 0x05 (Right+Down) until he lands on the floor again (state 0, y >= 128).
         Records landing frame / x / speed  -> the overshoot table (minimum is what
         matters: it bounds how short the return leg can be).

Phase B  from the recorded landing state, for each delay d and A-hold h2:
         frames < L2 = landing + d keep 0x05, then 0x82 (A+Left) for h2 frames,
         then 0x04 (Down, preserves X_Speed) until LIMIT.  Reports the first frame
         with GES = 3 (TAS: 16549 => 195 play frames from 16354).

Usage
    python tools/endgame/r3two.py --l1 16455:16471 --delays 1:4 --h2 8:27
"""
import argparse
import os
import sys
from multiprocessing import Pool

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, _HERE)
sys.path.insert(0, os.path.dirname(_HERE))

from endgame import common as C  # noqa: E402
from search.nes import Emu       # noqa: E402

START, TAS_TRIG, LIMIT = 16354, 16549, 16560
BUF1, BUF2 = 0x0500, 0x05D0


def on_lip(emu):
    page = int(emu.nes[0x6D])
    buf = BUF1 if (page & 1) == 0 else BUF2
    x, y = int(emu.nes[0x86]), int(emu.nes[0xCE])
    row = (((y + 0x20) & 0xF0) - 0x20) >> 4
    return any(int(emu.nes[buf + row * 16 + (((x + a) & 0xF0) >> 4)]) in (0x10, 0x11)
               for a in (0x03, 0x0C))


def x24(emu):
    return ((int(emu.nes[0x6D]) << 16) | (int(emu.nes[0x86]) << 8) | int(emu.nes[0x400]))


def worker(task):
    L1, h1, delays, h2s, st = task
    emu = Emu()
    emu.load(st)
    landed = None
    for f in range(L1, LIMIT):
        ges = int(emu.nes[0x0E])
        if ges == 11:
            return dict(L1=L1, h1=h1, how='dead', at=f)
        if int(emu.nes[0x1D]) == 0 and int(emu.nes[0xCE]) >= 128:
            landed = f
            break
        emu.step(0x85 if f < L1 + h1 else 0x05)
    if landed is None:
        return dict(L1=L1, h1=h1, how='noland', at=LIMIT)
    lip = on_lip(emu)
    st_land = emu.save()
    land_x, land_s = x24(emu), int(emu.nes[0x57])
    if land_s > 127:
        land_s -= 256
    res = []
    for d in delays:
        for h2 in h2s:
            e = Emu()
            e.load(st_land)
            L2 = landed + d
            trig = None
            for g in range(landed, LIMIT):
                ges = int(e.nes[0x0E])
                if ges == 3:
                    trig = g
                    break
                if ges == 11:
                    break
                e.step(0x05 if g < L2 else (0x82 if g < L2 + h2 else 0x04))
            res.append((trig, d, h2))
    return dict(L1=L1, h1=h1, how='ok', at=landed, x=land_x, s=land_s, lip=lip, res=res)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--l1', default='16455:16471')
    ap.add_argument('--offsets', default='-2,-1,0,1,3,7', help='h1 = 16474-L1+offset')
    ap.add_argument('--delays', default='1:4')
    ap.add_argument('--h2', default='8:27')
    ap.add_argument('--jobs', type=int, default=os.cpu_count() or 4)
    args = ap.parse_args()

    C.PADS = C.pads()
    a, b = (int(v) for v in args.l1.split(':'))
    da, db = (int(v) for v in args.delays.split(':'))
    ha, hb = (int(v) for v in args.h2.split(':'))
    delays, h2s = list(range(da, db)), list(range(ha, hb))
    offs = [int(v) for v in args.offsets.split(',')]
    win = C.window(a, LIMIT)
    tasks = [(L1, 16474 - L1 + o, delays, h2s, win[L1]) for L1 in range(a, b) for o in offs]

    out = []
    with Pool(args.jobs) as pool:
        for r in pool.imap_unordered(worker, tasks, chunksize=1):
            out.append(r)

    alive = [r for r in out if r['how'] == 'ok']
    print(f"phase A: {len(out)} first-arc variants -> {len(alive)} landed alive, "
          f"{sum(1 for r in out if r['how'] == 'dead')} died, "
          f"{sum(1 for r in out if r['how'] == 'noland')} never landed")
    alive.sort(key=lambda r: (r['x'], r['at']))
    print("\novershoot table (alive landings, closest first):")
    for r in alive[:12]:
        print(f"  L1={r['L1']} h1={r['h1']:2d} land f{r['at']} x24={r['x']} "
              f"(x={r['x'] >> 8 & 0xFF}, page {r['x'] >> 16}) s={r['s']:3d}"
              f"{' ON-LIP' if r['lip'] else ''}")

    hits = [(t, r['L1'], r['h1'], d, h2) for r in alive for (t, d, h2) in r['res'] if t]
    hits.sort()
    print(f"\ntriggers: {len(hits)} / {sum(len(r['res']) for r in alive)} second-arc variants")
    for t, L1, h1, d, h2 in hits[:10]:
        tag = "BETTER" if t < TAS_TRIG else ("same" if t == TAS_TRIG else "worse")
        print(f"  {tag}: trigger {t} (play {t - START}, {t - TAS_TRIG:+d}) "
              f"L1={L1} h1={h1} delay={d} h2={h2}")
    if not hits:
        print("  none")


if __name__ == "__main__":
    main()
