"""Slack profile of the 4-2 controlled legs: where do the frames actually go?

For each 4-2 segment phase (split at World/Level/Area/OperMode/GES changes) print frames, dx,
mean/max |vx|, count of frames below the speed cap (`slow`), and frames with no horizontal
advance at all (`stuck`).  A frame at |vx| < 40 costs (40 - |v|) / 40 * 2.5 px of distance, i.e.
it is *candidate* slack: nothing proves it is avoidable, but every such frame is where a real
gain would have to come from.

Usage: python tools/route/profile42.py [--csv .cache/trace42_full.csv] [--win 20]
"""
import argparse
import csv
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

CAP = 40           # MaxRightXSpd, the horizontal speed cap (advance = 16*speed subpixels)


def load(path):
    with open(path, newline='', encoding='utf-8') as fh:
        rows = list(csv.DictReader(fh))
    for r in rows:
        for k in r:
            r[k] = int(r[k])
    return rows


def phases(rows):
    out = []
    for r in rows:
        key = (r['W'], r['L'], r['A'], r['OperMode'], r['GES'])
        if not out or out[-1]['key'] != key:
            out.append(dict(key=key, rows=[], label=r['label']))
        out[-1]['rows'].append(r)
    return out


def profile(rs, win):
    """Print windowed profile for a phase; return (frames, dx, slow, stuck)."""
    n = len(rs)
    dx = rs[-1]['x24'] - rs[0]['x24']
    slow = sum(1 for r in rs if abs(r['speed']) < CAP)
    stuck = sum(1 for a, b in zip(rs, rs[1:]) if b['x24'] == a['x24'])
    print(f"  frames {rs[0]['label']}..{rs[-1]['label']} n={n} dx={dx / 256:8.2f}px "
          f"mean|v|={sum(abs(r['speed']) for r in rs) / n:5.1f} "
          f"max|v|={max(abs(r['speed']) for r in rs):3d} slow={slow:3d} stuck={stuck:3d} "
          f"jump={sum(1 for r in rs if r['state'] != 0):3d}")
    for i in range(0, n - 1, win):
        w = rs[i:i + win]
        if len(w) < 2:
            break
        d = (w[-1]['x24'] - w[0]['x24']) / 256
        print(f"    f{w[0]['label']:5d} x{w[0]['x24'] / 256:7.1f} dx{d:6.1f} "
              f"v[{min(r['speed'] for r in w):4d},{max(r['speed'] for r in w):4d}] "
              f"y[{min(r['y24'] // 256 % 240 for r in w):3d},{max(r['y24'] // 256 % 240 for r in w):3d}] "
              f"st{'/'.join(str(r['state']) for r in w[:1])} "
              f"slow={sum(1 for r in w if abs(r['speed']) < CAP):2d}")
    return n, dx, slow, stuck


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--csv', default=os.path.join(os.path.dirname(_HERE), '..', '.cache',
                                                  'trace42_full.csv'))
    ap.add_argument('--win', type=int, default=20)
    args = ap.parse_args()
    rows = load(args.csv)
    print(f"{len(rows)} rows from {rows[0]['label']}..{rows[-1]['label']}")
    tot = 0
    for p in phases(rows):
        k = p['key']
        print(f"\n=== W{k[0]}-{k[1]} area{k[2]} mode{k[3]} ges{k[4]} ===")
        n, dx, slow, stuck = profile(p['rows'], args.win)
        tot += n
    print(f"\ntotal {tot}")


if __name__ == '__main__':
    main()
