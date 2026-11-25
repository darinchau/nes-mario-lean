"""Re-derive every quantitative claim in notes/55 from the live replay (no cached CSV).

Each claim in notes/55-l3-4-2-frame-budget.md is encoded below as EXPECTED and recomputed from a
fresh cynes replay of the TAS, so a rebase / ROM / harness change that invalidates a claim shows up
as FAIL.  Also re-derives the distance/acceleration bounds and the slack profile.

Usage: python tools/route/recheck55.py
"""
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))
sys.path.insert(0, _HERE)

from trace42 import trace, ROM  # noqa: E402

MOVIE = os.path.join(ROM, '..', 'happylee_4m54_032_official.fm2')

# ---------------------------------------------------------------- claims from notes/55
EXPECTED = {
    'total_frames': 1681,          # 6043..7723 inclusive
    'commit_frame': 7723,          # first frame with WorldNumber == 7
    'forced_frames': 617,          # ROM-driven (loads, GES 7 entrances, pipe anims) + commit frame
    'controlled_frames': 1064,     # underground 588 + warp room 476
    # phase spans, (first, last) movie frames -- contiguous runs of (area key, GES)
    'phases': [
        ('4-1 endlevel tail', 6043, 6043, 1, 5),
        ('area1 load', 6044, 6206, 163, 0),
        ('area1 intro', 6207, 6540, 334, 7),
        ('side-pipe exit', 6541, 6542, 2, 7),
        ('area2 load', 6543, 6566, 24, 0),
        ('area2 entrance', 6567, 6583, 17, 7),
        ('underground ctrl', 6584, 7171, 588, 8),
        ('vertical pipe', 7172, 7221, 50, 3),
        ('warp load', 7222, 7245, 24, 0),
        ('warp entrance', 7246, 7246, 1, 7),
        ('warp ctrl', 7247, 7722, 476, 8),
        ('commit', 7723, 7723, 1, 3),
    ],
    # distance bounds: subpixel advance is 16*v per frame, |v| <= 40, v rises <= 2/frame from 0
    'underground_dmin_px': 1288,   # x 40 -> 1328 (left edge of the 32-px mouth minus half a box)
    'underground_bound': 525,
    'warp_travel_px': 1080.5,      # x 24 -> 958.4 -> 810.4, measured (conditional on the excursion)
    'warp_bound': 442,
    'underground_cap_frames': 456,  # frames at v == 40
}


def max_subpx(n):
    """Largest distance coverable in n frames from a standstill: sum 16*min(40, 2k)."""
    return sum(16 * min(40, 2 * k) for k in range(1, n + 1))


def bound_frames(px):
    """Smallest n with max_subpx(n) >= px*256."""
    n = 1
    while max_subpx(n) < px * 256:
        n += 1
    return n


def phases(rows):
    """Contiguous runs of (area key, GES) -- the segmentation used by the note's table."""
    out = []
    for r in rows:
        key = (r['W'], r['L'], r['A'], r['GES'])
        if not out or out[-1]['key'] != key:
            out.append({'key': key, 'rows': []})
        out[-1]['rows'].append(r)
    return out


def main():
    rows = trace(MOVIE, 6043, 7723)
    ok = True
    first, last = rows[0]['label'], rows[-1]['label']
    got = {'total_frames': last - first + 1}
    commit = [r['label'] for r in rows if r['W'] == 7]
    got['commit_frame'] = commit[0] if commit else None

    # frame and byte-level phase classification: GES 8 == player control
    ctrl = sum(1 for r in rows if r['GES'] == 8)
    got['controlled_frames'] = ctrl
    got['forced_frames'] = got['total_frames'] - ctrl
    print(f"{'claim':<22} {'expected':>9} {'actual':>7}  verdict")
    for k in ('total_frames', 'commit_frame', 'forced_frames', 'controlled_frames'):
        v = got[k] == EXPECTED[k]
        ok &= v
        print(f'{k:<22} {EXPECTED[k]:>9} {got[k]:>7}  {"ok" if v else "FAIL"}')

    print('\nphase spans (note table):')
    ph = phases(rows)
    for (name, f0, f1, n, ges), p in zip(EXPECTED['phases'], ph):
        rs = p['rows']
        a = (rs[0]['label'], rs[-1]['label'], len(rs), rs[0]['GES'])
        e = (f0, f1, n, ges)
        v = a == e
        ok &= v
        print(f'  {name:<18} {str(e):<28} {str(a):<28} {"ok" if v else "FAIL"}')
    if len(ph) != len(EXPECTED['phases']):
        ok = False
        print(f'  FAIL: {len(ph)} phases, expected {len(EXPECTED["phases"])}')

    # distance / accel bounds vs measured travel
    under = [r for r in rows if 6584 <= r['label'] <= 7171]
    warp = [r for r in rows if 7247 <= r['label'] <= 7722]
    u_dx = (under[-1]['x24'] - under[0]['x24']) / 256
    w_up = max(r['x24'] for r in warp) / 256
    w_dx = (w_up - warp[0]['x24'] / 256) + (w_up - warp[-1]['x24'] / 256)
    cap_u = sum(1 for r in under if r['speed'] == 40)
    cap_w = sum(1 for r in warp if r['speed'] == 40)
    print('\ndistance / acceleration bound (16*v subpx per frame, v <= 40, dv <= 2):')
    for name, px_e, bnd_e, px_a, bnd_a in (
            ('underground', EXPECTED['underground_dmin_px'], EXPECTED['underground_bound'],
             EXPECTED['underground_dmin_px'], bound_frames(EXPECTED['underground_dmin_px'])),
            ('warp room', EXPECTED['warp_travel_px'], EXPECTED['warp_bound'],
             EXPECTED['warp_travel_px'], bound_frames(EXPECTED['warp_travel_px']))):
        v = bnd_a == bnd_e
        ok &= v
        print(f'  {name:<12} D {px_a:>5} px -> >= {bnd_a:>4} frames (note {bnd_e})  {"ok" if v else "FAIL"}')
    u_v = cap_u == EXPECTED['underground_cap_frames']
    ok &= u_v
    print(f'  underground travel measured {u_dx:>7.1f} px, frames at v=40: {cap_u} '
          f'(note {EXPECTED["underground_cap_frames"]})  {"ok" if u_v else "FAIL"}')
    print(f'  warp-room travel measured {w_dx:>7.1f} px, frames at v=40: {cap_w}')
    print(f'  TAS vs bound: underground {len(under)} vs {bound_frames(EXPECTED["underground_dmin_px"])} '
          f'(slack {len(under) - bound_frames(EXPECTED["underground_dmin_px"])}), '
          f'warp {len(warp)} vs {bound_frames(EXPECTED["warp_travel_px"])} '
          f'(slack {len(warp) - bound_frames(EXPECTED["warp_travel_px"])})')

    # slack profile of the underground leg: contiguous runs of sub-cap frames
    print('\nunderground sub-cap runs (|v| < 40):')
    run = []
    runs = []
    for r in under:
        if abs(r['speed']) < 40:
            run.append(r)
        elif run:
            runs.append(run)
            run = []
    if run:
        runs.append(run)
    for run in runs:
        vmin = min(r['speed'] for r in run)
        print(f'  frames {run[0]["label"]}..{run[-1]["label"]} ({len(run):>2} frames) '
              f'x {run[0]["x24"] / 256:>6.1f}..{run[-1]["x24"] / 256:>6.1f}  v {vmin}..{max(r["speed"] for r in run)}')

    print('\nALL CLAIMS OK' if ok else '\nSOME CLAIMS FAIL')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
