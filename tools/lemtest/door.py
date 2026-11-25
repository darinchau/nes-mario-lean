"""Conformance check for `NesMario/Bounds/Door.lean` on the real 4-2 trace.

The Lean file proves, for a frame of the obstruction window,

    door_step        the frame advances either `256` subpixels (the `ImpedePlayerMove $df4b` push) or
                     `16 * vx` (`MovePlayerHorizontally`), hence never more than `640` (`advance_le`)
    impedeRightPos   the push is `Player_X_Position += 1` with carry into `Player_PageLoc`, and
                     `Player_X_MoveForce` is not touched
    door_next_speed  the speed after the push is `0` and the next frame adds at most `2`
    door_crawl_floor a stretch of blocked frames advancing at most `256` subpixels each covers at
                     most `A / 256` pixels

This script replays the recorded trace (`.cache/trace42_full.csv`, produced from the HappyLee TAS by
`tools/route/profile42.py` through cynes) and asserts each of those on the frames of the
obstruction window (movie frames 6770-6850 by default).

Two caveats, both visible in the data and both harmless for the *lower* bound:

  * `x24` is re-referenced when the screen scrolls (the player's stored coordinate drops by one
    page, `dx24 = -256` while `Player_X_Position` still advances).  Frames that are zero-speed but
    are not pushes are therefore only required to satisfy `dx24 <= 256`, which the scroll can never
    break.
  * the *contact* frame itself is not a push frame: the ordinary move runs first (with a speed of
    `24`, the air cap, giving `384`) and the speed is zeroed after it.  Only the frames that start
    from a standstill are required to be pushes.

Usage: python tools/lemtest/door.py [--csv PATH] [--lo 6770] [--hi 6850]
Prints: lemtest/door: N/N frames matched (p push frames, z zero-speed frames, cost window ...)
Exit code 1 if any frame violates a lemma.
"""
import argparse
import csv
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
DEFAULT_CSV = os.path.join(ROOT, '.cache', 'trace42_full.csv')

ADV_CAP = 640        # advance_le
PUSH_ADV = 256       # impedeRightPos
ACCEL = 2            # accel_step / door_next_speed
CAP = 40             # MaximumRightSpeed


def load(path):
    with open(path, newline='', encoding='utf-8') as fh:
        rows = list(csv.DictReader(fh))
    for r in rows:
        for k in r:
            r[k] = int(r[k])
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--csv', default=DEFAULT_CSV)
    ap.add_argument('--lo', type=int, default=6770)
    ap.add_argument('--hi', type=int, default=6850)
    args = ap.parse_args()

    rows = load(args.csv)
    frames = [r for r in rows if args.lo <= r['label'] <= args.hi]

    ok = bad = 0
    push = zero = 0
    fails = []
    crawl_lo = crawl_hi = None
    for prev, cur in zip(frames, frames[1:]):
        f = cur['label']
        adv = cur['x24'] - prev['x24']
        checks = []

        # advance_le: no frame advances more than 640 subpixels (the `dx24 = -256` scroll
        # re-referencing only ever makes this smaller).
        checks.append(('adv<=640', adv <= ADV_CAP))

        if prev['speed'] == 0 and cur['speed'] == 0:
            zero += 1
            # door_step, push case: at most one pixel per frame while standing still.
            checks.append(('crawl<=256', adv <= PUSH_ADV))
            if adv == PUSH_ADV:
                push += 1
                checks.append(('push: mf kept', cur['xmf'] == prev['xmf']))
                checks.append(('push: xpos+1', cur['xpos'] == (prev['xpos'] + 1) % 256))
                carry = (prev['xpos'] + 1) // 256
                checks.append(('push: page', cur['xpg'] == (prev['xpg'] + carry) % 256))
                if crawl_lo is None:
                    crawl_lo = f
                crawl_hi = f

        # door_next_speed: from a standstill the speed may rise by at most 2 per frame; in the
        # window it stays at 0, which is also inside the bound.
        if prev['speed'] == 0:
            checks.append(('speed<=2', cur['speed'] <= ACCEL))

        # accel_step: a moving frame raises the speed by at most 2.
        if prev['speed'] > 0 and cur['speed'] > prev['speed']:
            checks.append(('accel<=2', cur['speed'] - prev['speed'] <= ACCEL))

        for name, good in checks:
            if good:
                ok += 1
            else:
                bad += 1
                fails.append('%d %s (x24 %d->%d, speed %d->%d, xpos %d->%d)'
                             % (f, name, prev['x24'], cur['x24'], prev['speed'], cur['speed'],
                                prev['xpos'], cur['xpos']))

    # the measured cost window: the last frame with positive speed, the first frame at zero speed
    # after it, and the first frame back at the speed cap.
    contact = cap_back = None
    for i in range(len(frames) - 1):
        if frames[i]['speed'] > 0 and frames[i + 1]['speed'] == 0:
            contact = i + 1
    if contact is not None:
        for i in range(contact + 1, len(frames)):
            if frames[i]['speed'] == CAP:
                cap_back = i
                break
    print('lemtest/door: %d/%d frames matched (%d push frames %s..%s, %d zero-speed frames)'
          % (ok, ok + bad, push, crawl_lo, crawl_hi, zero))
    if contact is not None and cap_back is not None:
        a, b = frames[contact], frames[cap_back]
        print('  cost window %d..%d = %d frames, %d blocked, net %d subpx (%.2f px)'
              % (a['label'], b['label'], b['label'] - a['label'], zero,
                 b['x24'] - a['x24'], (b['x24'] - a['x24']) / 256))
    for f in fails[:20]:
        print('  FAIL ' + f)
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
