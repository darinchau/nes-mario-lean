"""Apply mutation(s) found by `explore.py` to the full TAS movie and re-measure the
whole-run objective (cynes, from power-on, no savestates).

  # apply one explicit mutation (frame:padbyte), write .fm2/.pads, measure
  python tools/route/apply.py --pick 17432:0x81

  # take the best (earliest event) candidate from an explore JSON
  python tools/route/apply.py --json .cache/route_explore_8_4_turn.json --n 3

Output: `<out>.pads` (1 byte/frame, the format `nesmario replay` wants), `<out>.fm2`
(a valid FM2 for external emulators), and a whole-run measurement:

  controlStart frames (OperMode 1 / Task 3 / GES 8), axe frame (OperMode 2),
  objective = axe - controlStart[0], delta vs the HappyLee baseline.

Note: byte values are decimal unless prefixed with 0x.
"""
import argparse
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, 'tools'))

from search import nes as N                     # noqa: E402
from search import movie as M                  # noqa: E402
from search import verify as V                 # noqa: E402


def measure(pads, cap=None):
    """Full run from power-on: (controlStart edges, axe_frame).

    `controlStart` (OperMode 1 / OperMode_Task 3 / GameEngineSubroutine 8) holds for
    a run of frames at the start of every area, so only the first frame of each
    maximal run is reported (the +1 is the state-after-i-steps convention).
    """
    emu = N.Emu(N.ROM)
    n = emu.nes
    cs = []
    axe = None
    in_run = False
    for i in range(len(pads) if cap is None else min(cap, len(pads))):
        emu.step(int(pads[i]))
        om = int(n[N.RAM['OperMode']])
        if om == 2:
            axe = i + 1
            break
        ok = (om == 1 and int(n[N.RAM['OperMode_Task']]) == 3
              and int(n[N.RAM['GameEngineSubroutine']]) == 8)
        if ok and not in_run:
            cs.append(i + 1)
        in_run = ok
    return cs, axe


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--pick', action='append', default=None,
                    help='frame:padbyte mutation (repeatable)')
    ap.add_argument('--json', default=None, help='explore.py output to pick from')
    ap.add_argument('--n', type=int, default=1, help='how many best rows to take')
    ap.add_argument('--out', default=None)
    ap.add_argument('--len', type=int, default=None, help='truncate the movie')
    args = ap.parse_args()

    mov = M.Movie.load()
    base = M.tas_pads()

    muts = []
    if args.json:
        with open(args.json) as f:
            d = json.load(f)
        res = [r for r in d['results'] if r['event'] is not None]
        res.sort(key=lambda r: (r['event'], r['f']))
        muts = [(r['f'], r['alt']) for r in res[:args.n]]
        print('base event (from %s) %s' % (d.get('bucket'), d.get('base_event')))
    if args.pick:
        muts += [(int(a.split(':')[0]), int(a.split(':')[1], 0)) for a in args.pick]
    if not muts:
        print('nothing to apply')
        return 1

    pads = base.copy()
    for f, alt in muts:
        print('mutate frame %d: 0x%02x -> 0x%02x' % (f, pads[f], alt))
        pads[f] = alt
    if args.len:
        pads = pads[:args.len]

    cs, axe = measure(pads)
    cs0, axe0 = measure(base)
    print('baseline: ctrl %s axe %s obj %s' % (
        cs0, axe0, (axe0 - cs0[0]) if axe0 else None))
    print('candidate: ctrl %s axe %s obj %s' % (
        cs, axe, (axe - cs[0]) if axe else None))
    if cs and axe:
        obj, base_obj = axe - cs[0], axe0 - cs0[0]
        print('objective %d vs %d  ->  %+d frames' % (obj, base_obj, obj - base_obj))

    out = args.out or os.path.join(ROOT, '.cache', 'cand')
    M.write_pads(out + '.pads', pads)
    if len(pads) == len(mov):
        mov.spliced(0, pads).write(out + '.fm2')
        print('wrote', out + '.pads', out + '.fm2')
    else:
        print('wrote', out + '.pads', '(movie truncated, no .fm2)')
    return 0


if __name__ == '__main__':
    sys.exit(main())
