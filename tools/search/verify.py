"""Gate G1: the harness reproduces the TAS objective, and a spliced movie round-trips.

    python tools/search/verify.py

Checks
  1. replay `happylee_4m54_032_official.fm2` -> control start 195, axe 17866,
     objective 17671 (notes/30).
  2. write the movie back out through `movie.Movie.write` + `write_pads`, re-read both
     and confirm the frame count / header lines / pads are unchanged.
  3. replay the *written* FM2 and compare the per-frame 2 KiB RAM dump against the
     dump of the original pads: must be byte-identical (this is the "splice the TAS's
     own inputs back in and get identical RAM" requirement).
"""
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

from search import harness as H          # noqa: E402
from search import movie as M            # noqa: E402
from search import nes as N              # noqa: E402
from search import trace as T            # noqa: E402

OUT = os.path.join(N.ROOT, '.cache')


def main():
    ok = True
    pads = M.tas_pads()
    print('TAS frames:', len(pads))

    # 1. objective
    r = H.movie_objective(pads)
    print('replay: control_start=%s axe=%s objective=%s' % (
        r['control_start'], r['axe'], r['objective']))
    g1a = (r['control_start'] == H.TAS_CONTROL_START and r['axe'] == H.TAS_AXE_FRAME
           and r['objective'] == H.TAS_OBJECTIVE)
    print('G1a objective == %d: %s' % (H.TAS_OBJECTIVE, 'PASS' if g1a else 'FAIL'))
    ok &= g1a

    # 2. write / read round trip
    mv = M.Movie.load(N.FM2)
    path_fm2 = os.path.join(OUT, 'g1_roundtrip.fm2')
    path_pads = os.path.join(OUT, 'g1_roundtrip.pads')
    mv.write(path_fm2)
    mv.write_pads(path_pads)
    mv2 = M.Movie.load(path_fm2)
    pads2 = M.read_pads(path_pads)
    same_header = [l.rstrip('\r\n') for l in mv.header] == [l.rstrip('\r\n') for l in mv2.header]
    same_pads = list(pads2) == pads and mv2.pads == pads
    g1b = same_header and same_pads and len(mv2) == len(pads)
    print('G1b FM2 round trip (header %s, pads %s, frames %d/%d): %s' % (
        same_header, same_pads, len(mv2), len(pads), 'PASS' if g1b else 'FAIL'))
    ok &= g1b

    # 3. RAM identity of the written movie vs the original pads
    ram_a = H.dump_ram(pads)
    ram_b = H.dump_ram(pads2)
    g1c = ram_a == ram_b and len(ram_a) == len(pads) * 2048
    print('G1c RAM dump identical for %d frames (%d KiB): %s' % (
        len(pads), len(ram_a) // 1024, 'PASS' if g1c else 'FAIL'))
    ok &= g1c

    # 4. splice the TAS's own inputs back in (replacement, identical length) and replay
    new_pads = mv.spliced(0, list(pads)).pads
    ram_c = H.dump_ram(new_pads)
    r2 = H.movie_objective(new_pads)
    g1d = ram_c == ram_a and (r2['control_start'], r2['axe']) == (H.TAS_CONTROL_START, H.TAS_AXE_FRAME)
    print('G1d spliced(self) replay: control_start=%s axe=%s RAM identical=%s: %s' % (
        r2['control_start'], r2['axe'], ram_c == ram_a, 'PASS' if g1d else 'FAIL'))
    ok &= g1d

    print('\nG1:', 'PASS' if ok else 'FAIL')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
