"""Where is 'pipe entry' for the 8-4 final room? Dump the transition frames.

Frame convention: movie frame i is the pad played while in state_at(i); RAM read
after i steps is state_at(i).
"""
import sys, os
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'tools'))
from search.nes import Emu, RAM as R  # noqa

ADDRS = dict(
    oper=R['OperMode'], ges=R['GameEngineSubroutine'], area=R['AreaPointer'],
    page=R['Player_PageLoc'], x=R['Player_X_Position'], xsub=R['Player_X_MoveForce'],
    xspeed=R['Player_X_Speed'], yhigh=R['Player_Y_HighPos'], y=R['Player_Y_Position'],
    yspeed=R['Player_Y_Speed'], st=R['Player_State'], cat=R['ChangeAreaTimer'],
    srt=R['ScreenRoutineTask'], stimer=R['ScreenTimer'], itc=R['IntervalTimerControl'],
    ec=R['FrameCounter'],
)


def main():
    from search import movie
    ps = movie.Movie.load().pads if hasattr(movie, 'Movie') else movie.tas_pads()
    lo, hi = 17390, 17630
    emu = Emu()
    out = []
    for i in range(hi + 1):
        st = bytes([emu.nes[a] for a in ADDRS.values()]) if i >= lo else None
        if i >= lo:
            x24 = st[3] * 65536 + st[4] * 256 + st[5]
            y = st[6] * 256 + st[7]
            out.append((i, ps[i], st, x24, y))
        if i < hi:
            emu.step(ps[i])
    names = list(ADDRS)
    print('frame  pad  ' + ' '.join(f'{n:>6}' for n in names) + '   x24      y')
    for i, pad, st, x24, y in out:
        print(f'{i:5d}   {pad:02x}  ' + ' '.join(f'{v:6d}' for v in st) + f' {x24:9d} {y:5d}')


if __name__ == '__main__':
    main()
