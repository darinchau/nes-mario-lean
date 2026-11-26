"""Frame propagation across the 8-4 room-4 -> room-5 (axe room) area change (handoff L2).

Question (notes/54 §L2): if a frame is gained or lost while travelling in 8-4's water
room (room 4), does it survive the side-pipe transition and reach the axe frame 1:1, or
is it absorbed by the (fixed-script) transition?

ROM machinery (.cache/smb.asm)
    $ddc6  foot-metatile collision with the sideways-pipe pieces ($6c bottom / $1f water
           pipe bottom) -> `PlyrPipe`: Player_SprAttrib |= $20, and
           `lda Player_X_Position / and #$0f / beq ChkGERtn` -- if x & 0x0F == 0 the
           timer is *not* set (it stays 0 and the next `dec` wraps it to $FF, a
           255-frame blackout); otherwise ChangeAreaTimer := AreaChangeTimerData[y]
           ($de03 = a0,34), y = 1 when ScreenLeft_PageLoc != 0, then GES := 2.
    $b206  SideExitPipeEntry: jsr EnterSidePipe; ldy #2; fall through
    $b20b  ChgAreaPipe: dec ChangeAreaTimer; while != 0, rts; at 0:
           AltEntranceControl := 2, DisableScreenFlag := 1, OperMode_Task := 0,
           Sprite0HitDetectFlag := 0.
    $b21f  EnterSidePipe: Player_X_Speed := 8 and AutoControlPlayer (SavedJoypad1Bits
           overwritten, `lda #$02 sta Left_Right_Buttons`) with the right button held
           until Player_X_Position & 0x0F == 0, then speed := 0, bits := 0.
    $b08d  IntroEntr (GES 7, castle entrance with PlayerEntranceCtrl 6/7 and
           SprAttr bit 5): the same EnterSidePipe + dec ChangeAreaTimer loop.
    $b09b  EntrMode2: MovePlayerYAxis by $ff (one pixel *up* per frame) until
           Player_Y_Position < $91.

So the transition is a fixed script: a countdown that is either 52 (normal) or 255
(pipe-collision glitch), concurrent with the alignment walk, then blackout, area load,
and a 96-frame vertical pipe exit.  The experiment measures whether anything in that
script depends on *when* room 4 was left.

Usage
    python tools/endgame/prop84.py trace          # per-frame trace, TAS, room-4 exit
    python tools/endgame/prop84.py prop           # insert/delete propagation grid
    python tools/endgame/prop84.py speed          # 256-pad sweep: is the water cap 24?
    python tools/endgame/prop84.py padscan        # 256 pads at a collision-adjacent frame
    python tools/endgame/prop84.py all
"""
import argparse
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)

import numpy as np  # noqa: E402

from tools.endgame import common as C  # noqa: E402
from tools.search import nes as N      # noqa: E402

R, L, D, U, ST, SEL, B, A = N.R, N.L, N.D, N.U, N.START, N.SELECT, N.B, N.A

DISABLE_SCREEN = 0x0774
PLAYER_STATE_DEATH = 0x0B          # KillPlayer ($d961) sets GES/state to $0b

# TAS anchors (measured; the first four are the TAS's own values)
BASE_F0 = 17400        # savestate the perturbation grid starts from (room 4, water)
BASE_COLL = 17415      # TAS: first frame with GameEngineSubroutine == 2 in room 4
BASE_WALKEND = 17438   # TAS: alignment walk finished (Player_X_Speed := 0)
BASE_BLACK = 17467     # TAS: DisableScreenFlag set (ChangeAreaTimer hit 0)
BASE_LOAD = 17493      # TAS: axe room resident (GES 7, x24 != 0)
BASE_CTRL = 17589      # TAS: first frame in the axe room with GES == 8
# `OperMode == 2` is first visible in the *state* of frame 17867 (the axe is touched
# while playing pad 17866, which the repo calls AXE_FRAME = 17866; notes/47 line 13).
BASE_AXE = 17867

SCAN_LO, SCAN_HI = 16700, 17867
WINDOW = None
PADS = None


def pads():
    global PADS
    if PADS is None:
        PADS = C.pads()
    return PADS


def win():
    global WINDOW
    if WINDOW is None:
        WINDOW = C.window(SCAN_LO, SCAN_HI)
    return WINDOW


def x24(st):
    ram = C.ram_of(st)
    return (int(ram[0x6D]) << 16) | (int(ram[0x86]) << 8) | int(ram[0x0400])


# bytes that are counters/timers and are *expected* to differ between two states
# reached at different movie frames
COUNTERS = ([0x0009, 0x077F, 0x06DE, 0x0795, 0x0796]
            + list(range(0x0780, 0x0791)) + [0x07A0, 0x07A1])


def ram_diff(a, b):
    """RAM addresses where two savestates differ."""
    ra, rb = C.ram_of(a), C.ram_of(b)
    return [i for i in range(len(ra)) if ra[i] != rb[i]]


def sstate_diff_outside_ram(a, b):
    lo, hi = N.RAM_OFF, N.RAM_OFF + N.RAM_LEN
    return not (np.array_equal(a[:lo], b[:lo]) and np.array_equal(a[hi:], b[hi:]))


def tail_of(ps, f0, extra=400):
    tl = list(ps[f0:])
    if len(tl) < extra:
        tl += [0] * (extra - len(tl))
    return tl


# ---------------------------------------------------------------------------
# one replay of a pad tail from a savestate, recording every transition marker
# ---------------------------------------------------------------------------
def run(st0, f0, tail, cap, align=False):
    """Replay `tail` from `st0` (== state_at(f0)); tail[k] is the pad at frame f0+k.

    With `align=True`, once the axe room is entered (GES 8) the pad stream switches
    to the *TAS* pads from `BASE_CTRL` onward, follow-the-gap style: this isolates the
    question "does the entry time shift propagate to the axe?" from the separate fact
    that the final room's A-mashings are phase-sensitive.
    """
    ps = PADS
    emu = N.Emu()
    emu.load(st0)
    lives0 = int(C.ram_of(st0)[0x075A])
    out = dict(f0=f0, t_coll=None, coll_timer=None, coll_x=None, coll_phase=None,
               pre_phase=None, t_walkend=None, t_black=None, t_load=None,
               t_ctrl=None, t_axe=None, died=None, ctrl_state=None, load_state=None,
               axe_state=None, nsteps=0, t_axe_al=None, ctrl_ram=None)
    prev_x = int(C.ram_of(st0)[0x86])
    prev_ges = None
    for k in range(cap):
        f = f0 + k
        st = emu.save()
        ram = C.ram_of(st)
        t = C.trace(st)
        if out['t_coll'] is None and t['ges'] == 2:
            # the collision was detected while playing the previous frame's pad
            out['t_coll'] = f
            out['coll_timer'] = t['changeareatimer']
            out['coll_x'] = t['x']
            out['coll_phase'] = t['x'] & 0x0F
            out['pre_phase'] = prev_x & 0x0F
        if (out['t_coll'] is not None and out['t_walkend'] is None
                and t['xspeed'] == 0):
            out['t_walkend'] = f
        if out['t_black'] is None and int(ram[DISABLE_SCREEN]) != 0:
            out['t_black'] = f
        if out['t_load'] is None and out['t_black'] is not None and t['ges'] == 7:
            out['t_load'] = f
            out['load_state'] = st
        if (out['t_ctrl'] is None and out['t_load'] is not None and t['ges'] == 8):
            out['t_ctrl'] = f
            out['ctrl_state'] = st
            out['ctrl_ram'] = bytes(ram)
        if out['t_axe'] is None and C.is_axe(st):
            out['t_axe'] = f
            out['axe_state'] = st
        if out['died'] is None and (t['state'] == PLAYER_STATE_DEATH
                                    or t['lives'] < lives0):
            out['died'] = f
        out['nsteps'] = k + 1
        prev_x, prev_ges = t['x'], t['ges']
        if out['t_axe'] is not None or out['died'] is not None:
            break
        pad = tail[k] if k < len(tail) else 0
        if align and out['t_ctrl'] is not None and f >= out['t_ctrl']:
            j = BASE_CTRL + (f - out['t_ctrl'])
            pad = ps[j] if j < len(ps) else 0
        emu.step(pad)
    return out


def shifts(r):
    g = lambda a, b: None if a is None else a - b  # noqa: E731
    return (g(r['t_coll'], BASE_COLL), g(r['t_ctrl'], BASE_CTRL),
            g(r['t_axe'], BASE_AXE))


# ---------------------------------------------------------------------------
# 1. per-frame trace of the unmodified TAS around the room-4 exit
# ---------------------------------------------------------------------------
def cmd_trace(args):
    w, ps = win(), C.pads()
    print('| frame | pad | x24 | dx24 | x | mf | xspeed | state | y | $06DE | area | '
          'oper | $0774 | GES |')
    print('|---|---|---|---|---|---|---|---|---|---|---|---|---|---|')
    prev = None
    for f in range(args.lo, args.hi + 1):
        st = w[f]
        t = C.trace(st)
        dis = int(C.ram_of(st)[DISABLE_SCREEN])
        d = '' if prev is None else str(t['x24'] - prev)
        prev = t['x24']
        print('| %d | %02x | %d | %s | %d | %d | %d | %d | %d | %d | %d | %d | %d | %d |' % (
            f, ps[f], t['x24'], d, t['x'], t['xsub'], t['xspeed'], t['state'],
            t['y'], t['changeareatimer'], t['area'], t['oper'], dis, t['ges']))


# ---------------------------------------------------------------------------
# 2. propagation grid: insert / delete one frame of pad input in room 4
# ---------------------------------------------------------------------------
def cmd_prop(args):
    w, ps = win(), pads()
    base = run(w[BASE_F0], BASE_F0, tail_of(ps, BASE_F0), BASE_AXE - BASE_F0 + 2)
    assert base['t_axe'] is not None, 'baseline must reach the axe'
    print('# baseline from f0=%d (TAS tail): coll=%s(tmr %s, x %s, pre-phase %s) '
          'walkend=%s black=%s load=%s ctrl=%s axe=%s died=%s nsteps=%d'
          % (BASE_F0, base['t_coll'], base['coll_timer'], base['coll_x'],
             base['pre_phase'], base['t_walkend'], base['t_black'], base['t_load'],
             base['t_ctrl'], base['t_axe'], base['died'], base['nsteps']))
    ref_ctrl = base['ctrl_state']
    rows = []

    def go(tag, f0, mutate, align=False):
        st0 = w[f0]
        tl = tail_of(ps, f0)
        mutate(tl)
        cap = min(BASE_AXE - f0 + 1 + args.slack, len(tl))
        r = run(st0, f0, tl, cap, align=align)
        sc, sn, sa = shifts(r)
        d = dict(tag=tag, f0=f0, **{k: r[k] for k in
                                    ('t_coll', 'coll_timer', 'pre_phase', 't_walkend',
                                     't_black', 't_load', 't_ctrl', 't_axe', 'died')},
                 s_coll=sc, s_ctrl=sn, s_axe=sa, t_axe_al=r['t_axe_al'])
        if r['ctrl_state'] is not None:
            dd = ram_diff(ref_ctrl, r['ctrl_state'])
            d['diff_n'] = len(dd)
            d['diff_ctr'] = [a for a in dd if a in COUNTERS]
            d['diff_nonctr'] = [a for a in dd if a not in COUNTERS]
            d['diff_outside_ram'] = sstate_diff_outside_ram(ref_ctrl, r['ctrl_state'])
        else:
            d['diff_n'] = d['diff_ctr'] = d['diff_nonctr'] = None
            d['diff_outside_ram'] = None
        rows.append(d)
        print('%s\n   coll=%s(%+s) tmr=%s prephase=%s walkend=%s black=%s load=%s '
              'ctrl=%s(%+s) axe=%s(%+s) died=%s | entry-state diff: %s bytes '
              '(%s counters), non-counter %s, outside-RAM differ %s'
              % (tag, d['t_coll'], d['s_coll'], d['coll_timer'], d['pre_phase'],
                 d['t_walkend'], d['t_black'], d['t_load'], d['t_ctrl'], d['s_ctrl'],
                 d['t_axe'], d['s_axe'], d['died'], d['diff_n'],
                 (len(d['diff_ctr']) if d['diff_ctr'] is not None else None),
                 ([hex(a) for a in d['diff_nonctr'][:10]]
                  if d['diff_nonctr'] is not None else None), d['diff_outside_ram']))
        return d

    # delete one pad (tail shifted left = one frame less input in room 4)
    for f0 in args.frames:
        for d in range(args.nd):
            def dele(tl, d=d):
                del tl[d]
            go('del@%d+%d' % (f0, d), f0, dele)
    # insert one pad (tail shifted right = one frame more input in room 4)
    for f0 in args.frames:
        for d in range(args.nd):
            def ins(tl, d=d):
                tl.insert(d, tl[d])
            go('ins@%d+%d' % (f0, d), f0, ins)
    # same grid, but with the final room re-aligned to the TAS (see run()): the axe
    # frame must then be `TAS axe + (ctrl shift)` if the propagation is 1:1.
    for f0 in args.frames:
        for d in range(args.nd):
            def dele(tl, d=d):
                del tl[d]

            def ins(tl, d=d):
                tl.insert(d, tl[d])
            for nm, mut in (('del', dele), ('ins', ins)):
                st0 = w[f0]
                tl = tail_of(ps, f0)
                mut(tl)
                cap = min(BASE_AXE - f0 + 1 + 4 * args.slack, len(tl) + 200)
                r = run(st0, f0, tl, cap, align=True)
                sc, sn, sa = shifts(r)
                d2 = dict(tag='%s@%d+%d/aligned' % (nm, f0, d), t_coll=r['t_coll'],
                          coll_timer=r['coll_timer'], pre_phase=r['pre_phase'],
                          t_walkend=r['t_walkend'], t_black=r['t_black'],
                          t_load=r['t_load'], t_ctrl=r['t_ctrl'], t_axe=r['t_axe'],
                          died=r['died'], s_coll=sc, s_ctrl=sn, s_axe=None,
                          t_axe_al=r['t_axe_al'])
                rows.append(d2)
                print('%s: coll=%s(%+s) tmr=%s pre=%s walkend=%s black=%s load=%s '
                      'ctrl=%s(%+s) axe_aligned=%s(%s) died=%s'
                      % (d2['tag'], r['t_coll'], sc, r['coll_timer'], r['pre_phase'],
                         r['t_walkend'], r['t_black'], r['t_load'], r['t_ctrl'], sn,
                         r['t_axe'], (None if r['t_axe'] is None
                                      else r['t_axe'] - BASE_AXE), r['died']))
    # post-collision pad independence: from BASE_COLL, replace the whole tail
    if args.post:
        for tag, val in (('post.zero', 0x00), ('post.right', 0x01),
                         ('post.down', 0x04), ('post.A', 0x80),
                         ('post.LR', 0x03), ('post.UDLR', 0x0F)):
            r = run(w[BASE_COLL], BASE_COLL, [val] * 500, 500)
            sc, sn, sa = shifts(r)
            dd = (ram_diff(ref_ctrl, r['ctrl_state'])
                  if r['ctrl_state'] is not None else None)
            rows.append(dict(tag=tag, s_coll=sc, s_ctrl=sn, s_axe=sa,
                             t_coll=r['t_coll'], t_ctrl=r['t_ctrl'],
                             t_axe=r['t_axe'], died=r['died'],
                             diff_nonctr=([a for a in dd if a not in COUNTERS]
                                          if dd is not None else None)))
            print('%s const-pad %02x from %d: coll=%s walkend=%s black=%s load=%s '
                  'ctrl=%s(%+s) axe=%s(%+s) died=%s nonctr-diff=%s'
                  % (tag, val, BASE_COLL, r['t_coll'], r['t_walkend'], r['t_black'],
                     r['t_load'], r['t_ctrl'], sn, r['t_axe'], sa, r['died'],
                     (len([a for a in dd if a not in COUNTERS])
                      if dd is not None else None)))
    return base, rows


# ---------------------------------------------------------------------------
# 3. water speed cap: is |dx24| <= 384 (= 24 px per frame in 1/16 px) for all pads?
# ---------------------------------------------------------------------------
def cmd_speed(args):
    w = win()
    out = []
    print('# frame  max|dx24|  pad  dx24  max speed  min speed')
    for f in args.frames:
        st = w[f]
        x0 = x24(st)
        best = (0, None, 0, 255)
        for p in range(256):
            emu = N.Emu()
            emu.load(st)
            emu.step(p)
            st2 = emu.save()
            dd = x24(st2) - x0
            ram = C.ram_of(st2)
            sp = int(ram[0x57])
            if abs(dd) > abs(best[0]):
                best = (dd, p, sp, sp)
        print('%6d  %5d  %02x  %+5d  %3d  %3d' % ((f, abs(best[0])) + (best[1],
              best[0], best[2], best[3])))
        out.append((f, best))
    mx = max(abs(v[0]) for _, v in out)
    print('# max over %d frames x 256 pads: |dx24| = %d' % (len(out), mx))
    return out


# ---------------------------------------------------------------------------
# 4. 256-pad scan at collision-adjacent frames: which pads keep the pipe alive?
# ---------------------------------------------------------------------------
def cmd_padscan(args):
    w = win()
    for f in args.frames:
        st = w[f]
        groups = {}
        for p in range(256):
            emu = N.Emu()
            emu.load(st)
            coll = None
            ph = None
            tmr = None
            for k in range(args.horizon):
                s = emu.save()
                t = C.trace(s)
                if t['ges'] == 2:
                    coll, ph, tmr = f + k, t['x'] & 0x0F, t['changeareatimer']
                    break
                emu.step(p)
            groups.setdefault((None if coll is None else coll - f, ph, tmr),
                              []).append(p)
        n = sum(len(v) for k, v in groups.items() if k[0] is not None)
        print('frame %d (TAS pad %02x): %d/256 pads enter the pipe within %d frames'
              % (f, C.pads()[f], n, args.horizon))
        for k in sorted(groups, key=lambda k: (k[0] is None, k[0], k[1])):
            ps = groups[k]
            print('   coll+%s xphase=%s timer=%s : %3d pads  e.g. %s'
                  % (k[0], k[1], k[2], len(ps), ' '.join('%02x' % p for p in ps[:10])))


def cmd_prng(args):
    """Why the TAS's room-5 pad sequence does not survive a 1-frame shift.

    A *diagnostic* poke (never part of a search): copy the 7 pseudo-random bytes
    $07a7-$07ad from the TAS's room-5 entry into the shifted entry and see whether the
    final room then replays identically.  If it does, the carried difference is the
    PRNG phase, not the player state.
    """
    w, ps = win(), pads()
    ext = ps + [0] * 400
    base = run(w[BASE_F0], BASE_F0, tail_of(ps, BASE_F0), 700, align=True)
    tl = tail_of(ps, BASE_F0)
    tl.insert(0, tl[0])
    ins = run(w[BASE_F0], BASE_F0, tl, 700, align=True)
    print('TAS      ctrl=%s axe_state=%s dead=%s' % (base['t_ctrl'], base['t_axe'],
                                                     base['died']))
    print('+1 entry ctrl=%s axe_state=%s dead=%s' % (ins['t_ctrl'], ins['t_axe'],
                                                     ins['died']))
    ra, rb = C.ram_of(base['ctrl_state']), C.ram_of(ins['ctrl_state'])
    dd = [(hex(i), int(ra[i]), int(rb[i])) for i in range(len(ra)) if ra[i] != rb[i]]
    print('entry RAM diff (TAS vs +1): %s' % dd)

    def play(st, tag):
        emu = N.Emu()
        emu.load(st)
        traj = []
        axe = dead = None
        for i in range(400):
            s = emu.save()
            t = C.trace(s)
            traj.append((t['x24'], t['y'], t['xspeed'], t['state'], t['ges']))
            if C.is_axe(s):
                axe = i
                break
            if t['state'] == 0x0B:
                dead = i
                break
            emu.step(ext[BASE_CTRL + i])
        return tag, traj, axe, dead

    t0, tr0, a0, d0 = play(base['ctrl_state'], 'TAS')
    t1, tr1, a1, d1 = play(ins['ctrl_state'], '+1 raw')
    st = ins['ctrl_state'].copy()
    for adr in range(0x07a7, 0x07ae):
        st[N.RAM_OFF + adr] = ra[adr]
    t2, tr2, a2, d2 = play(st, '+1 + TAS PRNG')
    first = next((k for k in range(min(len(tr0), len(tr1)))
                  if tr0[k] != tr1[k]), None)
    first2 = next((k for k in range(min(len(tr0), len(tr2)))
                   if tr0[k] != tr2[k]), None)
    print('axes (frames after the entry frame): TAS=%s  +1 raw=%s  +1+TAS PRNG=%s'
          % (a0, a1, a2))
    print('first divergence vs TAS:  +1 raw k=%s (%s)   +1+TAS PRNG k=%s'
          % (first, ('death' if d1 is not None else ''), first2))
    print('TAS prng bytes $07a7-$07ad = %s' % bytes(ra[0x07a7:0x07ae]).hex())
    return base, ins, (a0, a1, a2, first, first2, d1)


def cmd_replay(args):
    """Replay the TAS tail from a room-4 savestate and compare *every* byte of the
    live savestate with the cached window state, frame by frame (the step that makes
    the propagation grid sound: a modified tail is only comparable to the TAS if the
    unmodified tail lands on the oracle's own states).
    """
    w, ps = win(), pads()
    f0, f1 = args.lo, args.hi
    st0 = w[f0]
    emu = N.Emu()
    emu.load(st0)
    worst, firstbad = 0, None
    for fr in range(f0, f1):
        emu.step(ps[fr])
        got = emu.save()
        want = w[fr + 1]
        if len(got) != len(want):
            print('savestate length %d != window %d' % (len(got), len(want)))
            return False
        nd = int(np.count_nonzero(got != want))
        worst = max(worst, nd)
        if nd and firstbad is None:
            diff = np.nonzero(got != want)[0]
            firstbad = (fr + 1, int(nd), diff[:8].tolist())
    ok = firstbad is None
    print('replay %d..%d from the TAS tail: %s (worst diff %d byte(s)%s)' % (
        f0, f1, 'byte-identical to the cached window' if ok else 'DIVERGED',
        worst, '' if ok else ', first at frame %d: %s' % (firstbad[0], firstbad[2])))
    return ok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', nargs='?', default='all',
                    choices=['trace', 'prop', 'speed', 'padscan', 'prng', 'replay', 'all'])
    ap.add_argument('--lo', type=int, default=17390)
    ap.add_argument('--hi', type=int, default=17550)
    ap.add_argument('--frames', type=int, nargs='*')
    ap.add_argument('--nd', type=int, default=4)
    ap.add_argument('--slack', type=int, default=40)
    ap.add_argument('--horizon', type=int, default=3)
    ap.add_argument('--no-post', dest='post', action='store_false')
    args = ap.parse_args()
    if args.frames is None:
        args.frames = [17300, 17400, 17408, 17412]
    if args.cmd in ('trace', 'all'):
        cmd_trace(args)
    if args.cmd in ('prop', 'all'):
        cmd_prop(args)
    if args.cmd in ('speed', 'all'):
        cmd_speed(args)
    if args.cmd in ('padscan', 'all'):
        cmd_padscan(args)
    if args.cmd in ('prng', 'all'):
        cmd_prng(args)
    if args.cmd in ('replay', 'all'):
        if not cmd_replay(args):
            raise SystemExit(1)


if __name__ == '__main__':
    main()
