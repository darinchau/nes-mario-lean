"""L1 -- exact horizontal physics of the 8-4 final room (task L1, notes/54 section 2).

The ROM control flow, transcribed and validated frame-by-frame against the TAS
(see `notes/55-accel-abstraction.md`):

  PlayerMovementSubs $b329   CrouchingFlag; jsr PlayerPhysicsSub (-> X_Physics)
                             then JumpEngine -> state sub
  OnGroundStateSub  $b35a    GetPlayerAnimSpeed ($b58f, skid nullify), facing :=
                             L/R, ImposeFriction, MovePlayerHorizontally
  JumpSwimSub $b36d / FallingSub  ->  LRAir $b3ac: friction ONLY if L/R != 0,
                             facing frozen
  X_Physics $b51c            latches (MaximumRightSpeed, MaximumLeftSpeed,
                             FrictionAdderLow/High) from the *current* L/R and
                             the *previous* frame's facing / moving dir / xabs
  ImposeFriction $b5cc       add or subtract the 16-bit adder, clamp the high
                             byte to the cap (low byte kept)
  MovePlayerHorizontally     x24 += 16 * speed

Inputs are the frame's controller byte; `Left_Right_Buttons = pad & 3` (set in
HandleController before the physics runs).
"""
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.dirname(_HERE))
sys.path.insert(0, _HERE)

from common import CACHE, CTRL_17588, AXE_FRAME, pads, Emu  # noqa: E402

R, L, D, U = 0x01, 0x02, 0x04, 0x08
START, SELECT, B, A = 0x10, 0x20, 0x40, 0x80

# RAM symbols (`.cache/smb.asm` .eq lines)
F = dict(
    ges=0x000E, ab=0x000A, lr=0x000C, state=0x001D, facing=0x0033, movingdir=0x0045,
    speed=0x0057, page=0x006D, xpos=0x0086, xsub=0x0400, maxL=0x0450, maxR=0x0456,
    collide=0x0490, xabs=0x0700, fHigh=0x0701, fLow=0x0702, rspeed=0x0703,
    mforce=0x0705, rtmr=0x0783, area=0x074E, size=0x0754, chg=0x070B,
    crouch=0x0714, ud=0x000B, saved=0x06FC, override=0x0758, ypos=0x00CE,
    xscroll=0x06FF, vy=0x009F, ymf=0x0433, yhi=0x00B5, ydummy=0x0416,
    vf=0x0709, vfd=0x070A,
)

# physics tables (`$b440`, `$b443`, `$b446`, `$b447`)
MAX_LEFT = [0xD8, 0xE8, 0xF0]
MAX_RIGHT = [0x28, 0x18, 0x10, 0x0C]     # index 3 = `$b446`, reachable via GES == 7
FRICTION = [0xE4, 0x98, 0xD0]            # 228, 152, 208

ROOM_LO, ROOM_HI = CTRL_17588, AXE_FRAME + 1
THRESH_X24 = 1228032   # x >= 189 in page 18: `axeColumn_necessary` (NesMario/Endgame/Axe.lean)
ENTRY_X24 = 1062912
GAP = THRESH_X24 - ENTRY_X24
CSV = os.path.join(CACHE, 'endgame', 'accel_final.csv')
COLS = ['frame', 'pad', 'ges', 'state', 'area', 'lr', 'ab', 'rtmr', 'rspeed',
        'facing', 'movingdir', 'xabs', 'speed', 'mforce', 'x24', 'collide',
        'saved', 'override', 'ypos', 'ud', 'crouch',
        'yhi', 'vy', 'ymf', 'vf', 'vfd', 'ydummy',
        'p_speed', 'p_mforce', 'p_facing', 'p_movingdir', 'p_x24', 'p_lr',
        'p_state', 'p_saved', 'p_ud', 'p_collide',
        'p_ypos', 'p_vy', 'p_ymf', 'p_vf', 'p_yhi', 'p_footL', 'p_footR', 'p_footNyb']

GROUND, AIR, CLIMB = 'g', 'a', 'c'


def sign8(b):
    return b - 256 if b >= 128 else b


# ---------------------------------------------------------------------------
# emulator trace


def read(emu):
    n = emu.nes
    d = {k: int(n[a]) for k, a in F.items()}
    d['x24'] = d['page'] * 65536 + d['xpos'] * 256 + d['xsub']
    return d


def trace():
    ps = pads()
    emu = Emu()
    rows = []
    pre = None
    for f in range(ROOM_HI):
        if f >= ROOM_LO:
            pre = read(emu)
        emu.step(ps[f])
        if pre is not None:
            post = read(emu)
            pre['pad'] = ps[f]
            pre['post'] = post
            pre['frame'] = f
            rows.append(pre)
    return rows


def save_csv(rows, path=CSV):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as fh:
        fh.write(','.join(COLS) + '\n')
        for r in rows:
            p = r['post']
            vals = [r.get(c, 0) for c in COLS if not c.startswith('p_')]
            vals += [p['speed'], p['mforce'], p['facing'], p['movingdir'], p['x24'],
                     p['lr'], p['state'], p['saved'], p['ud'], p['collide'],
                     p['ypos'], p['vy'], p['ymf'], p['vf'], p['yhi'],
                     p['footL'], p['footR'], p['footNyb']]
            fh.write(','.join(str(v) for v in vals) + '\n')
    return path


def load_csv(path=CSV):
    import csv as _csv
    with open(path) as fh:
        return [{k: int(v) for k, v in row.items()} for row in _csv.DictReader(fh)]


def dump(rows, lo, hi, every=1):
    print('frame pad  ges st lr ab rtmr rs xabs  face md  speed mf    x24   dV  dx24')
    for r in rows:
        f = r.get('frame', ROOM_LO)
        if not (lo <= f <= hi) or (f - lo) % every:
            continue
        ps = r.get('p_speed', r['speed'])
        px = r.get('p_x24', r['x24'])
        print(f"{f} {r['pad']:3d}  {r['ges']:3d} {r['state']:2d} {r['lr']:2d}"
              f" {r['ab']:2d} {r['rtmr']:4d} {r['rspeed']:2d} {r['xabs']:4d}"
              f"  {r['facing']:4d} {r['movingdir']:2d} {sign8(r['speed']):5d}"
              f" {r['mforce']:3d} {r['x24']:8d} {sign8(ps) - sign8(r['speed']):4d}"
              f" {px - r['x24']:5d}")


def schedule(rows):
    """Per-frame mode from the trace's Player_State (0 ground, 1/2 air)."""
    return [CLIMB if r['state'] == 3 else (AIR if r['state'] else GROUND) for r in rows]


# ---------------------------------------------------------------------------
# the ROM map


def chk_rfast(xabs, rspeed):
    """`ChkRFast $b545` -> (y, FrictionData index)."""
    return 1, (2 if (rspeed != 0 or xabs >= 0x21) else 1)


def latch(mode, lr, b_btn, rtmr, xabs, rspeed, facing, md, ges, area):
    """`X_Physics $b51c`: the latched (maxR, maxL, adder, rtmr')."""
    if mode == GROUND:
        y = 1
        if area != 0:                              # dry land
            y = 0
            if lr == md:
                if b_btn:
                    rtmr = 10
                    y2 = 0
                elif rtmr != 0:
                    y2 = 0
                else:
                    y, y2 = chk_rfast(xabs, rspeed)
            else:
                y, y2 = chk_rfast(xabs, rspeed)
        else:
            y2 = 1
    else:
        if xabs >= 0x19:
            y, y2 = 0, 0
        else:
            y, y2 = chk_rfast(xabs, rspeed)
    maxL = MAX_LEFT[y]
    maxR = MAX_RIGHT[3] if ges == 7 else MAX_RIGHT[y]
    add = FRICTION[y2]
    if facing != md:
        add *= 2
    return maxR, maxL, add, rtmr


def apply(V, lr, add, maxR, maxL):
    """`ImposeFriction $b5cc` on V = speed*256 + moveforce."""
    s = V >> 8
    mf = V & 0xFF
    if lr == 0:                                   # brake against travel
        if s == 0:
            return V
        if s < 128:
            lr = 2
        else:
            lr = 1
    hi, lo = add >> 8, add & 0xFF
    if lr & 1:                                    # add (right)
        mf += lo
        s += hi + (mf >> 8)
        mf &= 0xFF
        s &= 0xFF
        if sign8(s) >= sign8(maxR):
            s = maxR & 0xFF
    else:                                         # subtract (left)
        mf -= lo
        s -= hi + (1 if mf < 0 else 0)
        mf &= 0xFF
        s &= 0xFF
        if sign8(s) < sign8(maxL):
            s = maxL & 0xFF
    return (s << 8) | mf


def frame(pre, state, pad, ges=8, area=3, ypos=0x80):
    """One frame: (V, facing, md, rtmr, rspeed) -> same, post-frame.

    `state` is the pre-frame Player_State (trace column).  A jump sets
    Player_State := 1 at `$b4b7`, *before* `X_Physics $b51c` and before the
    JumpEngine dispatch at `$b343`, so a ground jump frame runs the air rules
    (LRAir: facing frozen, friction only if L/R is held) and X_Physics already
    uses the air index.
    """
    V, facing, md, rtmr, rspeed = pre
    if ypos >= 0xD0:                              # $b0f9
        pad = 0
    lr = pad & 0x03
    jump = (pad & A) and state == 0               # ProcJumping $b4b7
    mode = GROUND if (state == 0 and not jump) else AIR
    if mode == GROUND and (pad & D) and lr:       # $b119
        lr = 0
    xabs = abs(sign8(V >> 8))
    maxR, maxL, add, rtmr2 = latch(mode, lr, pad & B, rtmr, xabs, rspeed,
                                   facing, md, ges, area)
    if mode == GROUND:
        # GetPlayerAnimSpeed $b58f
        if xabs >= 0x1C:
            rspeed = xabs                         # bcs SetRunSpd: A = xabs
        elif (pad & 0x7F) == 0:
            pass
        elif lr == md:
            rspeed = 0
        elif xabs < 0x0B:
            md = facing                           # ProcSkid $b5b3
            V = 0
        if lr:
            facing = lr                           # OnGroundStateSub $b361
        V = apply(V, lr, add, maxR, maxL)
    else:
        if lr:
            V = apply(V, lr, add, maxR, maxL)     # LRAir $b3ac
    s = sign8(V >> 8)
    if s > 0:                                     # ChkMoveDir $b141
        md = 1
    elif s < 0:
        md = 2
    rtmr = max(rtmr2 - 1, 0)                      # DecTimers over `Timers`
    return V, facing, md, rtmr, rspeed


def replay(rows, verbose=10):
    """Rebuild (speed, mforce, facing, movingdir) for every frame from the pads."""
    pre = ((rows[0]['speed'] << 8) | rows[0]['mforce'], rows[0]['facing'],
           rows[0]['movingdir'], rows[0]['rtmr'], rows[0]['rspeed'])
    bad = 0
    for r in rows:
        pre = frame(pre, r['state'], r['pad'], r['ges'], r['area'], r['ypos'])
        got = (pre[0] >> 8, pre[0] & 0xFF, pre[1], pre[2])
        want = (r['p_speed'], r['p_mforce'], r['p_facing'], r['p_movingdir'])
        if got != want:
            bad += 1
            if bad <= verbose:
                print(f"  frame {r.get('frame')}: got {got} want {want}"
                      f" (pad {r['pad']:02x} st {r['state']} ges {r['ges']})")
    print(f'replay: {len(rows) - bad}/{len(rows)} frames exact, {bad} mismatches')
    return len(rows) - bad


if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'check'
    if what == 'trace':
        rows = trace()
        print('saved', save_csv(rows), len(rows), 'rows')
    elif what == 'dump':
        lo = int(sys.argv[2]) if len(sys.argv) > 2 else ROOM_LO
        hi = int(sys.argv[3]) if len(sys.argv) > 3 else lo + 60
        dump(load_csv(), lo, hi, int(sys.argv[4]) if len(sys.argv) > 4 else 1)
    elif what == 'check':
        replay(load_csv())
