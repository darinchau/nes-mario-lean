"""Frame-exact model check of the ROM horizontal-speed law over 8-4 room 4.

The model below is a literal transcription of the four player-control blocks that
decide Mario's horizontal motion; every line carries the ROM address it comes from
(`.cache/smb.txt`):

  * `$b0e9` `PlayerCtrlRoutine`   -- water-band pad gating, `$0a/$0c/$0b` split, crouch
  * `$b450` `PlayerPhysicsSub`    -- `CheckForJumping` / `InitJS`, `$b51c X_Physics`,
                                     `$b55e GetXPhy` (clamp tables), `$b572` friction adders
  * `$b35a` `OnGroundStateSub` / `$b376` `JumpSwimSub` + `$b3ac LRAir`
                                 -- `GetPlayerAnimSpeed $b58f` (skid / `RunningSpeed`),
                                    facing update, `ImposeFriction $b5cc`
  * `$b5cc` `ImposeFriction`      -- adds the 16-bit adder, clamps at `$0456`/`$0450`,
                                     `$b620 SetAbsSpd` writes `$0700`

What the model predicts, from the *frame-start* RAM plus the frame's pad byte only:

    $0057 Player_X_Speed, $0705 Player_X_MoveForce, $0700 Player_XSpeedAbsolute
    (and, as a consistency extra, $0033 facing, $0045 moving dir, $0703 RunningSpeed)

The vertical bytes the law *reads* but does not own (`$001d Player_State`,
`$009f Player_Y_Speed`, `$0782 JumpSwimTimer`, `$070e JumpspringAnimCtrl`,
`$00b5/$00ce` for the water band, `$074e AreaType`, `$0704 SwimmingFlag`,
`$000e GameEngineSubroutine`, `$0490 Player_CollisionBits`) are taken from the
emulator at the start of the frame, exactly as the ROM reads them.

Usage (from the repo root):

    PYTHONUTF8=1 python tools/endgame/room4_speedlaw_check.py
    PYTHONUTF8=1 python tools/endgame/room4_speedlaw_check.py --verbose
    PYTHONUTF8=1 python tools/endgame/room4_speedlaw_check.py --frames 120
    PYTHONUTF8=1 python tools/endgame/room4_speedlaw_check.py --fuzz 40

`--fuzz N` additionally takes the movie's frame-start state for the first `N` frames and
runs all 256 pad bytes through the emulator from it, so the law is checked off the movie
path as well.  Pads with Start or Select set are the `PauseRoutine` and are expected to
mismatch (the pause blocks the frame); with those two bits clear the model is exact.
"""
import argparse
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, 'tools'))

from search.nes import Emu                      # noqa: E402
from endgame import common as C                 # noqa: E402
from vram.room4_probe import entry_emu, R4_ENTRY   # noqa: E402

# --- ROM data -------------------------------------------------------------------
# $b440 MaxLeftXSpdData  .bulk $d8,$e8,$f0
MAX_LEFT = (0xD8, 0xE8, 0xF0)
# $b443 MaxRightXSpdData .bulk $28,$18,$10
MAX_RIGHT = (0x28, 0x18, 0x10)
# $b446 .dd1 $0c   -- `ldy #$03` for `GameEngineSubroutine == 7` (player entrance)
MAX_RIGHT_ENTRANCE = 0x0C
# $b447 FrictionData     .bulk $e4,$98,$d0
FRICTION = (0xE4, 0x98, 0xD0)

A_BUTTON, B_BUTTON = 0x80, 0x40

RAM = dict(
    ges=0x000E, state=0x001D, ab=0x000A, prevab=0x000D, lr=0x000C, ud=0x000B,
    spd=0x0057, face=0x0033, mdir=0x0045, absr=0x0700, frhi=0x0701, frlo=0x0702,
    run=0x0703, swim=0x0704, mf=0x0705, diffhalt=0x0706, jspring=0x070E,
    crouch=0x0714, collide=0x0490, maxl=0x0450, maxr=0x0456,
    area=0x074E, jstimer=0x0782, rtm=0x0783, yspeed=0x009F,
    yhigh=0x00B5, ypos=0x00CE, whirl=0x047D,
)

TRACKED = ('spd', 'mf', 'absr')


def s8(b):
    """Signed value of a byte."""
    return b - 256 if b & 0x80 else b


def u8(x):
    return x & 0xFF


def x_physics(r):
    """`$b51c X_Physics` .. `$b58b ExitPhy`: select the clamp row and the friction adder.

    Returns (y, x00, maxLeft, maxRight, fricLow, fricHigh, runningTimer).
    `r` maps the RAM names above to byte values.
    """
    state, absb, area = r['state'], r['absr'], r['area']
    lr, mdir, ab, rtm, run, face, ges = r['lr'], r['mdir'], r['ab'], r['rtm'], r['run'], r['face'], r['ges']
    y = 0          # b51c ldy #$00
    x = 0          # b51e sty $00
    fast = None                                 # "reached ChkRFast", not "is fast"
    if state == 0:                              # b520 beq ProcPRun
        y = 1                                   # b52d iny
        if area == 0:                           # b531 beq ChkRFast  (water: y -> 2, $00 -> 1)
            fast = 'chk'                        # b531 -> b545 iny / b546 inc $00
        else:
            y = 0                               # b533 dey
            if lr != mdir:                      # b538 bne ChkRFast
                fast = 'chk'
            elif ab & B_BUTTON:                 # b53e bne SetRTmr
                rtm = 0x0A                      # b559 lda #$0a / b55b sta RunningTimer
            elif rtm != 0:                      # b543 bne GetXPhy  (y = 0, $00 = 0)
                pass
            else:
                fast = 'chk'
    else:                                       # b524 not on ground
        if absb < 0x19:                         # b529 bcs GetXPhy
            fast = 'chk'                        # b52b bcc ChkRFast
    if fast is not None:                        # b545 ChkRFast: iny / b546 inc $00
        y += 1; x += 1
        if run != 0 or absb >= 0x21:            # b54b bne FastXSp / b552 bcc GetXPhy
            x += 1                              # b554 inc $00
    # b55e GetXPhy / b56c GetXPhy2
    ye = 3 if ges == 0x07 else y                # b56a ldy #$03
    maxl = MAX_LEFT[y]
    maxr = MAX_RIGHT_ENTRANCE if ye == 3 else MAX_RIGHT[ye]
    fl, fh = FRICTION[x], 0                     # b574 / b57a
    if face != mdir:                            # b583 beq ExitPhy
        add = 2 * fl                            # b585 asl FrictionAdderLow
        fl, fh = add & 0xFF, add >> 8           # b588 rol FrictionAdderHigh
    return y, x, maxl, maxr, fl, fh, rtm


def anim_speed(r):
    """`$b58f GetPlayerAnimSpeed`: skid nullification and the `$0703 RunningSpeed` update.

    Returns (spd, mf, face, mdir, run) after the block.
    """
    absb, mdir, face, run = r['absr'], r['mdir'], r['face'], r['run']
    spd, mf, pad = r['spd'], r['mf'], r['pad']
    y = 0
    if absb >= 0x1C:                            # b596 bcs SetRunSpd  (A = |speed| >= 28)
        run = absb
        return spd, mf, face, mdir, run
    y = 1
    if absb < 0x0E:
        y = 2
    a = pad & 0x7F                              # b5a1 and #%01111111
    if a == 0:                                  # b5a3 beq SetAnimSpd
        return spd, mf, face, mdir, run
    a &= 0x03
    if a != mdir:                               # b5a9 bne ProcSkid
        if absb < 0x0B:                         # b5b8 bcs SetAnimSpd
            mdir = face                         # b5bc sta Player_MovingDir
            spd = 0                             # b5c0
            mf = 0                              # b5c2
        return spd, mf, face, mdir, run
    run = 0                                     # b5ab lda #$00 / b5ad sta RunningSpeed
    return spd, mf, face, mdir, run


def impose_friction(r):
    """`$b5cc ImposeFriction`: one 16-bit adder, two signed clamps, then `$0700`.

    Returns (spd, mf, absr) with the ROM's `MaximumRightSpeed`/`MaximumLeftSpeed`.
    """
    spd, mf = r['spd'], r['mf']
    fl, fh = r['frlo'], r['frhi']
    maxl, maxr = r['maxl'], r['maxr']
    a = r['lr'] & r['collide']                  # b5cc and Player_CollisionBits
    if a != 0:                                  # b5d1 bne JoypFrict
        right = a & 1                           # b5db lsr A -> carry
        if right:                               # carry set (Right held) => LeftFrict
            tot = mf + fl                       # b5e2 adc FrictionAdderLow
            mf = tot & 0xFF                     # b5e5
            tot2 = spd + fh + (tot >> 8)        # b5ea adc FrictionAdderHigh (with carry)
            spd = tot2 & 0xFF                   # b5ed
            if s8(spd) >= s8(maxr):             # b5ef cmp / b5f2 bmi
                spd = maxr                      # b5f4
        else:
            tot = mf - fl                       # b600 sbc FrictionAdderLow
            mf = tot & 0xFF                     # b603
            tot2 = spd - fh - (1 if tot < 0 else 0)   # b608 sbc FrictionAdderHigh
            spd = tot2 & 0xFF                   # b60b
            if s8(spd) < s8(maxl):              # b60d cmp / b610 bpl
                spd = maxl                      # b612
    else:                                       # b5d3 offscreen/blank pad
        if spd != 0:
            if not (spd & 0x80):                # b5d7 bpl RghtFrict
                tot = mf - fl
                mf = tot & 0xFF
                tot2 = spd - fh - (1 if tot < 0 else 0)
                spd = tot2 & 0xFF
                if s8(spd) < s8(maxl):
                    spd = maxl
            else:
                tot = mf + fl
                mf = tot & 0xFF
                tot2 = spd + fh + (tot >> 8)
                spd = tot2 & 0xFF
                if s8(spd) >= s8(maxr):
                    spd = maxr
    absr = spd if not (spd & 0x80) else u8(-spd)     # b617 / b61b eor #$ff adc #$01
    return spd, mf, absr


def predict(r):
    """One frame of the horizontal law. `r` is the frame-start byte map plus `pad`."""
    pad, area, ges = r['pad'], r['area'], r['ges']
    # --- $b0e9 PlayerCtrlRoutine: water-band pad gating -------------------------
    p = pad
    if ges != 0x0B and area == 0:               # b0ef/b0f2
        if r['yhigh'] != 1 or r['ypos'] >= 0xD0:    # b0f6 dey / b0fb cmp #$d0
            p = 0                                   # b0ff DisJoyp
    r = dict(r)
    r['pad'] = p
    r['ab'] = p & 0xC0                          # b107
    r['lr'] = p & 0x03                          # b10e
    r['ud'] = p & 0x0C                          # b115
    if (r['ud'] & 0x04) and r['state'] == 0 and r['lr'] != 0:   # b119..b129 crouch
        r['lr'] = 0
        r['ud'] = 0
    # --- $b479 CheckForJumping / $b4a0 InitJS ---------------------------------
    state = r['state']
    if r['jspring'] == 0 and (r['ab'] & A_BUTTON) and not (r['prevab'] & A_BUTTON):
        if state == 0:                              # b48d beq InitJS
            state = 1
        elif r['swim'] != 0:
            if r['jstimer'] != 0:                   # b497 bne InitJS
                state = 1
            elif not (r['yspeed'] & 0x80):          # b49b bpl InitJS
                state = 1
    r['state'] = state
    # --- $b51c X_Physics ------------------------------------------------------
    y, x00, maxl, maxr, fl, fh, rtm = x_physics(r)
    r.update(maxl=maxl, maxr=maxr, frlo=fl, frhi=fh, rtm=rtm)
    # --- $b329 PlayerMovementSubs -> JumpEngine -> the state sub ---------------
    if state == 0:                                   # $b35a OnGroundStateSub
        spd, mf, face, mdir, run = anim_speed(r)
        r.update(spd=spd, mf=mf, face=face, mdir=mdir, run=run)
        if r['lr'] != 0:                             # b35d/b361
            r['face'] = r['lr']
        spd, mf, absr = impose_friction(r)           # b363 unconditional
    else:                                            # $b376 JumpSwimSub / $b3ac LRAir
        if state == 1 and r['swim'] != 0:            # b393 ProcSwim (state 2: FallingSub)
            spd, mf, face, mdir, run = anim_speed(r)  # b398
            r.update(spd=spd, mf=mf, face=face, mdir=mdir, run=run)
            if r['lr'] != 0:                         # b3a6/b3aa
                r['face'] = r['lr']
        if r['lr'] != 0:                             # b3ae beq JSMove
            spd, mf, absr = impose_friction(r)        # b3b0
        else:
            spd, mf = r['spd'], r['mf']              # no adder: the bytes are untouched
            absr = r['absr']                         # $0700 is stale, not recomputed
    # --- $b141..$b14a SetMoveDir (runs after the movement subs) ---------------
    mdir = r['mdir']
    if spd != 0:
        mdir = 2 if (spd & 0x80) else 1
    return dict(spd=spd, mf=mf, absr=absr, face=r['face'], mdir=mdir, run=r['run'],
                rtm=r['rtm'], state=state)


def probe(ram):
    return {k: int(ram[a]) for k, a in RAM.items()}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--frames', type=int, default=696)
    ap.add_argument('--verbose', action='store_true')
    ap.add_argument('--fuzz', type=int, default=0, metavar='N',
                    help='also try all 256 pad bytes from the movie state of the first N '
                         'frames (off-path check of the law, not just of the movie path)')
    a = ap.parse_args()
    emu = entry_emu()
    pads = C.pads()
    bad = 0
    first = None
    track = {}
    for t in range(a.frames):
        r = probe(emu.ram())
        r['pad'] = pads[R4_ENTRY + t]
        m = predict(r)
        emu.step(pads[R4_ENTRY + t])
        got = probe(emu.ram())
        for k in TRACKED:
            track.setdefault(k, set()).add(m[k])
        diffs = {k: (m[k], got[k]) for k in ('spd', 'mf', 'absr', 'face', 'mdir', 'run')
                 if m[k] != got[k]}
        if diffs:
            bad += 1
            if first is None:
                first = (t, r['pad'], diffs, r)
        if a.verbose or t < 4:
            print(f't={t:3d} pad={r["pad"]:02x} state={r["state"]}'
                  f' model spd={m["spd"]:02x} mf={m["mf"]:02x} abs={m["absr"]:02x}'
                  f' | emu spd={got["spd"]:02x} mf={got["mf"]:02x} abs={got["absr"]:02x}'
                  + (f'  MISMATCH {diffs}' if diffs else ''))
    print()
    print(f'frames replayed: {a.frames}   mismatching frames: {bad}')
    if first is not None:
        t, pad, diffs, r = first
        print(f'first mismatch: t={t} pad={pad:02x} {diffs}')
        print(f'  frame-start bytes: {r}')
    else:
        print('model == emulator on $0057, $0705, $0700, $0033, $0045, $0703 '
              f'for all {a.frames} frames')
    for k, v in track.items():
        print(f'  {k}: model range {sorted(v)}')

    if a.fuzz:
        fuzz(a.fuzz, pads)


def fuzz(frames, pads):
    """Off-path check: from each frame-start state on the movie path, feed all 256 pads."""
    emu = entry_emu()
    bad = 0
    tried = 0
    first = None
    cls = []          # every pad tried
    cls_bad = []      # pads that mismatched
    for t in range(frames):
        st = emu.save()
        r = probe(emu.ram())
        for pad in range(256):
            emu.load(st)
            rr = dict(r)
            rr['pad'] = pad
            m = predict(rr)
            emu.step(pad)
            got = probe(emu.ram())
            tried += 1
            cls.append(pad)
            diffs = {k: (m[k], got[k]) for k in TRACKED if m[k] != got[k]}
            if diffs:
                bad += 1
                cls_bad.append(pad)
                if first is None:
                    first = (t, pad, diffs, rr)
        emu.load(st)
        emu.step(pads[R4_ENTRY + t])
    print()
    print(f'fuzz: {tried} (frame, pad) pairs from the first {frames} movie states, '
          f'{bad} mismatches')
    # classify by the bits that do not belong to the horizontal law
    print('  by pad bits (Start 0x10 / Select 0x20 / Up-Down 0x0c):')
    for mask, name in ((0x30, 'Start|Select'), (0x0C, 'Up|Down')):
        sub = [c for c in cls if c & mask]
        print(f'    {name} set:     {len(sub):5d} pairs, {sum(1 for c in cls_bad if c & mask):5d} mismatching')
        sub0 = [c for c in cls if not (c & mask)]
        print(f'    {name} clear:   {len(sub0):5d} pairs, {sum(1 for c in cls_bad if not (c & mask)):5d} mismatching')
    if first is not None:
        t, pad, diffs, r = first
        print(f'first fuzz mismatch: t={t} pad={pad:02x} {diffs}')
        print(f'  frame-start bytes: {r}')
    else:
        print("the law holds for every pad byte, not just the movie's")


if __name__ == '__main__':
    main()
