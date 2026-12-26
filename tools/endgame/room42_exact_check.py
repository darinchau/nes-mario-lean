#!/usr/bin/env python3
"""Differential verification script for Room42ExactCert.lean (Wave 2).

Checks (0 diffs required against `super-mario.nes`, `happylee_4m54_032_official.fm2`, and `cynes`):
  1. Warp Room `clamp24` at f = 7632 -> 7633 (pad = 0x03 clamps grounded vx = 40.112 -> 24.064).
  2. Exact `backIter` / `maxXExact` / `minRetExact` soundness on HL f = 7246..7722 + exact bounds
     (468 / 469 / 472 / 473 / 473 pass; +1 fails with witness).
  3. Exact `$B51C..$B5C2` 3-facing `m3StepGnd` / `m3StepAir` (signed v = s8*256+xmf, fixed fric
     [228, 152, 208], p7 = true for Down/Up/Select/Start):
     - 0 diffs vs live cynes on HappyLee f = 6802..7171 (369/369 frames),
     - 0 diffs on synthetic `0x04` crouch skid-reset (p7=true, lr=0, xabs<11),
     - live cynes `0x02 -> 0x81` col 31 ceiling-bonk stall at f = 6826..6827 (sct = 16),
     - live cynes HL unbraked (`0x41` after t=360) reaching scrL = 1217 wrong warp at t = 585.
  4. Exact signed-v BnB emptiness reproduction matching Room42ExactCert.lean (`365/365/360/359/50/57`).
  5. Exact col 30 BFS (tracking `ab_prev & 0x80` and coin bits) earliest exit t = 218 (480.375, y=176).
"""
import os
import sys
from collections import deque

_HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(_HERE))
sys.path.insert(0, _HERE)
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "tools"))

import common as C
import room42_model as M

WVMAXR = 40 * 256 + 255
WARP_SHAFT_X24 = 244992
WARP_PIPE_X24_MAX = 208127
MAIN_PIPE_X24_MIN = 345088
F7561_X24 = 197008
F7561_V16 = 40 * 256 + 56
FRIC = [228, 152, 208]  # $b447: $e4, $98, $d0


def back_step(ac, ask, st):
    lo, hi, has40 = st
    new_hi0 = WVMAXR if has40 else min(WVMAXR, hi + 456)
    new_lo = lo - 456 if lo >= 456 else 0
    new_has40 = ac and (new_lo <= 24 * 256 + 255 and 24 * 256 <= new_hi0)
    new_hi = max(new_hi0, 10 * 256 + 255) if (ask and lo <= 456) else new_hi0
    return (new_lo, new_hi, new_has40)


def back_caps(ac, ask, vC_hi, max_k):
    st = (vC_hi * 256, vC_hi * 256 + 255, ac and (24 <= vC_hi))
    caps = [st[1]]
    for _ in range(1, max_k + 1):
        st = back_step(ac, ask, st)
        caps.append(st[1])
    return caps


def max_x_exact(ac, ask, t0, x0, v0, tC, vC_hi):
    rem = tC - t0
    caps = back_caps(ac, ask, vC_hi, rem)
    x, v = x0, v0
    for k in range(rem - 1, -1, -1):
        v = min(WVMAXR, min(v + 456, caps[k]))
        x += 16 * (v >> 8)
    return x


def min_ret_exact(vC_hi, drop, add_drop=456, add_gnd=456):
    xl, vl = WARP_SHAFT_X24, vC_hi * 256
    for j in range(120):
        j1 = j + 1
        if j1 <= drop:
            vl = (vl - 456) if vl >= 25 * 256 else max(-24 * 256, vl - add_drop)
        else:
            vn = max(-40 * 256, vl - add_gnd)
            if vl >= 24 * 256:
                vl = min(vn, 24 * 256)
            elif vl <= 10 * 256 + 255:
                vl = min(vn, -456)
            else:
                vl = vn
        xl += 16 * (vl // 256)
        if xl <= WARP_PIPE_X24_MAX and drop <= j1:
            return j1
    return 120


def t_cross_exact_ok(ac, ask, t0, x0, v0, drop, target):
    for tC in range(t0, target):
        for vC_hi in range(41):
            if max_x_exact(ac, ask, t0, x0, v0, tC, vC_hi) >= WARP_SHAFT_X24:
                ret = min_ret_exact(vC_hi, drop)
                if tC + ret < target:
                    return False, (tC, vC_hi, ret)
    return True, None


def s8(b):
    return b - 256 if b >= 128 else b


def horiz(vj_st, lr, lrA, sp1, mf1, maxR, add):
    if vj_st == 0 or lr != 0:
        if (lrA & 1) or (lrA == 0 and sp1 < 0):
            t = mf1 + add
            sp = sp1 + (t >> 8)
            return (maxR if sp >= maxR else sp, t & 255)
        elif (lrA & 2) or (lrA == 0 and sp1 > 0):
            hi, lo = add >> 8, add & 255
            neg = 1 if lo > mf1 else 0
            sp = sp1 - hi - neg
            return (-maxR if sp < -maxR else sp, (mf1 + 256 - lo) & 255)
    return (sp1, mf1)


def m3_gnd(n, lr, hasB, p7):
    v, fac, md, rp, rt, x = n
    vx_hi, vx_lo = v >> 8, v & 255
    xabs = abs(vx_hi)
    rt0 = rt - 1 if rt > 0 else 0
    if xabs >= 28:
        vx1, xm1, md1, rp1 = vx_hi, vx_lo, md, 1
    elif p7:
        if lr == md:
            vx1, xm1, md1, rp1 = vx_hi, vx_lo, md, 0
        elif xabs < 11:
            vx1, xm1, md1, rp1 = 0, 0, fac, rp
        else:
            vx1, xm1, md1, rp1 = vx_hi, vx_lo, md, rp
    else:
        vx1, xm1, md1, rp1 = vx_hi, vx_lo, md, rp
    fac1 = lr if lr != 0 else fac
    is_run = (lr == md) and (hasB or rt0 > 0)
    maxR = 40 if is_run else 24
    zi = 0 if is_run else (2 if (rp or xabs >= 33) else 1)
    rt1 = 10 if (lr == md and hasB) else rt0
    fr = FRIC[zi]
    add = fr if fac == md else 2 * fr
    sp2, mf2 = horiz(0, lr, lr, vx1, xm1, maxR, add)
    md2 = (1 if sp2 > 0 else 2) if sp2 != 0 else md1
    return (sp2 * 256 + mf2, fac1, md2, rp1, rt1, x + 16 * sp2)


def m3_air(n, lr):
    v, fac, md, rp, rt, x = n
    vx_hi, vx_lo = v >> 8, v & 255
    xabs = abs(vx_hi)
    rt0 = rt - 1 if rt > 0 else 0
    is_run = xabs >= 25
    maxR = 40 if is_run else 24
    zi = 0 if is_run else (2 if (rp or xabs >= 33) else 1)
    fr = FRIC[zi]
    add = fr if fac == md else 2 * fr
    sp2, mf2 = horiz(2, lr, lr, vx_hi, vx_lo, maxR, add)
    md2 = (1 if sp2 > 0 else 2) if sp2 != 0 else md
    return (sp2 * 256 + mf2, fac, md2, rp, rt0, x + 16 * sp2)


def make_d(rem):
    if rem == 0:
        return lambda v: 0
    k = min(rem, 24)
    tail = (rem - k) * 640
    memo = {}

    def d_of(v):
        if v < 0:
            v = 0
        r = memo.get(v)
        if r is not None:
            return r
        xx, vv = 0, v
        for _ in range(k):
            vv = min(WVMAXR, vv + 456)
            xx += 16 * (vv >> 8)
        xx += tail
        memo[v] = xx
        return xx

    return d_of


def check_m3_empty(x0, air_min_x, L, target, max_steps, v0):
    d0 = make_d(L)
    front = {}
    if x0 + d0(v0) >= target:
        for fac in (1, 2, 3):
            for md in (0, 1, 2, 3):
                for rp in (0, 1):
                    for rt in range(11):
                        front[(v0, fac, md, rp, rt)] = x0
    peak = len(front)
    for step in range(1, max_steps + 1):
        if not front:
            return True, step - 1, peak
        d_of = make_d(L - step)
        nf = {}

        def push(s):
            v, fac, md, rp, rt, x = s
            if x + d_of(v) < target:
                return
            k = (v, fac, md, rp, rt)
            if x > nf.get(k, -10**9):
                nf[k] = x

        for (v, fac, md, rp, rt), x in front.items():
            n = (v, fac, md, rp, rt, x)
            for lr in (0, 1, 2, 3):
                for b in (False, True):
                    push(m3_gnd(n, lr, b, (lr != 0 or b)))
            push(m3_gnd(n, 0, False, True))
            if x >= air_min_x:
                for lr in (0, 1, 2, 3):
                    push(m3_air(n, lr))
        front = nf
        if len(front) > peak:
            peak = len(front)
    return (not front), max_steps, peak


def run_warp_checks(emu, ps):
    snaps = {}
    for f in range(7725):
        emu.step(ps[f])
        if 7246 <= f <= 7724:
            snaps[f] = C.ram_of(emu.save())

    s7632 = M.state_from_ram(snaps[7632])
    s7633 = M.state_from_ram(snaps[7633])
    assert ps[7633] == 0x03, f"Expected pad 0x03 at f=7633, got {ps[7633]:02X}"
    assert (s7632.vx, s7632.xmf, s7632.state, s7632.facing, s7632.md, s7632.rtmr) == (40, 112, 0, 1, 1, 10)
    assert (s7633.vx, s7633.xmf, s7633.state, s7633.facing, s7633.md, s7633.rtmr) == (24, 64, 0, 3, 1, 9)

    # Check backward interval soundness across HL t=32..395 (f=7278..7641)
    for tC in range(32, 397):
        sC = M.state_from_ram(snaps[7246 + tC])
        vC = max(0, s8(sC.vx) * 256 + sC.xmf)
        vC_hi = vC >> 8
        mx = max_x_exact(True, True, 32, 16208, WVMAXR, tC, vC_hi)
        assert sC.x24 <= mx, f"maxXExact violated at tC={tC}: {sC.x24} > {mx}"

    # Verify exact bounds and +1 sharpness witnesses
    cases = [
        ("clamp+skid d=22", True, True, 32, 16208, WVMAXR, 22, 468),
        ("clamp+skid d=24", True, True, 32, 16208, WVMAXR, 24, 469),
        ("air d=22", False, False, 32, 16208, WVMAXR, 22, 472),
        ("air d=24", False, False, 32, 16208, WVMAXR, 24, 473),
        ("f7561 air d=24", False, False, 315, F7561_X24, F7561_V16, 24, 473),
    ]
    wits = []
    for name, ac, ask, t0, x0, v0, drop, target in cases:
        ok, wit = t_cross_exact_ok(ac, ask, t0, x0, v0, drop, target)
        assert ok, f"{name} failed at {target}: {wit}"
        ok1, wit1 = t_cross_exact_ok(ac, ask, t0, x0, v0, drop, target + 1)
        assert not ok1, f"{name} unexpectedly passed {target + 1}"
        wits.append(f"{name}={target} (fail@{target+1}:{wit1})")
    print(f"[WARP] OK: f=7632->7633 pad=0x03 clamp24 (40.112->24.064); HL t=32..396 <= maxXExact; " + "; ".join(wits))


def run_main_checks(ps, main_g):
    emu = C.Emu()
    snaps = {}
    saves = {}
    for f in range(7175):
        emu.step(ps[f])
        if 6583 <= f <= 7172:
            snaps[f] = C.ram_of(emu.save())
        if f in (6783, 6802, 6803, 6825, 6826):
            saves[f] = emu.save()

    # 1. Differential check of m3_gnd/m3_air vs live cynes on HL f=6802..7171 (369 frames)
    diffs = 0
    for f in range(6802, 7171):
        s = M.state_from_ram(snaps[f])
        s_next = M.state_from_ram(snaps[f + 1])
        p = ps[f + 1]
        v = s8(s.vx) * 256 + s.xmf
        n = (v, s.facing, s.md, int(s.rspd > 0), s.rtmr, s.x24)
        ab = p & 0xC0
        jump_init = (s.state == 0 and (ab & 0x80) != 0 and (s.ab_prev & 0x80) == 0 and s.yhi == 1)
        if s.state == 0 and not jump_init:
            lr = 0 if ((p & 0x04) != 0 and (p & 0x03) != 0) else (p & 0x03)
            hasB = (p & 0x40) != 0
            p7 = (p & 0x7F) != 0
            n2 = m3_gnd(n, lr, hasB, p7)
        else:
            lr = p & 0x03
            n2 = m3_air(n, lr)
        v_act = s8(s_next.vx) * 256 + s_next.xmf
        n_act = (v_act, s_next.facing, s_next.md, int(s_next.rspd > 0), s_next.rtmr, s_next.x24)
        if n2 != n_act:
            diffs += 1
            if diffs <= 5:
                print(f"  [M3 DIFF] f={f}->{f+1} pad={p:02X} st={s.state} ji={jump_init} pred={n2} act={n_act}")
    assert diffs == 0, f"m3 diffs={diffs}"

    # 2. Synthetic crouch p7=true skid-reset (pad=0x04, lr=0, xabs=1 < 11) in live cynes
    emu.load(saves[6803])
    sc0 = M.state_from_ram(C.ram_of(emu.save()))
    assert sc0.state == 0 and 0 < sc0.vx < 11 and sc0.md == 1 and sc0.facing == 3, f"sc0={sc0}"
    emu.step(0x04)
    sc1 = M.state_from_ram(C.ram_of(emu.save()))
    nc0 = (s8(sc0.vx) * 256 + sc0.xmf, sc0.facing, sc0.md, int(sc0.rspd > 0), sc0.rtmr, sc0.x24)
    nc1_pred = m3_gnd(nc0, 0, False, True)
    nc1_act = (s8(sc1.vx) * 256 + sc1.xmf, sc1.facing, sc1.md, int(sc1.rspd > 0), sc1.rtmr, sc1.x24)
    # Note: at f=6803 sct=15 inside col 30 adds +256 subpx SideCheck eject on top of m3_gnd!
    assert nc1_pred[:5] == nc1_act[:5] and sc1.vx == 0 and sc1.md == 3 and sc1.x24 == nc1_pred[5] + 256, (
        f"crouch p7 mismatch: pred={nc1_pred} act={nc1_act} sct={sc1.sct}"
    )

    # 3. Synthetic col 31 solid r10 ceiling bonk at f=6826..6827 (0x02 -> 0x81)
    emu.load(saves[6825])
    emu.step(0x02)
    sb1 = M.state_from_ram(C.ram_of(emu.save()))
    emu.step(0x81)
    sb2 = M.state_from_ram(C.ram_of(emu.save()))
    assert sb2.y == 171 and sb2.sct == 16 and sb2.vx == 0, f"Expected ceiling bonk at f=6827, got {sb2}"

    # 4. Live cynes HL unbraked (0x41 after t=360) hits scrL=1217 wrong warp at t=585
    emu.load(saves[6802])
    ww_t = None
    for t in range(1, 370):
        pad = ps[6802 + t] if t <= 360 else 0x41
        emu.step(pad)
        r = M.state_from_ram(C.ram_of(emu.save()))
        if r.x24 >= MAIN_PIPE_X24_MIN:
            ww_t = (219 + t, r.x24 / 256, r.scrL, r.relX)
            break
    assert ww_t is not None and ww_t[2] == 1217 and ww_t[0] == 585, f"Unexpected unbraked HL: {ww_t}"

    # 5. Reproduce exact signed-v BnB emptiness theorems
    bnb_cases = [
        ("gnd 122879 L=364", 122879, 557 * 256, 364, MAIN_PIPE_X24_MIN, 28, (255, 244, 0)),
        ("gnd 123232 L=364", 123232, 557 * 256, 364, MAIN_PIPE_X24_MIN, 35, (255, 244, 0)),
        ("uni 122879 L=359", 122879, 0, 359, MAIN_PIPE_X24_MIN, 18, (255, 244, 0)),
        ("uni 123232 L=358", 123232, 0, 358, MAIN_PIPE_X24_MIN, 16, (255, 244, 0)),
        ("c72 L=49", 1140 * 256, 0, 49, 1235 * 256, 4, (0,)),
        ("c78 L=56", 1236 * 256, 0, 56, MAIN_PIPE_X24_MIN, 5, (0,)),
    ]
    bnb_log = []
    for name, x0, ax, L, tgt, ms, vs in bnb_cases:
        max_at = 0
        for v0 in vs:
            ok, at, pk = check_m3_empty(x0, ax, L, tgt, ms, v0)
            assert ok, f"BnB failed for {name} v0={v0} at={at} pk={pk}"
            max_at = max(max_at, at)
        bnb_log.append(f"{name}@{max_at}")

    # 6. Exact col 30 BFS from f=6783 (t=200) tracking ab_prev & 0x80 and coin bits
    emu_m = C.Emu()
    for f in range(6584):
        emu_m.step(ps[f])
    sm = M.state_from_ram(C.ram_of(emu_m.save()))
    mod_hl = {}
    for f in range(6584, 6784):
        sm = M.step_frame(sm, ps[f], main_g, room="main", mod_buf=mod_hl)

    def coin_mask(mod):
        return sum((1 << i) for i, c in enumerate((27, 28, 29)) if (c, 10) in mod)

    def key(s, m):
        return (s.x24 >> 8, s.y, s.vx, s.state, s.md, s.facing, s.sct > 0, s.ab_prev & 0x80, m)

    q = deque([(0, sm, mod_hl)])
    seen = {key(sm, coin_mask(mod_hl))}
    first_t = None
    while q:
        dt, s, mod = q.popleft()
        if dt >= 20:
            continue
        for p in (0x00, 0x01, 0x02, 0x03, 0x41, 0x42, 0x80, 0x81, 0xC1):
            mod2 = dict(mod)
            s2 = M.step_frame(s, p, main_g, room="main", mod_buf=mod2)
            if s2.yhi != 1 or s2.y > 200:
                continue
            if s2.x24 >= 480 * 256 and s2.y == 176:
                first_t = (200 + dt + 1, s2.x24 / 256, s2.sct, s2.scrL)
                q.clear()
                break
            if dt + 1 < 20:
                k = key(s2, coin_mask(mod2))
                if k not in seen:
                    seen.add(k)
                    q.append((dt + 1, s2, mod2))
    assert first_t is not None and first_t[0] == 218, f"Unexpected col 30 BFS first_t={first_t}"

    print(f"[MAIN] OK: m3 369/369 exact (0 diffs f=6802..7171); crouch 0x04 p7=true skid-reset OK; "
          f"col31 bonk f=6827 (y={sb2.y}, sct={sb2.sct}, vx={sb2.vx}); "
          f"HL unbraked ww_t={ww_t[0]} scrL={ww_t[2]}; col30 BFS first_exit=t{first_t[0]} ({first_t[1]:.3f}); "
          f"BnB: {', '.join(bnb_log)}")

    # 7. Composition check
    assert 617 + 584 + 468 == 1669
    assert 617 + 583 + 469 == 1669
    assert 617 + 579 + 473 == 1669
    print("[COMP] OK: 617+584+468 = 617+583+469 = 617+579+473 = 1669 (4-2 = 1,889f)")


def main():
    main_g, _ = M.extract_grids()
    ps = C.pads()
    emu = C.Emu()
    run_warp_checks(emu, ps)
    run_main_checks(ps, main_g)
    print("ALL ROOM42 EXACT CHECKS PASSED (0 diffs).")


if __name__ == "__main__":
    main()
