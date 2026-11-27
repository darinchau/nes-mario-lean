"""Reachable vertical register set for a dry jump (k = 0..4), terrain-free.

The mover's output depends on `(spd, mf, dum)` only: `y` enters linearly
(`Vertical.imposeGravity_pos`).  So the closure over `(spd, mf, dum)` bounds the vertical speed
and the per-frame position delta for every trajectory, whichever pads it uses.

The force rule is not "any of the two": on land, `JumpSwimSub $b376` keeps the impulse only while
A is held on two consecutive frames, and the fallback `(JumpOrigin_Y - y) % 256 < DiffToHaltJump`
can only fire at the jump origin itself (`$b382`, and `$b378` requires the player to still be
rising).  A jump is started by an A press, so the jump frame always holds A: the reachable force
sequences are exactly `hold^m ; release^w` -- a prefix of impulses, then the falling force for
ever.  The BFS tracks that flag instead of allowing arbitrary alternation.
"""
import sys
import os

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, 'tools', 'endgame'))

import vertical as V  # noqa: E402

K = range(5)


def s8(b):
    return b - 256 if b >= 128 else b


def closure():
    seen = set()
    frontier = []
    for k in K:
        st = (k, V.JUMP_SPEED[k] & 0xFF, V.INIT_MFORCE[k] & 0xFF, 0, True)
        seen.add(st)
        frontier.append(st)
    while frontier:
        k, spd, mf, dum, holding = frontier.pop()
        moves = [V.FALL_FORCE[k]] if not holding else [V.JUMP_FORCE[k], V.FALL_FORCE[k]]
        for force in moves:
            _, _, sp2, mf2, dum2 = V.vstep(0, 1, spd, mf, dum, force)
            nxt = (k, sp2, mf2, dum2, holding and force == V.JUMP_FORCE[k])
            if nxt not in seen:
                seen.add(nxt)
                frontier.append(nxt)
    return seen


def deltas(states):
    out = []
    for k, spd, mf, dum, _ in states:
        force = V.JUMP_FORCE[k] if False else V.FALL_FORCE[k]
        out.append(s8(spd) + (1 if dum + mf >= 256 else 0))
    return out


def main():
    st = closure()
    spds = [s8(s[1]) for s in st]
    lo = min(spds)
    hi = max(spds)
    # every transition's position advance, over the reachable set
    adv = []
    for k, spd, mf, dum, holding in st:
        moves = [V.FALL_FORCE[k]] if not holding else [V.JUMP_FORCE[k], V.FALL_FORCE[k]]
        for force in moves:
            adv.append(s8(spd) + (1 if dum + mf >= 256 else 0))
    fall = deltas(st)
    print(f'states {len(st)}  speed in [{lo},{hi}]  adv in [{min(adv)},{max(adv)}]')
    print(f'release-only advance extremes: [{min(fall)},{max(fall)}]')
    print('worst rise', min(adv), 'worst fall', max(adv))


if __name__ == '__main__':
    main()
