'''Extract level/transition data from the cached cynes RAM trajectory (HappyLee TAS).

Outputs (to .cache/bounds_data.json):
  - level segments: (ctrlStart, ctrlEnd) frames where the game is in normal control in a level
  - each hand-off: last control frame of level A, first control frame of level B, plus the
    RAM bytes that drive the 21-frame frame rule (IntervalTimerControl $077f, StarFlagTaskControl
    $0746, GameEngineSubroutine $000e, OperMode $0770, OperMode_Task $0772, AreaNumber etc.)

Run:  PYTHONUTF8=1 python tools/bounds_data.py
'''
import json
import numpy as np

RAM = '.cache/cynes_ram_17868.npy'
OUT = '.cache/bounds_data.json'

# RAM vocabulary (see decompiled.html / .cache/smb.asm).  All addresses are decimal here.
A_GES = 0x0e            # GameEngineSubroutine
A_OPERMODE = 0x0770
A_OPERMODETASK = 0x0772
A_INTERVAL = 0x077f     # IntervalTimerControl  (counts 20..0, 21-frame cycle)
A_SFTASK = 0x0746       # StarFlagTaskControl
A_TOPTASKTIMER = 0x0735 # TopStatusBarLine? no: see notes; unused below
A_WORLD = 0x075f
A_LEVEL = 0x075c
A_AREA = 0x0760
A_AREATYPE = 0x074e
A_X = 0x0086            # Player_X_Position
A_PAGE = 0x006d         # Player_PageLoc
A_SUB = 0x0400          # SprObject_X_MoveForce (player slot)
A_SPEED = 0x0057        # Player_X_Speed
A_MF = 0x0705           # Player_X_MoveForce (velocity fraction)
A_XABS = 0x0700         # Player_XSpeedAbsolute
A_STATE = 0x001d        # Player_State
A_Y = 0x00ce
A_EVMB = 0x07b1         # EventMusicBuffer
A_SFTIMER = 0x0746      # alias guard


def main():
    R = np.load(RAM)
    n = R.shape[0]

    def b(a):
        return R[:, a].astype(np.int64)

    ges = b(A_GES)
    oper = b(A_OPERMODE)
    optask = b(A_OPERMODETASK)
    itc = b(A_INTERVAL)
    sft = b(A_SFTASK)
    world, level, area = b(A_WORLD), b(A_LEVEL), b(A_AREA)
    px, ppage, psub = b(A_X), b(A_PAGE), b(A_SUB)
    spd, mf, xabs = b(A_SPEED), b(A_MF), b(A_XABS)
    pstate, py = b(A_STATE), b(A_Y)

    pos24 = (ppage * 65536 + px * 256 + psub) % (1 << 24)
    lvlid = world * 1000 + level * 10 + area

    # "controlStart" in the sense of NesMario/Smb.lean: OperMode_Task=3 & GameEngineSubroutine=8
    # (PlayerCtrlRoutine) with OperMode=1 (primary mode, i.e. playing a level).
    ctrl = (ges == 8) & (oper == 1) & (optask == 3)

    segs = []
    i = 0
    while i < n:
        if ctrl[i]:
            j = i
            while j + 1 < n and ctrl[j + 1]:
                j += 1
            segs.append((i, j, int(lvlid[i])))
            i = j + 1
        else:
            i += 1
    # keep only segments of at least 30 frames (real gameplay stretches)
    segs = [s for s in segs if s[1] - s[0] >= 30]

    segjson = []
    for (s, e, lid) in segs:
        segjson.append(dict(
            start=s, end=e, level=lid,
            frames=e - s + 1,
            x0=int(pos24[s]), x_end=int(pos24[e]),
            dx=int(pos24[e] - pos24[s]),
        ))

    # hand-off: from the last control frame of segment k to the first control frame of segment k+1
    hands = []
    for k in range(len(segs) - 1):
        s0, e0, lid0 = segs[k]
        s1, e1, lid1 = segs[k + 1]
        gap = s1 - e0  # frames strictly between the two control frames
        hands.append(dict(
            from_level=lid0, to_level=lid1,
            last_ctrl=e0, next_ctrl=s1, gap=gap,
            x_end=int(pos24[e0]),
            itc_at_last=int(itc[e0]), itc_at_next=int(itc[s1]),
            itc_next_mod21=int(s1 % 21),
            sft_at_last=int(sft[e0]), sft_at_next=int(sft[s1]),
            ges_rel=[int(v) for v in ges[e0:min(s1 + 1, e0 + 200)]][:200],
            max_speed=int(np.abs(np.where(spd >= 128, spd - 256, spd))[e0:s1 + 1].max()),
        ))

    data = dict(n_frames=n, segments=segjson, handoffs=hands,
                itc_cycle_ok=bool(np.all(itc[100:] <= 20)),
                ctrl_frames=int(ctrl.sum()))
    with open(OUT, 'w') as f:
        json.dump(data, f, indent=1)

    print('frames', n, 'ctrl frames', int(ctrl.sum()), 'segments', len(segs))
    print(f"{'level':>6} {'start':>6} {'end':>6} {'frames':>6} {'x0':>10} {'x_end':>10} {'px':>8}")
    for sg in segjson:
        print(f"{sg['level']:>6} {sg['start']:>6} {sg['end']:>6} {sg['frames']:>6} "
              f"{sg['x0']:>10} {sg['x_end']:>10} {sg['x_end'] / 16:>8.1f}")
    print()
    print(f"{'from':>6} {'to':>6} {'lastctrl':>8} {'nextctrl':>8} {'gap':>4} "
          f"{'itc_l':>5} {'itc_n':>5} {'mod21':>5} {'sft_l':>5} {'sft_n':>5} {'vmax':>5}")
    for h in hands:
        print(f"{h['from_level']:>6} {h['to_level']:>6} {h['last_ctrl']:>8} {h['next_ctrl']:>8} "
              f"{h['gap']:>4} {h['itc_at_last']:>5} {h['itc_at_next']:>5} {h['itc_next_mod21']:>5} "
              f"{h['sft_at_last']:>5} {h['sft_at_next']:>5} {h['max_speed']:>5}")


if __name__ == '__main__':
    main()
