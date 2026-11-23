"""SMB RAM vocabulary, milestone extraction and objective, over raw RAM snapshots.

Shared by tools/smb_milestones.py and tools/smb_framerule.py, and mirrored line-for-line by
the Lean implementation in NesMario/Smb.lean + Tools/Smb.lean (gate G3 compares their tables).

Every address below is cited from `decompiled.html` (equates) and, for the behaviours, from the
instruction site that implements them. `.cache/smb.asm` is the HTML-stripped copy; line numbers
in comments refer to that file. ROM source: Super Mario Bros. (JU) [!], NROM-256.

Usage as a library:
    from smb_ram import ADDR, milestones, objective
"""
import numpy as np

RAM_SIZE = 0x800

# ---------------------------------------------------------------------------------------------
# Address vocabulary. Name -> $addr. Left column is the disassembly's own label.
# The frame-rule timers live in the 36-byte `Timers` array at $0780 (equate: `Timers .eq $0780
# {addr/36}`, `SelectTimer .eq $0780`). Indices 0..$14 are "frame timers" (decremented every
# frame); indices $15..$23 are "interval timers" (decremented only when IntervalTimerControl
# wraps). See frame_rule section of notes/35.
# ---------------------------------------------------------------------------------------------
ADDR = {
    # --- per-frame scratch / input
    'FrameCounter': 0x0009,            # FrameCounter .eq $09           (asm 103)
    'A_B_Buttons': 0x000a,             # A_B_Buttons .eq $0a            (asm 105)
    'GameEngineSubroutine': 0x000e,    # GameEngineSubroutine .eq $0e   (asm 108)
    # --- player object (object slot 0 of the SprObject array)
    'Player_State': 0x001d,            # Player_State .eq $1d           (asm 111)
    'PlayerFacingDir': 0x0033,         # PlayerFacingDir .eq $33        (asm 116)
    'Player_MovingDir': 0x0045,        # Player_MovingDir .eq $45       (asm 123)
    'Player_X_Speed': 0x0057,          # Player_X_Speed .eq $57         (asm 125)
    'Player_PageLoc': 0x006d,          # Player_PageLoc .eq $6d         (asm 141)
    'Player_X_Position': 0x0086,       # Player_X_Position .eq $86      (asm 148)
    'Player_Y_Speed': 0x009f,          # Player_Y_Speed .eq $9f         (asm 155)
    'Player_Y_HighPos': 0x00b5,        # Player_Y_HighPos .eq $b5       (asm 172)
    'Player_Y_Position': 0x00ce,       # Player_Y_Position .eq $ce      (asm 174)
    # --- player scratch
    'Player_Y_MoveForce': 0x0433,      # Player_Y_MoveForce .eq $0433   (asm 277)
    'Player_CollisionBits': 0x0490,    # Player_CollisionBits .eq $0490 (asm 297)
    'ChangeAreaTimer': 0x06de,         # ChangeAreaTimer .eq $06de      (asm 334)
    'WarpZoneControl': 0x06d6,         # WarpZoneControl .eq $06d6      (asm 327)
    'SavedJoypad1Bits': 0x06fc,        # SavedJoypad1Bits .eq $06fc     (asm 344)
    'Player_X_Scroll': 0x06ff,         # Player_X_Scroll .eq $06ff      (asm 346)
    'Player_XSpeedAbsolute': 0x0700,   # Player_XSpeedAbsolute .eq $0700 (asm 347)
    'Player_X_MoveForce': 0x0705,      # Player_X_MoveForce .eq $0705   (asm 352)  x subpixel
    'VerticalForce': 0x0709,           # VerticalForce .eq $0709        (asm 355)
    'PlayerChangeSizeFlag': 0x070b,    # PlayerChangeSizeFlag .eq $070b (asm 358)
    'FlagpoleCollisionYPos': 0x070f,   # FlagpoleCollisionYPos .eq $070f (asm 362)
    'PlayerEntranceCtrl': 0x0710,      # PlayerEntranceCtrl .eq $0710   (asm 364)
    'CrouchingFlag': 0x0714,           # CrouchingFlag .eq $0714        (asm 368)
    'GameTimerSetting': 0x0715,        # GameTimerSetting .eq $0715     (asm 369)
    'Sprite0HitDetectFlag': 0x0722,    # Sprite0HitDetectFlag .eq $0722 (asm 381)
    'ScrollLock': 0x0723,              # ScrollLock .eq $0723           (asm 382)
    'ScreenRoutineTask': 0x073c,       # ScreenRoutineTask .eq $073c    (asm 400)
    'StarFlagTaskControl': 0x0746,     # StarFlagTaskControl .eq $0746  (asm 409)
    'TimerControl': 0x0747,            # TimerControl .eq $0747         (asm 410)
    'AreaType': 0x074e,                # AreaType .eq $074e             (asm 414)
    'AltEntranceControl': 0x0752,      # AltEntranceControl .eq $0752   (asm 418)
    'FetchNewGameTimerFlag': 0x0757,   # FetchNewGameTimerFlag .eq $0757(asm 423)
    'NumberOfLives': 0x075a,           # NumberOfLives .eq $075a        (asm 427)
    'HalfwayPage': 0x075b,             # HalfwayPage .eq $075b          (asm 428)
    'LevelNumber': 0x075c,             # LevelNumber .eq $075c          (asm 429)
    'WorldNumber': 0x075f,             # WorldNumber .eq $075f          (asm 432)
    'AreaNumber': 0x0760,              # AreaNumber .eq $0760           (asm 433)
    'OperMode': 0x0770,                # OperMode .eq $0770             (asm 443)
    'OperMode_Task': 0x0772,           # OperMode_Task .eq $0772        (asm 444)
    'GamePauseStatus': 0x0776,         # GamePauseStatus .eq $0776      (asm 448)
    'IntervalTimerControl': 0x077f,    # IntervalTimerControl .eq $077f (asm 453)
    'Timers': 0x0780,                  # Timers .eq $0780 {addr/36}     (asm 455)
    'GameTimerCtrlTimer': 0x0787,      # GameTimerCtrlTimer .eq $0787   (asm 462)
    'ScrollIntervalTimer': 0x0795,     # ScrollIntervalTimer .eq $0795  (asm 469)
    'EnemyIntervalTimer': 0x0796,      # EnemyIntervalTimer .eq $0796   (asm 470)
    'StarInvincibleTimer': 0x079f,     # StarInvincibleTimer .eq $079f  (asm 473)
    'ScreenTimer': 0x07a0,             # ScreenTimer .eq $07a0          (asm 474)
    'WorldEndTimer': 0x07a1,           # WorldEndTimer .eq $07a1        (asm 475)
    'GameTimerDisplay': 0x07f8,        # GameTimerDisplay .eq $07f8 {addr/3} (asm 504)
}

# OperMode values (equates): GameModeValue=1, VictoryModeValue=2, GameOverModeValue=3 (asm 26/30/33).
OP_TITLE, OP_GAME, OP_VICTORY, OP_GAMEOVER = 0, 1, 2, 3

# GameEngineSubroutine dispatch table at $b04a (asm 4940-4948): index -> routine.
GES_NAMES = {
    0x00: 'Entrance_GameTimerSetup', 0x01: 'Vine_AutoClimb', 0x02: 'SideExitPipeEntry',
    0x03: 'VerticalPipeEntry', 0x04: 'FlagpoleSlide', 0x05: 'PlayerEndLevel',
    0x06: 'PlayerLoseLife', 0x07: 'PlayerEntrance', 0x08: 'PlayerCtrlRoutine',
    0x09: 'PlayerChangeSize', 0x0a: 'PlayerInjuryBlink', 0x0b: 'PlayerDeath',
    0x0c: 'PlayerFireFlower',
}

# Event label: a *pure function of the milestone tuple* so the Lean and Python tables can be
# compared row for row without re-deriving history. Order matters; both impls use this order.
def event_of(oper, task, ges):
    if oper == OP_VICTORY:
        return 'axe'                      # OperMode=2, set by HandleAxeMetatile at $de0e
    if oper == OP_GAME and task == 3 and ges == 8:
        return 'control'                  # 1-1 control: OperMode=1, OperMode_Task=3, GES=8
    if oper == 0:
        return 'load'                     # level-load screen (OperMode 0)
    if oper == OP_GAMEOVER:
        return 'gameover'
    if oper == OP_GAME:
        if ges == 3: return 'pipe'        # VerticalPipeEntry, $b1e5
        if ges == 2: return 'pipeexit'    # SideExitPipeEntry, $b206
        if ges == 4: return 'slide'       # FlagpoleSlide, $b2a4
        if ges == 5: return 'endlevel'    # PlayerEndLevel, $b2ca
        if ges == 7: return 'entrance'    # PlayerEntrance, $b069
        if ges == 8: return 'ctrl'        # PlayerCtrlRoutine, $b0e9
        if ges == 0: return 'timerinit'   # Entrance_GameTimerSetup, $9141
        if ges == 6: return 'lose'        # PlayerLoseLife, $91cd
        if ges == 0x0b: return 'death'    # PlayerDeath, $b269
    return ''

COLS = ['frame', 'world', 'level', 'area', 'oper', 'task', 'ges', 'itc', 'px', 'py', 'state',
        'event']


def r8(ram, name):
    return int(ram[ADDR[name]])


def px_abs(ram):
    return r8(ram, 'Player_PageLoc') * 256 + r8(ram, 'Player_X_Position')


def py_abs(ram):
    return r8(ram, 'Player_Y_HighPos') * 256 + r8(ram, 'Player_Y_Position')


def tuple_of(ram):
    return (r8(ram, 'WorldNumber'), r8(ram, 'LevelNumber'), r8(ram, 'AreaNumber'),
            r8(ram, 'OperMode'), r8(ram, 'OperMode_Task'), r8(ram, 'GameEngineSubroutine'))


def row(frm, ram):
    w, l, a, op, task, ges = tuple_of(ram)
    return [frm, w, l, a, op, task, ges, r8(ram, 'IntervalTimerControl'), px_abs(ram),
            py_abs(ram), r8(ram, 'Player_State'), event_of(op, task, ges)]


def milestones(frames):
    """One row per frame whose (W,L,A,OperMode,Task,GES) tuple differs from the previous frame."""
    rows, prev = [], None
    for i in range(len(frames)):
        ram = frames[i]
        t = tuple_of(ram)
        if t != prev:
            rows.append(row(i, ram))
            prev = t
    return rows


def is_control(ram):
    return (r8(ram, 'OperMode') == OP_GAME and r8(ram, 'OperMode_Task') == 3
            and r8(ram, 'GameEngineSubroutine') == 8)


def is_axe(ram):
    return r8(ram, 'OperMode') == OP_VICTORY


def first_index(frames, pred):
    for i in range(len(frames)):
        if pred(frames[i]):
            return i
    return None


def objective(frames):
    """Frames from the first 1-1 control frame to the first OperMode=2 (axe) frame.

    Returns (control_frame, axe_frame, frames) or None."""
    c = first_index(frames, is_control)
    if c is None:
        return None
    a = first_index(frames[c:], is_axe)
    if a is None:
        return None
    return (c, c + a, a)


def csv_text(rows):
    out = [','.join(COLS)]
    out += [','.join(str(c) for c in r) for r in rows]
    return '\n'.join(out) + '\n'


def load_dump(path, n=None):
    """Read a raw RAM dump: 2048 bytes per frame, concatenated (Main.lean `replay` output)."""
    buf = np.fromfile(path, dtype=np.uint8)
    assert buf.size % RAM_SIZE == 0, f'{path}: size {buf.size} is not a multiple of {RAM_SIZE}'
    frames = buf.reshape(-1, RAM_SIZE)
    return frames if n is None else frames[:n]


def fm2_pads(path):
    """FM2 -> one byte per frame in the pad bit order of Main.lean (R=1,L=2,D=4,U=8,St=16,Sel=32,B=64,A=128)."""
    import os, sys
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from fm2 import parse_fm2
    return bytes(m for _, m in parse_fm2(path))


def main(argv=None):
    """CLI: python tools/smb_ram.py milestones DUMP.bin [--csv OUT.csv]   (independent G3 check)."""
    import argparse
    ap = argparse.ArgumentParser(description="SMB RAM accessors / milestone table / objective")
    ap.add_argument("cmd", choices=["milestones", "addresses"])
    ap.add_argument("dump", nargs="?", help="raw 2 KiB-per-frame RAM dump (milestones only)")
    ap.add_argument("--csv", help="write the milestone CSV here instead of stdout")
    a = ap.parse_args(argv)
    if a.cmd == "addresses":
        for name, addr in ADDR.items():
            print(f"{name} ${addr:04x}")
        return
    frames = load_dump(a.dump)
    rows = milestones(frames)
    text = csv_text(rows)
    c, ax, n = objective(frames)
    obj = f"OBJ control={c} axe={ax} frames={n}"
    if a.csv:
        with open(a.csv, "w", encoding="utf-8", newline="") as f:
            f.write(text)
        print(obj)
        print(f"wrote {a.csv} ({len(rows)} rows)", file=sys.stderr)
    else:
        print(text + obj)


if __name__ == "__main__":
    import sys
    main()
