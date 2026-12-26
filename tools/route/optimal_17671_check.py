#!/usr/bin/env python3
"""Verify $91BD HalfwayPageNybbles (and note $AF28), all $077A/$0753/$075B/$075C/$075F/$0760
PRG writers, 2-player mode equivalence/penalty, and death-warp / halfway-page behavior in cynes.
"""
import pathlib
import sys

import cynes

ROOT = pathlib.Path(__file__).resolve().parents[2]
ROM_PATH = ROOT / "super-mario.nes"
FM2_PATH = ROOT / "happylee_4m54_032_official.fm2"
sys.path.insert(0, str(ROOT / "tools"))
from fm2 import parse_fm2
from replay import boot as cynes_boot

# Standard NES controller bit order in cynes (matches tools/smb_milestones.py / fceux fm2):
# FM2 string order is RLDUTSBA -> NES bitmask A=0x80? Wait: let's match cynes.NES_INPUT_*!
# Check via SMB1 title screen Start button: in cynes, NES_INPUT_START = 0x10, SELECT = 0x20,
# B = 0x40, A = 0x80, UP = 0x08, DOWN = 0x04, LEFT = 0x02, RIGHT = 0x01.
FM2_BITS = [
    ("R", 0x01),
    ("L", 0x02),
    ("D", 0x04),
    ("U", 0x08),
    ("T", 0x10),  # Start
    ("S", 0x20),  # Select
    ("B", 0x40),
    ("A", 0x80),
]

EXPECTED_HALFWAY = [
    0x56, 0x40, 0x65, 0x70, 0x66, 0x40, 0x66, 0x40,
    0x66, 0x40, 0x66, 0x60, 0x65, 0x70, 0x00, 0x00,
]

WRITE_OPS = {
    0x8D: "STA", 0x8E: "STX", 0x8C: "STY", 0xEE: "INC", 0xCE: "DEC",
    0x9D: "STA,X", 0x99: "STA,Y", 0xFE: "INC,X", 0xDE: "DEC,X",
    0x0E: "ASL", 0x2E: "ROL", 0x4E: "LSR", 0x6E: "ROR",
}
READ_OPS = {
    0xAD: "LDA", 0xAE: "LDX", 0xAC: "LDY", 0xCD: "CMP", 0xEC: "CPX", 0xCC: "CPY",
    0xBD: "LDA,X", 0xB9: "LDA,Y", 0xBE: "LDX,Y", 0xBC: "LDY,X", 0x2C: "BIT",
    0x0D: "ORA", 0x2D: "AND", 0x4D: "EOR", 0x6D: "ADC", 0xED: "SBC",
}


def load_fm2(path: pathlib.Path):
    return parse_fm2(str(path))


def scan_abs(prg: bytes, addr: int):
    lo, hi = addr & 0xFF, (addr >> 8) & 0xFF
    writes, reads, other = [], [], []
    for i in range(len(prg) - 2):
        if prg[i + 1] == lo and prg[i + 2] == hi:
            op = prg[i]
            pc = 0x8000 + i
            if op in WRITE_OPS:
                writes.append((pc, WRITE_OPS[op], op))
            elif op in READ_OPS:
                reads.append((pc, READ_OPS[op], op))
            else:
                other.append((pc, hex(op)))
    return writes, reads, other


def verify_rom():
    rom = ROM_PATH.read_bytes()
    assert rom[:4] == b"NES\x1a", "bad iNES magic"
    prg = rom[16 : 16 + 32768]

    print("=== 1. HalfwayPageNybbles ($91BD vs $AF28) ===")
    hw_91bd = list(prg[0x91BD - 0x8000 : 0x91BD - 0x8000 + 16])
    hw_af28 = list(prg[0xAF28 - 0x8000 : 0xAF28 - 0x8000 + 16])
    print(f"PRG[$91BD..$91CC] = {[hex(b) for b in hw_91bd]}")
    print(f"PRG[$AF28..$AF37] = {[hex(b) for b in hw_af28]} (NOT HalfwayPageNybbles; code bytes)")
    assert hw_91bd == EXPECTED_HALFWAY, f"mismatch: {hw_91bd}"
    assert hw_af28 != EXPECTED_HALFWAY, "unexpected match at $AF28"

    table = []
    for w in range(8):
        row = []
        for l in range(4):
            b = hw_91bd[w * 2 + (1 if (l & 2) else 0)]
            page = (b & 0x0F) if (l & 1) else ((b >> 4) & 0x0F)
            row.append(page)
        table.append(row)
        print(f"  World {w + 1}: {row}")
    assert table[7] == [0, 0, 0, 0], "World 8 must have all-zero halfway pages"
    assert all(row[3] == 0 for row in table), "All -4 castles must have halfway page 0"

    print("\n=== 2. Exact ROM instruction checks ===")
    slices = {
        "SelectBLogic_077A ($828E..$829B)": (0x828E, [0xAD, 0x7A, 0x07, 0x49, 0x01, 0x8D, 0x7A, 0x07, 0x20, 0x25, 0x83, 0x4C, 0xBB, 0x82]),
        "GoContinue ($830E..$831C)": (0x830E, [0x8D, 0x5F, 0x07, 0x8D, 0x66, 0x07, 0xA2, 0x00, 0x8E, 0x60, 0x07, 0x8E, 0x67, 0x07, 0x60]),
        "PlayerLoseLife ($91CD..$91E8)": (0x91CD, [0xEE, 0x74, 0x07, 0xA9, 0x00, 0x8D, 0x22, 0x07, 0xA9, 0x80, 0x85, 0xFC, 0xCE, 0x5A, 0x07, 0x10, 0x0B, 0xA9, 0x00, 0x8D, 0x72, 0x07, 0xA9, 0x03, 0x8D, 0x70, 0x07, 0x60]),
        "StillInGame_HW ($91E9..$9217)": (0x91E9, [0xAD, 0x5F, 0x07, 0x0A, 0xAA, 0xAD, 0x5C, 0x07, 0x29, 0x02, 0xF0, 0x01, 0xE8, 0xBC, 0xBD, 0x91, 0xAD, 0x5C, 0x07, 0x4A, 0x98, 0xB0, 0x04, 0x4A, 0x4A, 0x4A, 0x4A, 0x29, 0x0F, 0xCD, 0x1A, 0x07, 0xF0, 0x04, 0x90, 0x02, 0xA9, 0x00, 0x8D, 0x5B, 0x07, 0x20, 0x82, 0x92, 0x4C, 0x64, 0x92]),
        "TransposePlayers ($9282..$92A9)": (0x9282, [0x38, 0xAD, 0x7A, 0x07, 0xF0, 0x21, 0xAD, 0x61, 0x07, 0x30, 0x1C, 0xAD, 0x53, 0x07, 0x49, 0x01, 0x8D, 0x53, 0x07, 0xA2, 0x06, 0xBD, 0x5A, 0x07, 0x48, 0xBD, 0x61, 0x07, 0x9D, 0x5A, 0x07, 0x68, 0x9D, 0x61, 0x07, 0xCA, 0x10, 0xEF, 0x18, 0x60]),
    }
    for name, (addr, exp) in slices.items():
        got = list(prg[addr - 0x8000 : addr - 0x8000 + len(exp)])
        assert got == exp, f"{name} mismatch: {got}"
        print(f"  OK: {name} ({len(exp)} bytes)")

    print("\n=== 3. Full 32 KiB PRG scan ===")
    targets = [
        ("NumberOfPlayers $077A", 0x077A, [0x8293]),
        ("CurrentPlayer $0753", 0x0753, [0x9292]),
        ("HalfwayPage $075B", 0x075B, [0x914A, 0x920F, 0xB321]),
        ("LevelNumber $075C", 0x075C, [0x8472, 0xB2FD, 0xDF3E]),
        ("WorldNumber $075F", 0x075F, [0x830E, 0x8478, 0xDF26]),
        ("AreaNumber $0760", 0x0760, [0x8316, 0x846F, 0xB315, 0xDF3B]),
        ("WorldSelectEnable $07FC", 0x07FC, [0x8493]),
        ("ContinueWorld $07FD", 0x07FD, [0x9254]),
    ]
    for label, addr, exp_writes in targets:
        w, r, o = scan_abs(prg, addr)
        w_pcs = [pc for pc, _, _ in w]
        print(f"  {label}: writes={[(hex(pc), mn) for pc, mn, _ in w]} reads={[hex(pc) for pc, _, _ in r]} non-instr={[(hex(pc), op) for pc, op in o]}")
        assert w_pcs == exp_writes, f"{label} writers mismatch: got {[hex(x) for x in w_pcs]}, exp {[hex(x) for x in exp_writes]}"

    # Check all JSR $9282 (TransposePlayers) callers
    jsr_9282 = [0x8000 + i for i in range(len(prg) - 2) if prg[i] == 0x20 and prg[i + 1] == 0x82 and prg[i + 2] == 0x92]
    print(f"  JSR TransposePlayers ($9282): {[hex(x) for x in jsr_9282]}")
    assert jsr_9282 == [0x9212, 0x924C]

    # Check all JSR $830E (GoContinue) callers
    jsr_830e = [0x8000 + i for i in range(len(prg) - 2) if prg[i] == 0x20 and prg[i + 1] == 0x0E and prg[i + 2] == 0x83]
    print(f"  JSR GoContinue ($830E): {[hex(x) for x in jsr_830e]}")
    assert jsr_830e == [0x82A6, 0x82E3]

    # Check GameTextOffsets ($87FE) & Chk2Players ($8815) & CheckPlayerName ($885F)
    print(f"  Chk2Players ($880B..$881D): {[hex(b) for b in prg[0x880B - 0x8000 : 0x881E - 0x8000]]}")
    assert list(prg[0x880B - 0x8000 : 0x881B - 0x8000]) == [
        0xC0, 0x04, 0x90, 0x0C, 0xC0, 0x08, 0x90, 0x02,
        0xA0, 0x08, 0xAD, 0x7A, 0x07, 0xD0, 0x01, 0xC8,
    ]
    return table


def is_ctrl(nes):
    return nes[0x0770] == 1 and nes[0x0772] == 3 and nes[0x000E] == 8


def ram_tuple(nes):
    return (
        int(nes[0x075F]), int(nes[0x075C]), int(nes[0x0760]),
        int(nes[0x0770]), int(nes[0x0772]), int(nes[0x000E]),
        int(nes[0x071A]), int(nes[0x006D]), int(nes[0x0086]),
        int(nes[0x075B]), int(nes[0x077A]), int(nes[0x0753]),
    )


def verify_cynes(hw_table):
    print("\n=== 4. Live cynes verification ===")
    fm2 = load_fm2(FM2_PATH)
    nes = cynes_boot()

    # Check boot flags
    print(f"  Boot $077A={nes[0x077A]} $0753={nes[0x0753]} $07FC={nes[0x07FC]} $07FD={nes[0x07FD]} (w,l,a)=({nes[0x075F]},{nes[0x075C]},{nes[0x0760]})")

    ctrl_f = None
    axe_f = None
    saves = {}
    target_checks = [
        # (name, world, level, area, min_screen_page, target_frame_hint)
        ("1-1_pre_hw", 0, 0, 0, 2, 700),
        ("1-1_post_hw", 0, 0, 0, 6, 1700),
        ("1-2_main_post_hw", 0, 1, 2, 6, 2900),
        ("1-2_warp_area", 0, 1, 2, 10, 3550),
        ("4-1_post_hw", 3, 0, 0, 6, 5000),
        ("4-2_main_post_hw", 3, 1, 2, 6, 7400),
        ("8-1_late", 7, 0, 0, 12, 9500),
        ("8-2_late", 7, 1, 1, 8, 12000),
        ("8-3_late", 7, 2, 2, 8, 14000),
        ("8-4_late", 7, 3, 3, 10, 16800),
    ]
    start_press_f = None
    for f, (cmd, mask) in enumerate(fm2):
        if start_press_f is None and (mask & 0x10):
            start_press_f = f
        nes.controller = mask
        nes.step()
        if ctrl_f is None and is_ctrl(nes):
            ctrl_f = f
        if axe_f is None and nes[0x0770] == 2:
            axe_f = f
            break
        for name, w, l, a, min_pg, hint in target_checks:
            if name not in saves and f >= hint and is_ctrl(nes):
                if nes[0x075F] == w and nes[0x075C] == l and nes[0x0760] == a and nes[0x071A] >= min_pg:
                    saves[name] = (f, nes.save(), ram_tuple(nes))

    assert ctrl_f is not None and axe_f is not None
    obj_1p = axe_f - ctrl_f
    print(f"  1P baseline: start_press={start_press_f} ctrl={ctrl_f} axe={axe_f} objective={obj_1p}")
    assert obj_1p == 17671, f"expected 17671, got {obj_1p}"

    # Verify 4-2 warp room specifically too (around 7250..7650)
    nes2 = cynes_boot()
    warp42_save = None
    coin11_save = None
    for f, (cmd, mask) in enumerate(fm2):
        nes2.controller = mask
        nes2.step()
        if coin11_save is None and is_ctrl(nes2) and nes2[0x075F] == 0 and nes2[0x075C] == 0 and nes2[0x0760] == 0 and nes2[0x074E] == 2:
            coin11_save = (f, nes2.save(), ram_tuple(nes2))
        if warp42_save is None and is_ctrl(nes2) and nes2[0x075F] == 3 and nes2[0x075C] == 1 and nes2[0x0760] == 2 and nes2[0x074E] == 1 and nes2[0x071A] >= 1:
            warp42_save = (f, nes2.save(), ram_tuple(nes2))
        if f > 8000:
            break
    if coin11_save:
        saves["1-1_coin_room"] = coin11_save
    if warp42_save:
        saves["4-2_warp_room"] = warp42_save

    # Death-warp / HalfwayPage tests across all captured checkpoints
    print("\n=== 5. Death & HalfwayPage respawn checks (via forced pit fall) ===")
    min_penalty = None
    for name, (f0, state, tup0) in saves.items():
        w0, l0, a0, _, _, _, scr0, px_pg0, px0, _, _, _ = tup0
        nes.load(state)
        # Force a natural pit death on the next frame by placing Mario below the bottom pit threshold.
        nes[0x00B5] = 0x02
        nes[0x00CE] = 0xF0
        nes[0x001D] = 0x00
        saw_lose = False
        hw_at_lose = None
        respawn_f = None
        respawn_tup = None
        for dt in range(1, 600):
            nes.controller = 0
            nes.step()
            if nes[0x000E] == 6:
                saw_lose = True
            if saw_lose and hw_at_lose is None and nes[0x0772] == 1:
                hw_at_lose = int(nes[0x075B])
            if saw_lose and is_ctrl(nes):
                respawn_f = dt
                respawn_tup = ram_tuple(nes)
                break
        assert respawn_f is not None, f"{name}: did not respawn in 600 frames"
        w1, l1, a1, _, _, _, scr1, px_pg1, px1, hw1, _, _ = respawn_tup
        exp_hw = hw_table[w0][l0] if scr0 >= hw_table[w0][l0] else 0
        print(
            f"  {name:18s} f={f0:5d}: ({w0},{l0},{a0}) scr={scr0:2d} px={px_pg0:2d}:{px0:3d}"
            f" --death({respawn_f:3d}f)--> ({w1},{l1},{a1}) scr={scr1:2d} px={px_pg1:2d}:{px1:3d} hw_load={hw_at_lose} (exp={exp_hw})"
        )
        assert (w1, l1, a1) == (w0, l0, a0), f"{name}: route key changed on death!"
        assert scr1 == exp_hw, f"{name}: respawn screen page mismatch got {scr1} exp {exp_hw}"
        assert px_pg1 <= scr0, f"{name}: respawned AHEAD of death screen page!"
        # Also verify penalty >= 151 frames (in fact death + reload is ~250-350f!)
        assert respawn_f >= 151, f"{name}: death+reload too short: {respawn_f}"
        if min_penalty is None or respawn_f < min_penalty:
            min_penalty = respawn_f

    print(f"  Min measured death-to-control penalty across {len(saves)} checkpoints: {min_penalty} frames (>= 151)")

    # 2P mode equivalence & P1-death -> P2-turn check
    print("\n=== 6. 2-Player mode ($077A=1) equivalence & swap check ===")
    nes_2p = cynes_boot()
    assert start_press_f is not None
    # Press Select once title menu is active (just before Start; keep exact Start frame so ITC aligns)
    sel_frame = start_press_f - 4
    ctrl_2p = None
    axe_2p = None
    save_2p_ctrl = None
    for f, (cmd, mask) in enumerate(fm2):
        in_mask = 0x20 if f == sel_frame else mask
        nes_2p.controller = in_mask
        nes_2p.step()
        if ctrl_2p is None and is_ctrl(nes_2p):
            ctrl_2p = f
            save_2p_ctrl = (f, nes_2p.save(), ram_tuple(nes_2p))
            assert nes_2p[0x077A] == 1, f"expected 2P mode ($077A=1), got {nes_2p[0x077A]}"
            assert nes_2p[0x0753] == 0, f"expected P1 active ($0753=0), got {nes_2p[0x0753]}"
        if axe_2p is None and nes_2p[0x0770] == 2:
            axe_2p = f
            break
    # If Select landed before DemoTimer/menu accepted it, retry with a slightly later Start
    if ctrl_2p is None or axe_2p is None:
        raise AssertionError(f"2P replay did not finish (ctrl={ctrl_2p}, axe={axe_2p})")
    obj_2p = axe_2p - ctrl_2p
    print(f"  2P mode (P1 alive): ctrl={ctrl_2p} axe={axe_2p} objective={obj_2p} (vs 1P {obj_1p})")
    if obj_2p < obj_1p:
        print(f"BREAKTHROUGH: 2P faster! {obj_2p} < {obj_1p}")
        sys.exit(2)
    assert obj_2p == obj_1p, f"2P P1 objective differed: {obj_2p} != {obj_1p}"

    # Verify P1 death in 2P mode swaps to P2 at (0,0,0) after > 151 frames
    f2, st2, _ = save_2p_ctrl
    nes_2p.load(st2)
    nes_2p[0x00B5] = 0x02
    nes_2p[0x00CE] = 0xF0
    nes_2p[0x001D] = 0x00
    swap_f = None
    for dt in range(1, 600):
        nes_2p.controller = 0
        nes_2p.step()
        if nes_2p[0x0753] == 1 and is_ctrl(nes_2p):
            swap_f = dt
            break
    assert swap_f is not None, "2P did not swap to P2"
    print(f"  2P P1-death swap to P2: dt={swap_f}f, $0753={nes_2p[0x0753]}, (w,l,a)=({nes_2p[0x075F]},{nes_2p[0x075C]},{nes_2p[0x0760]}), scr={nes_2p[0x071A]}, px={nes_2p[0x006D]}:{nes_2p[0x0086]}")
    assert (nes_2p[0x075F], nes_2p[0x075C], nes_2p[0x0760]) == (0, 0, 0)
    assert swap_f >= 151

    # Also test 2P P1 dying in 1-2 post-halfway: P2 STILL starts at (0, 0, 0)!
    nes_2p_12 = cynes_boot()
    f12_2p = None
    for f, (cmd, mask) in enumerate(fm2):
        in_mask = 0x20 if f == sel_frame else mask
        nes_2p_12.controller = in_mask
        nes_2p_12.step()
        if is_ctrl(nes_2p_12) and nes_2p_12[0x075F] == 0 and nes_2p_12[0x075C] == 1 and nes_2p_12[0x0760] == 2 and nes_2p_12[0x071A] >= 6:
            f12_2p = f
            break
    assert f12_2p is not None and nes_2p_12[0x077A] == 1 and nes_2p_12[0x0753] == 0
    nes_2p_12[0x00B5] = 0x02
    nes_2p_12[0x00CE] = 0xF0
    nes_2p_12[0x001D] = 0x00
    swap12_f = None
    for dt in range(1, 600):
        nes_2p_12.controller = 0
        nes_2p_12.step()
        if nes_2p_12[0x0753] == 1 and is_ctrl(nes_2p_12):
            swap12_f = dt
            break
    assert swap12_f is not None
    print(f"  2P P1-death in 1-2 post-hw -> P2: dt={swap12_f}f, (w,l,a)=({nes_2p_12[0x075F]},{nes_2p_12[0x075C]},{nes_2p_12[0x0760]}), hw={nes_2p_12[0x075B]}, scr={nes_2p_12[0x071A]}")
    assert (nes_2p_12[0x075F], nes_2p_12[0x075C], nes_2p_12[0x0760]) == (0, 0, 0)
    assert nes_2p_12[0x075B] == 0 and nes_2p_12[0x071A] == 0


def main():
    hw_table = verify_rom()
    verify_cynes(hw_table)
    print("\nALL CHECKS PASSED: 0 death-warp shortcuts, 0 2P shortcuts, $91BD verified.")


if __name__ == "__main__":
    main()
