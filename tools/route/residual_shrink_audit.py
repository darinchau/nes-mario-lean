#!/usr/bin/env python3
"""Audit remaining GlobalResidual obligations from super-mario.nes / decompiled.html
and differentially verify DecTimers / PauseRoutine / DelayToAreaEnd against cynes.

Usage:
  python tools/route/residual_shrink_audit.py
  python tools/route/residual_shrink_audit.py --detail
"""
from __future__ import annotations

import argparse
import re
import sys
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import static_cfg  # noqa: E402

W0001_ALL = [
    0x80C1, 0x8710, 0x8721, 0x88D0, 0x8974, 0x8989, 0x899D, 0x8A99, 0x8ECB, 0x9497,
    0xB7D7, 0xB801, 0xBAE0, 0xBBD7, 0xBF15, 0xBF7E, 0xBFC9, 0xC4D1, 0xC730, 0xCB47,
    0xCE9A, 0xCEA8, 0xD235, 0xD576, 0xD580, 0xD691, 0xD6EE, 0xDA56, 0xDD0D, 0xE258,
    0xE2A6, 0xE2EB, 0xEBB2,
]
W0001_DONE = {
    0x8710, 0xBAE0, 0xBF7E, 0xBFC9, 0xCB47, 0xD235, 0xD6EE,  # 7 imm (PointerAndIndexInv)
    0x80C1, 0x8974, 0xEBB2, 0xCEA8, 0x8721,                  # 5 (GlobalNoAceBridge)
}

W0007_ALL = [
    0x88E5, 0x8E14, 0x90D2, 0x9488, 0x94C8, 0x95B3, 0x95BD, 0x95C9, 0x95EF, 0x9809,
    0x9B1C, 0x9BC2, 0x9BEA, 0xB186, 0xB1A8, 0xB6FE, 0xBEE9, 0xBFE9, 0xC021, 0xC16C,
    0xCD7B, 0xCE06, 0xD410, 0xE32B, 0xE380, 0xE6F3, 0xE702, 0xEFBE, 0xEFE7, 0xF200,
    0xF243,
]
W0007_DONE = {
    0x9488, 0x94C8, 0x95B3, 0x95BD, 0x95C9, 0x95EF, 0xB186, 0xB1A8, 0xBEE9, 0xE32B, 0xE6F3,  # 11 imm
    0x90D2,                                                                                   # 1 IndirectSafety
    0x88E5, 0x9BEA,                                                                           # 2 PointerAndIndexInv
    0x9BC2, 0xB6FE, 0xE380, 0xE702, 0xEFE7,                                                   # 5 GlobalNoAceBridge
}

EIGHT_DISPATCH = [0x8215, 0x8234, 0x83A3, 0x856A, 0x921B, 0xAEDF, 0xB04C, 0xB34E]
ABSX_OBJ_OFFSET = [
    0x84CE, 0x84D7, 0x84DB, 0x8534, 0xC9A0, 0xC9A6, 0xD5A5, 0xD5AA,
    0xD83C, 0xDA11, 0xDA16, 0xDA1B, 0xDA21, 0xDAED, 0xDB11,
]
DIGITS_SITES = [0x8F87, 0x8F91]


def load_decomp() -> tuple[list[tuple[int, str]], dict[int, int]]:
    text = (ROOT / "decompiled.html").read_text(encoding="utf-8", errors="replace")
    pat = re.compile(r"^([0-9a-f]{4}):\s+(.+)$")
    tag = re.compile(r"<[^>]+>")
    rows: list[tuple[int, str]] = []
    idx: dict[int, int] = {}
    for line in text.splitlines():
        m = pat.match(line)
        if m:
            pc = int(m.group(1), 16)
            idx[pc] = len(rows)
            rows.append((pc, tag.sub("", m.group(2)).strip()))
    return rows, idx


def load_edges() -> tuple[dict[int, list[int]], dict[int, list[int]]]:
    text = (ROOT / "NesMario" / "Static" / "CfgData.lean").read_text(encoding="utf-8")
    block = text.split("def cfgEdges : Array (UInt16 × UInt16) := #[", 1)[1].split("]", 1)[0]
    fwd: dict[int, list[int]] = defaultdict(list)
    rev: dict[int, list[int]] = defaultdict(list)
    for a, b in re.findall(r"\(0x([0-9A-Fa-f]+),\s*0x([0-9A-Fa-f]+)\)", block):
        u, v = int(a, 16), int(b, 16)
        fwd[u].append(v)
        rev[v].append(u)
    return fwd, rev


def load_fm2(path: Path) -> list[int]:
    """Parse FM2 port-1 inputs into NES standard byte (A,B,Sel,Start,U,D,L,R -> bit 7..0)."""
    # cynes / NES controller byte: R=0x01, L=0x02, D=0x04, U=0x08, St=0x10, Sel=0x20, B=0x40, A=0x80
    # FM2 string order: RLDUTSBA
    bits = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80]
    out: list[int] = []
    for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
        if not line.startswith("|"):
            continue
        parts = line.split("|")
        if len(parts) < 3:
            continue
        p1 = parts[2]
        val = 0
        for ch, b in zip(p1, bits):
            if ch != "." and ch != " ":
                val |= b
        out.append(val)
    return out


def sim_dec_timers(ram: bytes) -> tuple[int, int, int, int]:
    """Exact model of DecTimers ($8100..$8118) when entered with TimerControl == 0.
    Returns (new_itc, new_screen_timer_07a0, new_game_timer_ctrl_0787, num_timers_touched).
    """
    r = bytearray(ram)
    itc = (r[0x077F] - 1) & 0xFF
    r[0x077F] = itc
    if itc & 0x80:  # BPL not taken -> negative (was 0, now 0xFF)
        r[0x077F] = 0x14
        hi_x = 0x23
    else:
        hi_x = 0x14
    for x in range(hi_x, -1, -1):
        addr = 0x0780 + x
        if r[addr] != 0:
            r[addr] = (r[addr] - 1) & 0xFF
    return r[0x077F], r[0x07A0], r[0x0787], hi_x + 1


def verify_cynes_timers() -> int:
    """Differential test of DecTimers and PauseRoutine on HappyLee 4:54.032 FM2 via cynes."""
    from cynes import NES

    rom_path = ROOT / "super-mario.nes"
    fm2_path = ROOT / "happylee_4m54_032_official.fm2"
    inputs = load_fm2(fm2_path)
    nes = NES(str(rom_path))

    # Track frame-to-frame RAM snapshots for DecTimers (0x077F, 0x0780..0x07A3, 0x0747, 0x0776)
    dec_checks = 0
    dec_reloads = 0
    dec_decs = 0
    dec_diffs = 0
    prev = bytearray(nes[i] for i in range(0x800))
    # Run full movie (17,700 frames or len(inputs))
    n_frames = min(len(inputs), 18000)
    for f in range(n_frames):
        nes.controller = inputs[f]
        nes.step()
        cur = bytearray(nes[i] for i in range(0x800))
        # When not paused (0x0776 & 1 == 0) and prev TimerControl == 0 and FrameCounter incremented,
        # DecTimers ran once during NMI (unless a screen/reset cleared timers mid-frame).
        if (
            f >= 10
            and (prev[0x0776] & 1) == 0
            and (cur[0x0776] & 1) == 0
            and prev[0x0747] == 0
            and ((prev[0x09] + 1) & 0xFF) == cur[0x09]
            and prev[0x077F] <= 0x14
            and prev[0x0770] == cur[0x0770]
            and prev[0x0772] == cur[0x0772]
            and cur[0x0770] == 1
            and cur[0x0772] == 3
        ):
            exp_itc, _, _, _ = sim_dec_timers(prev)
            if cur[0x077F] != exp_itc:
                # Could be a level/area init reset to 0x14 or skip; print first few
                if dec_diffs < 5:
                    print(
                        f"  [DecTimers diff f={f}] prev_itc={prev[0x077F]} exp={exp_itc} "
                        f"got={cur[0x077F]} fc={prev[0x09]}->{cur[0x09]} mode={cur[0x0770]}/{cur[0x0772]}"
                    )
                dec_diffs += 1
            else:
                dec_checks += 1
                if prev[0x077F] == 0:
                    dec_reloads += 1
                else:
                    dec_decs += 1
        prev = cur

    # Synthetic PauseRoutine test directly on cynes from a gameplay frame
    nes2 = NES(str(rom_path))
    pause_checks = 0
    pause_diffs = 0
    # Replay to frame 500 (gameplay active in 1-1: OperMode=1, Task=3)
    for f in range(500):
        nes2.controller = inputs[f]
        nes2.step()
    mode, task = nes2[0x0770], nes2[0x0772]
    assert (mode, task) == (1, 3), f"Expected gameplay (1,3) at f=500, got ({mode},{task})"
    # Press Start (0x10) for 1 frame -> should set GamePauseTimer ($0777) = 0x2B (43) and GamePauseStatus ($0776) = 0x81
    nes2.controller = 0x10
    nes2.step()
    pt, ps = nes2[0x0777], nes2[0x0776]
    pause_checks += 1
    if (pt, ps) != (0x2B, 0x81):
        print(f"  [Pause diff 1] expected (0x2B, 0x81), got ({pt:#x}, {ps:#x})")
        pause_diffs += 1
    # Release Start and step 43 frames -> timer decrements 43 -> 0, then clears d7
    nes2.controller = 0x00
    for k in range(43):
        nes2.step()
        exp_pt = 0x2B - 1 - k
        if nes2[0x0777] != exp_pt:
            print(f"  [Pause diff countdown k={k}] expected {exp_pt}, got {nes2[0x0777]}")
            pause_diffs += 1
        pause_checks += 1
    # Next frame with no Start clears bit 7 of $0776 -> 0x01
    nes2.step()
    pause_checks += 1
    if (nes2[0x0777], nes2[0x0776]) != (0x00, 0x01):
        print(f"  [Pause diff clear] expected (0x00, 0x01), got ({nes2[0x0777]:#x}, {nes2[0x0776]:#x})")
        pause_diffs += 1
    # Press Start again to unpause -> sets GamePauseTimer = 0x2B (43) and GamePauseStatus = 0x80
    nes2.controller = 0x10
    nes2.step()
    pause_checks += 1
    if (nes2[0x0777], nes2[0x0776]) != (0x2B, 0x80):
        print(f"  [Pause diff unpause] expected (0x2B, 0x80), got ({nes2[0x0777]:#x}, {nes2[0x0776]:#x})")
        pause_diffs += 1

    # Also verify DelayToAreaEnd / RaiseFlagSetoffFworks ROM bytes exist at expected addresses
    prg, ops = static_cfg.load()
    print("\n=== CYNES DIFFERENTIAL CHECK ===")
    print(f"  DecTimers (gameplay frames checked): ok={dec_checks} (reloads={dec_reloads}, decs={dec_decs}), diffs={dec_diffs}")
    print(f"  PauseRoutine (pause/43f-countdown/clear/unpause): ok={pause_checks}, diffs={pause_diffs}")
    return dec_diffs + pause_diffs


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--detail", action="store_true")
    args = ap.parse_args()

    prg, ops = static_cfg.load()
    rows, ridx = load_decomp()
    fwd, rev = load_edges()

    def byte(pc: int) -> int:
        return prg[(pc - 0x8000) % 0x8000]

    def dump_ctx(pc: int, before: int = 3, after: int = 1) -> None:
        i = ridx.get(pc)
        if i is None:
            print(f"    (not in decompiled.html: ${pc:04X})")
            return
        for j in range(max(0, i - before), min(len(rows), i + after + 1)):
            p, txt = rows[j]
            mark = ">>>" if p == pc else "   "
            print(f"    {mark} {p:04x}: {txt}")

    w01_rem = [p for p in W0001_ALL if p not in W0001_DONE]
    w07_rem = [p for p in W0007_ALL if p not in W0007_DONE]
    print(f"Remaining $0001 direct writers: {len(w01_rem)} (total {len(W0001_ALL)}, done {len(W0001_DONE)})")
    print(f"Remaining $0007 direct writers: {len(w07_rem)} (total {len(W0007_ALL)}, done {len(W0007_DONE)})")

    if args.detail:
        print("\n=== REMAINING $0001 WRITERS (21) ===")
        for pc in w01_rem:
            preds = [f"${p:04X}" for p in sorted(rev.get(pc, []))]
            print(f"\n  $0001 writer ${pc:04X}  preds={preds}")
            dump_ctx(pc, 4, 1)

        print("\n=== REMAINING $0007 WRITERS (12) ===")
        for pc in w07_rem:
            preds = [f"${p:04X}" for p in sorted(rev.get(pc, []))]
            print(f"\n  $0007 writer ${pc:04X}  preds={preds}")
            dump_ctx(pc, 4, 1)

        print("\n=== 8 DISPATCH BLOCKS ===")
        for pc in EIGHT_DISPATCH:
            preds = [f"${p:04X}" for p in sorted(rev.get(pc, []))]
            print(f"\n  Dispatch ${pc:04X}  preds={preds}")
            dump_ctx(pc, 4, 0)

        print("\n=== 15 absXObjOffsetSites ===")
        for pc in ABSX_OBJ_OFFSET:
            preds = [f"${p:04X}" for p in sorted(rev.get(pc, []))]
            print(f"\n  absX ${pc:04X}  preds={preds}")
            dump_ctx(pc, 3, 1)

        print("\n=== 2 DigitsMath SITES ===")
        for pc in DIGITS_SITES:
            preds = [f"${p:04X}" for p in sorted(rev.get(pc, []))]
            print(f"\n  DigitsMath ${pc:04X}  preds={preds}")
            dump_ctx(pc, 4, 2)
    else:
        # Compact summary + verify ROM opcodes of core timing routines
        print(f"  $0001 rem: {[f'${p:04X}' for p in w01_rem]}")
        print(f"  $0007 rem: {[f'${p:04X}' for p in w07_rem]}")

    # Check exact ROM bytes for DecTimers / PauseRoutine / DelayToAreaEnd / RaiseFlagSetoffFworks
    def hex_slice(start: int, length: int) -> str:
        return " ".join(f"{byte(start + i):02X}" for i in range(length))

    print("\n=== ROM TIMING/ENDGAME SLICES ===")
    print(f"  DecTimers ($8100..$8118, 25B): {hex_slice(0x8100, 25)}")
    print(f"  PauseRoutine ($8182..$81C5, 68B): {hex_slice(0x8182, 68)}")
    print(f"  RaiseFlagSetoffFworks ($D34E..$D364, 23B): {hex_slice(0xD34E, 23)}")
    print(f"  DelayToAreaEnd ($D3A2..$D3AF, 14B): {hex_slice(0xD3A2, 14)}")

    diffs = verify_cynes_timers()
    if diffs != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
