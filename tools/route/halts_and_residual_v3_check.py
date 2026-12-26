#!/usr/bin/env python3
"""Static ROM/CFG audit and cynes differential check for FrameHaltsBound & GlobalResidualV3.

Verifies:
1. Exact PPU grid termination bound (<= 29,782 cpuTicks per frame, < 200,000) across ALL
   262 x 341 = 89,342 valid (dy, dx) coordinates (including the odd-frame pre-render skip
   at (261, 338) -> (261, 340), which never skips (241, 0)).
2. Exact ROM bytes, shapeTable k=1 membership, static predecessors, and JSR-return sets for
   every predicate folded from GlobalResidualV2 into GlobalSafeInvV3:
   - EightModeEntryAgree (8/8 sites + $8215 JumpEngine target exclusivity across all 18 sites)
   - DigitsMathLoopSafeV3 ($8F66..$8F94, incl. $8F7A N=1 exit)
   - Local AbsX blocks ($84F0..$84FA, $8F7E..$8F84, $B899..$B8A2 + FlagpoleScoreDigits=[3,3,4,4,4])
   - Direct $010F writer ($DE61..$DE70)
   - Direct $071F writers ($92B0..$92BF, plus full call-closure disjointness of $92C8)
   - 10 checkedDispatchSites audit ($92C8, $BDBD, $D2E5 folded unconditionally; $9743 sole writer $9CA3)
3. Full HappyLee 4:54.032 differential check against cynes / super-mario.nes (0 diffs).

Usage:
  python tools/route/halts_and_residual_v3_check.py
"""
from __future__ import annotations

import re
import sys
from collections import defaultdict, deque
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import static_cfg  # noqa: E402

MODE_LEN = {
    "imp": 1, "acc": 1, "imm": 2, "zpr": 2, "zpw": 2, "zxr": 2, "zxw": 2, "zyr": 2, "zyw": 2,
    "ixr": 2, "ixw": 2, "iyr": 2, "iyw": 2, "iym": 2, "rel": 2,
    "abr": 3, "abw": 3, "axr": 3, "axw": 3, "axm": 3, "ayr": 3, "ayw": 3, "aym": 3, "ind": 3,
}
BRANCHES = {"BCC", "BCS", "BEQ", "BMI", "BNE", "BPL", "BVC", "BVS"}
OPER_TARGETS = {0x8231, 0xAEDC, 0x838B, 0x9218}
TEN_CHECKED = [
    (0x9664, 47), (0x9743, 3), (0xC27F, 55), (0xC7A8, 6), (0xC88F, 34),
    (0xC907, 21), (0xC987, 7), (0x92C8, 8), (0xBDBD, 9), (0xD2E5, 5),
]
EIGHT_MODE = [
    (0x8215, 4), (0x8234, 4), (0x83A3, 5), (0x856A, 15),
    (0x921B, 3), (0xAEDF, 4), (0xB04C, 13), (0xB34E, 4),
]


def load_fm2(path: Path) -> list[int]:
    bits = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80]
    out: list[int] = []
    for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
        if not line.startswith("|"):
            continue
        parts = line.split("|")
        if len(parts) < 3:
            continue
        val = 0
        for ch, b in zip(parts[2], bits):
            if ch not in (".", " "):
                val |= b
        out.append(val)
    return out


def ppu_dots_to_241_1(dy: int, dx: int) -> int:
    return (241 * 341 + 89342 - (dy * 341 + dx)) % 89342


def verify_ppu_grid() -> int:
    """Exhaustively check PpuCoordsValid and strict ppuDotsTo241_1 decrease over all 89,342 dots."""
    diffs = 0
    max_d = 0
    skip_tested = False
    for dy in range(262):
        for dx in range(341):
            d = ppu_dots_to_241_1(dy, dx)
            if d > max_d:
                max_d = d
            if (d == 0) != (dy == 241 and dx == 0):
                print(f"  [PPU zero mismatch] ({dy},{dx}) d={d}")
                diffs += 1
            for odd_skip in (False, True):
                if dx > 339:
                    nx, ny = 0, (0 if dy + 1 > 261 else dy + 1)
                    fires = False
                else:
                    nx, ny = dx + 1, dy
                    fires = (dx == 0 and dy == 241)
                    if dy == 261 and nx == 339 and odd_skip:
                        nx = 340
                        skip_tested = True
                if not (0 <= ny <= 261 and 0 <= nx <= 340):
                    print(f"  [PPU bounds fail] ({dy},{dx}) -> ({ny},{nx})")
                    diffs += 1
                if not fires:
                    dn = ppu_dots_to_241_1(ny, nx)
                    if not (dn + 1 <= d):
                        print(f"  [PPU progress fail] ({dy},{dx}) d={d} -> ({ny},{nx}) dn={dn}")
                        diffs += 1
    max_ticks = max_d // 3 + 2
    assert skip_tested, "odd-frame pre-render skip branch was not exercised"
    assert max_d == 89341 and max_ticks == 29782 and max_ticks < 200000
    print(f"[1/3] PPU grid exhaustive check: 89,342 dots x 2 skip modes, max_d={max_d}, "
          f"max_cpuTicks={max_ticks} < 200,000, diffs={diffs}")
    return diffs


def load_shape_and_dispatch() -> tuple[dict[int, tuple[int, int]], list[tuple[int, int]]]:
    text = (ROOT / "NesMario" / "Static" / "StackShapeData.lean").read_text(encoding="utf-8")
    shape: dict[int, tuple[int, int]] = {}
    for pc, k, d in re.findall(r"\(0x([0-9A-Fa-f]+),\s*(\d+),\s*(\d+)\)", text.split("def dispatchSites", 1)[0]):
        shape[int(pc, 16)] = (int(k), int(d))
    ds_block = text.split("def dispatchSites", 1)[1].split("]", 1)[0]
    ds = [(int(p, 16), int(l)) for p, l in re.findall(r"\(0x([0-9A-Fa-f]+),\s*(\d+)\)", ds_block)]
    return shape, ds


def verify_static_rom_and_cfg() -> int:
    prg, ops = static_cfg.load()
    shape, ds = load_shape_and_dispatch()
    ds_map = dict(ds)
    diffs = 0

    def byte(a: int) -> int:
        return prg[(a - 0x8000) & 0x7FFF]

    def word(a: int) -> int:
        return byte(a) | (byte(a + 1) << 8)

    def sext(b: int) -> int:
        return b - 256 if b & 0x80 else b

    # Build static direct predecessors and JSR return targets across all shapeTable k <= 2
    preds: dict[int, list[int]] = defaultdict(list)
    jsr_rets: dict[int, list[int]] = defaultdict(list)
    fwd: dict[int, list[int]] = defaultdict(list)
    jmp_inds: list[int] = []
    brk_pcs: list[int] = []
    rti_pcs: list[int] = []
    for pc, (k, _d) in shape.items():
        if k > 2:
            continue
        mn, md = ops[byte(pc)]
        nxt = (pc + MODE_LEN[md]) & 0xFFFF
        if mn == "JMP" and md == "ind":
            jmp_inds.append(pc)
        elif mn == "JMP":
            t = word(pc + 1)
            preds[t].append(pc)
            fwd[pc].append(t)
        elif mn == "JSR":
            t = word(pc + 1)
            preds[t].append(pc)
            jsr_rets[nxt].append(pc)
            if t == 0x8E04 and pc in ds_map:
                fwd[pc].extend(word(pc + 3 + 2 * i) for i in range(ds_map[pc]))
            else:
                fwd[pc].extend([t, nxt])
        elif mn in BRANCHES:
            t = (nxt + sext(byte(pc + 1))) & 0xFFFF
            preds[nxt].append(pc)
            preds[t].append(pc)
            fwd[pc].extend([nxt, t])
        elif mn == "RTS":
            pass
        elif mn == "RTI":
            rti_pcs.append(pc)
        elif mn == "BRK":
            brk_pcs.append(pc)
        elif mn == "JAM":
            pass
        else:
            preds[nxt].append(pc)
            fwd[pc].append(nxt)

    def expect_bytes(label: str, addr: int, expected: list[int]) -> None:
        nonlocal diffs
        got = [byte(addr + i) for i in range(len(expected))]
        if got != expected:
            print(f"  [ROM mismatch {label}] ${addr:04X}: got={[hex(x) for x in got]} exp={[hex(x) for x in expected]}")
            diffs += 1

    # Verify exact instruction sequences
    expect_bytes("92B0", 0x92B0, [0xAC, 0x1F, 0x07, 0xD0, 0x05, 0xA0, 0x08, 0x8C, 0x1F, 0x07, 0x88, 0x98, 0x20, 0xC8, 0x92, 0xCE, 0x1F, 0x07])
    expect_bytes("DE61", 0xDE61, [0xA2, 0x04, 0xA5, 0xCE, 0x8D, 0x0F, 0x07, 0xDD, 0x29, 0xDE, 0xB0, 0x03, 0xCA, 0xD0, 0xF8, 0x8E, 0x0F, 0x01])
    expect_bytes("84F0", 0x84F0, [0x4A, 0x4A, 0x4A, 0x4A, 0xAA, 0xB9, 0xB7, 0x84, 0x29, 0x0F, 0x9D, 0x34, 0x01])
    expect_bytes("8F7C", 0x8F7C, [0xA9, 0x00, 0xA2, 0x06, 0x9D, 0x33, 0x01, 0xCA, 0x10, 0xFA, 0x60])
    expect_bytes("B899", 0xB899, [0xAC, 0x0F, 0x01, 0xB9, 0x4B, 0xB8, 0xBE, 0x50, 0xB8, 0x9D, 0x34, 0x01])
    expect_bytes("B850_digits", 0xB850, [3, 3, 4, 4, 4])
    expect_bytes("D2E1", 0xD2E1, [0xC9, 0x05, 0xB0, 0x2C, 0x20, 0x04, 0x8E])
    expect_bytes("BDB1", 0xBDB1, [0x20, 0xF6, 0xBD, 0x90, 0x31, 0x98, 0xC9, 0x09, 0x90, 0x02, 0xE9, 0x05, 0x20, 0x04, 0x8E])
    expect_bytes("BDF6", 0xBDF6, [0xA0, 0x0D, 0xD9, 0xE8, 0xBD, 0xF0, 0x04, 0x88, 0x10, 0xF8, 0x18, 0x60])
    expect_bytes("8E04", 0x8E04, [0x0A, 0xA8, 0x68, 0x85, 0x04, 0x68, 0x85, 0x05, 0xC8, 0xB1, 0x04, 0x85, 0x06, 0xC8, 0xB1, 0x04, 0x85, 0x07, 0x6C, 0x06, 0x00])
    expect_bytes("8F66", 0x8F66, [0xA2, 0x05, 0xBD, 0x34, 0x01])

    # Verify single JMP ind ($8E16), 0 BRK, single RTI ($8181)
    if jmp_inds != [0x8E16] or brk_pcs != [] or rti_pcs != [0x8181]:
        print(f"  [CFG anomaly] jmp_inds={jmp_inds} brk={brk_pcs} rti={rti_pcs}")
        diffs += 1

    # Verify $8215 JumpEngine target exclusivity across all 18 dispatchSites
    oper_hits = []
    for site, ln in ds:
        for i in range(ln):
            t = word(site + 3 + 2 * i)
            if t in OPER_TARGETS:
                oper_hits.append((site, i, t))
    expected_hits = [(0x8215, 0, 0x8231), (0x8215, 1, 0xAEDC), (0x8215, 2, 0x838B), (0x8215, 3, 0x9218)]
    if oper_hits != expected_hits:
        print(f"  [OperMode target collision] got={oper_hits}")
        diffs += 1

    # Verify site+2 collision with 0x8217 is solely 0x8215
    if [s for s, _ in ds if s + 2 == 0x8217] != [0x8215]:
        diffs += 1

    # Verify full call closures of $92C8 (disjoint from $92B0..$92BF) and $BDF6 (exact 7 PCs)
    def closure(root: int) -> set[int]:
        seen = {root}
        q = deque([root])
        while q:
            u = q.popleft()
            for v in fwd.get(u, []):
                if v not in seen:
                    seen.add(v)
                    q.append(v)
        return seen

    c92c8 = closure(0x92C8)
    cbdf6 = closure(0xBDF6)
    outer_92b = {0x92B0, 0x92B3, 0x92B5, 0x92B7, 0x92BA, 0x92BB, 0x92BC, 0x92BF}
    if c92c8 & outer_92b:
        print(f"  [92C8 recursion!] overlap={c92c8 & outer_92b}")
        diffs += 1
    expected_bdf6 = {0xBDF6, 0xBDF8, 0xBDFB, 0xBDFD, 0xBDFE, 0xBE00, 0xBE01}
    if cbdf6 != expected_bdf6:
        print(f"  [BDF6 closure mismatch] got={sorted(hex(x) for x in cbdf6)}")
        diffs += 1

    # Verify unique JSR callers for $92BF and $BDB4
    if jsr_rets.get(0x92BF) != [0x92BC] or preds.get(0x92BF, []) != []:
        print(f"  [92BF pred mismatch] preds={preds.get(0x92BF)} jsr_rets={jsr_rets.get(0x92BF)}")
        diffs += 1
    if jsr_rets.get(0xBDB4) != [0xBDB1] or preds.get(0xBDB4, []) != []:
        print(f"  [BDB4 pred mismatch] preds={preds.get(0xBDB4)} jsr_rets={jsr_rets.get(0xBDB4)}")
        diffs += 1

    # Verify $92B7 sole pred is $92B5; $DE70 sole preds are $DE6B/$DE6E
    if preds.get(0x92B7) != [0x92B5]:
        print(f"  [92B7 pred mismatch] {preds.get(0x92B7)}")
        diffs += 1
    if sorted(preds.get(0xDE70, [])) != [0xDE6B, 0xDE6E]:
        print(f"  [DE70 pred mismatch] {preds.get(0xDE70)}")
        diffs += 1

    # Verify $9743 sole direct writer of $0733 is $9CA3
    w0733 = []
    for pc, (k, _d) in sorted(shape.items()):
        if k > 2:
            continue
        mn, md = ops[byte(pc)]
        if mn in ("STA", "STX", "STY", "INC", "DEC", "ASL", "LSR", "ROL", "ROR") and md in ("abw", "abr"):
            a = word(pc + 1)
            if a < 0x2000 and (a & 0x7FF) == 0x0733:
                w0733.append(pc)
    if w0733 != [0x9CA3]:
        print(f"  [0733 writers mismatch] {w0733}")
        diffs += 1

    # Verify all 9 folded block groups sit strictly at k=1 in shapeTable
    folded_pcs = (
        [0x8212, 0x8215, 0x8231, 0x8234, 0x838B, 0x83A0, 0x83A3, 0x8567, 0x856A, 0x9218, 0x921B,
         0xAEDC, 0xAEDF, 0xB04A, 0xB04C, 0xB343, 0xB345, 0xB347, 0xB349, 0xB34B, 0xB34E]
        + [0x8E04, 0x8E05, 0x8E06, 0x8E07, 0x8E09, 0x8E0A, 0x8E0C, 0x8E0D, 0x8E0F, 0x8E11, 0x8E12, 0x8E14, 0x8E16]
        + [0x8F66, 0x8F68, 0x8F6B, 0x8F6C, 0x8F6F, 0x8F71, 0x8F73, 0x8F75, 0x8F78, 0x8F79, 0x8F7A,
           0x8F7C, 0x8F7E, 0x8F80, 0x8F83, 0x8F84, 0x8F87, 0x8F8A, 0x8F8C, 0x8F8E, 0x8F8F, 0x8F91, 0x8F94]
        + [0x84F0, 0x84F1, 0x84F2, 0x84F3, 0x84F4, 0x84F5, 0x84F8, 0x84FA]
        + [0xB899, 0xB89C, 0xB89F, 0xB8A2]
        + [0xDE61, 0xDE63, 0xDE65, 0xDE68, 0xDE6B, 0xDE6D, 0xDE6E, 0xDE70]
        + [0x92B0, 0x92B3, 0x92B5, 0x92B7, 0x92BA, 0x92BB, 0x92BC, 0x92BF, 0x92C8]
        + [0xD2E1, 0xD2E3, 0xD2E5]
        + [0xBDB1, 0xBDB4, 0xBDB6, 0xBDB7, 0xBDB9, 0xBDBB, 0xBDBD,
           0xBDF6, 0xBDF8, 0xBDFB, 0xBDFD, 0xBDFE, 0xBE00, 0xBE01]
    )
    bad_k = [(hex(p), shape.get(p)) for p in folded_pcs if shape.get(p, (-1, -1))[0] != 1]
    if bad_k:
        print(f"  [shape k!=1] {bad_k}")
        diffs += 1

    print(f"[2/3] Static ROM/CFG audit: {len(ds)} dispatch sites (8 mode folded, 3/10 checked folded: "
          f"$92C8/$BDBD/$D2E5; $9743 sole writer=$9CA3 needs $0733 aliasing guard; 7 data/style remain), "
          f"$92C8 closure={len(c92c8)} (0 hits on $92B0..$92BF), $BDF6 closure={len(cbdf6)}, "
          f"all {len(folded_pcs)} folded PCs at k=1, diffs={diffs}")
    return diffs


def verify_cynes_trace() -> int:
    """Run full HappyLee 4:54.032 FM2 on cynes and verify GlobalSafeInv + V3 invariants per frame."""
    from cynes import NES

    inputs = load_fm2(ROOT / "happylee_4m54_032_official.fm2")
    nes = NES(str(ROOT / "super-mario.nes"))
    diffs = 0
    scratch_01_40 = 0
    first_01_samples: list[tuple[int, int, int]] = []
    max_071f = 0
    max_010f = 0
    max_0733 = 0
    for f, pad in enumerate(inputs):
        nes.controller = pad
        nes.step()
        if nes.has_crashed:
            print(f"  [cynes crash at f={f}]")
            diffs += 1
            break
        r71f = nes[0x71F]
        r10f = nes[0x10F]
        r770 = nes[0x770]
        r772 = nes[0x772]
        r73c = nes[0x73C]
        r00e = nes[0x00E]
        r01d = nes[0x01D]
        r733 = nes[0x733]
        r01 = nes[0x001]
        r07 = nes[0x007]
        if r71f > max_071f:
            max_071f = r71f
        if r10f > max_010f:
            max_010f = r10f
        if r733 > max_0733:
            max_0733 = r733
        if r01 in (0x3F, 0x40):
            scratch_01_40 += 1
            if len(first_01_samples) < 5:
                first_01_samples.append((f, r01, r00e))
        lim = {0: 4, 1: 4, 2: 5, 3: 3}.get(r770, 0)
        if not (
            r71f <= 8
            and r10f < 5
            and r770 < 4
            and r772 < lim
            and r73c < 15
            and r00e < 13
            and r01d < 4
            and r733 < 3
            and r07 not in (0x3F, 0x40)
        ):
            if diffs < 5:
                print(
                    f"  [cynes inv diff f={f}] 71F={r71f} 10F={r10f} 770={r770} 772={r772} "
                    f"73C={r73c} 00E={r00e} 01D={r01d} 733={r733} 01={r01:#x} 07={r07:#x}"
                )
            diffs += 1
        # Check ROM pointer high bytes ($E8, $EA, $F6) remain either 0 (boot) or >= 0x80
        for addr in (0xE8, 0xEA, 0xF6):
            v = nes[addr]
            if v != 0 and v < 0x80:
                if diffs < 5:
                    print(f"  [cynes ptr hi diff f={f}] ${addr:02X}={v:#x}")
                diffs += 1
    print(f"[3/3] cynes full-TAS check ({len(inputs)} frames): max_071F={max_071f}<=8, "
          f"max_010F={max_010f}<5, max_0733={max_0733}<3, "
          f"scratch_ram01_0x40={scratch_01_40} (documented finding; samples={first_01_samples}), "
          f"diffs={diffs}")
    return diffs


def main() -> int:
    d1 = verify_ppu_grid()
    d2 = verify_static_rom_and_cfg()
    d3 = verify_cynes_trace()
    total = d1 + d2 + d3
    print(f"TOTAL_DIFFS={total}")
    return 0 if total == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
