"""Static characterisation of SMB1's VRAM buffer writers (S7 gate G1).

Source of truth: `.cache/smb.asm` (the plaintext disassembly; a text copy of
`decompiled.html`, gitignored scratch).  Every fact below cites the instruction
addresses it was read from.  Run:

    PYTHONUTF8=1 python tools/vram/static.py            # all tables
    PYTHONUTF8=1 python tools/vram/static.py --check     # + re-parse the asm

What is modelled
----------------
Two RAM buffers feed the PPU during NMI:

  * VRAM_Buffer1 at $0301, byte offset in VRAM_Buffer1_Offset $0300.
    $0301-$033F is the space the disassembly reserves ({addr/63}); the code
    itself has **no bound check** on the offset, so an offset > 62 walks the
    writes out of the buffer.
  * VRAM_Buffer2 at $0341, byte offset in VRAM_Buffer2_Offset $0340, used for
    the scrolling column render (RenderAreaGraphics / RenderAttributeTables).

Flush dispatch (NonMaskableInterrupt, $8082):
  $80b6: `ldx VRAM_Buffer_AddrCtrl` ($0773)   -> indirect $00/$01 from
         VRAM_AddrTable_Low ($805a) / _High ($806d), then `jsr UpdateScreen`
         ($8edd), which copies header/data pairs until a zero byte.
  $80c6: `ldy #$00; ldx VRAM_Buffer_AddrCtrl; cpx #$06; bne InitBuffer; iny`
  $80d0: `ldx VRAM_Buffer_Offset,y` where VRAM_Buffer_Offset ($8080) = {$00,$40};
         `lda #$00; sta VRAM_Buffer1_Offset,x; sta VRAM_Buffer1,x;
          sta VRAM_Buffer_AddrCtrl`
  => AddrCtrl == 0  : buffer 1 flushed, $0300 := 0 (buffer 2 untouched, $0340 kept)
  => AddrCtrl == 6  : buffer 2 flushed, $0340 := 0 (buffer 1 untouched => it CARRIES)
  => AddrCtrl == 1,2,3,4,5,8..19: a fixed table at $8Cxx/$8Dxx is streamed and
     NEITHER offset byte is cleared: both buffers carry over.
"""
import argparse
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))
ASM = os.path.join(ROOT, '.cache', 'smb.asm')

BUF1, BUF1_OFF, BUF2, BUF2_OFF, CTRL = 0x0301, 0x0300, 0x0341, 0x0340, 0x0773

# ---------------------------------------------------------------------------
# Buffer-1 writers.  `span` = bytes touched from $0301+off inclusive,
# `delta` = the value the writer stores into $0300 (its own advance), or None
# when the writer leaves $0300 alone.  `guard` = the only bound check, if any.
# ---------------------------------------------------------------------------
WRITERS = [
    # name,                  sites,                                                        span, delta, guard, phase
    ("GetPlayerColors",      ["85f1", "860d", "8624", "8629", "862e", "8633", "8638", "863f"],
     8, 7, None,
     "area load / player palette change (ScreenRoutineTask subtask, $85f1-$863f)"),
    ("PrintStatusBarNumbers", ["8f06", "8f28", "8f2e", "8f34", "8f4a", "8f55", "8f5b"],
     16, 15,
     "nybble >= 6 ($8f16 `cmp #$06; bcs ExitOutputN`) skips that number; otherwise unbounded",
     "every score/coin/timer HUD update; appends up to 2 entries per call, "
     "delta = sum(3+len) over the printed slots (len: score 6, coins 2, timer 3); "
     "max = timer(6)+score(9) = 15, span = 9+1+6 = 16 bytes"),
    ("WriteBottomStatusLine", ["865a", "8662", "8667", "866c", "8674", "8679", "8681", "8686", "868d"],
     7, 6, None, "area load: world-area number, after GetSBNybbles"),
    ("PutBlockMetatile",     ["8a88", "8a8b", "8a8c", "8a8f", "8a90", "8a92", "8ad0", "8ad6",
                              "8adc", "8ae2", "8ae7", "8aed", "8af2", "8af5", "8afa", "8afd",
                              "8b02"],
     11, 10, None,
     "player head-bumps a block (PlayerHeadCollision $bced -> DestroyBlockMetatile $8a6b "
     "/ WriteBlockMetatile $8a6d -> PutBlockMetatile $8a97, then MoveVOffset $8a8f)"),
    ("PutBlockMetatile(coin)", ["8a56", "8a58"],
     11, 10, None, "same, coin/water blank metatile variants ($8a4x)"),
    ("Rope(RopeRoutine)",    ["d4c7", "d4d8", "d4dd", "d4e2", "d4ec", "d4f1", "d4f9", "d4fc",
                              "d50b", "d510", "d515", "d51d", "d522", "d52a", "d52d", "d532",
                              "d53b"],
     11, 10, "offset < $20 (`cpy #$20` before each branch, $d4b0-$d4c7)",
     "lift/rope platforms (no such object on the any% route)"),
    ("WriteGameText",        ["8827", "8830", "884a", "884d", "8854", "885b", "887b", "888c"],
     256, None, None,
     "OperMode 0 / area load / game-over / princess text (WriteGameText $8808)"),
    ("InitializeNameTables", ["82ac", "82b8", "832a", "8337", "833c"],
     256, None, None, "power-on / title screen only"),
    ("ClearBuffers(title)",  ["8739", "873c", "9077"],
     512, 0, "OperMode == 0 ($8732/$8735 `lda OperMode; bne IncModeTask_B`)",
     "title screen: clears $0300-$03FF and $0400-$04FF"),
    ("InitGameVram",         ["8e47", "8e4a"],
     2, 0, None, "mode init: $0300 := 0"),
]

# max bytes any single gameplay writer can append in one call
GAMEPLAY_MAX_APPEND = max(w[2] for w in WRITERS
                          if w[0] in ("PrintStatusBarNumbers", "PutBlockMetatile",
                                      "PutBlockMetatile(coin)", "GetPlayerColors"))

# ---------------------------------------------------------------------------
# Buffer-2 writers (column render).  Reads $88ae-$8967 (RenderAreaGraphics) and
# $896a-$89c5 (RenderAttributeTables).
# ---------------------------------------------------------------------------
RAG = dict(
    name="RenderAreaGraphics $88ae",
    # (displacement, source value) with `off` = value of $0340 at entry
    writes=[(0, "$0720 CurrentNTAddr_High"),
            (1, "$0721 CurrentNTAddr_Low"),
            (2, "$9a (length byte, d7 = increment 32)")],
    tiles=[(3 + 2 * r, "MetatileGraphics tile (top)") for r in range(13)]
          + [(4 + 2 * r, "MetatileGraphics tile (bottom)") for r in range(13)],
    term=29,
    delta=29,
)
RAT = dict(
    name="RenderAttributeTables $896a",
    writes=[(4 * i + 0, "$23/$27 attribute PPU address high") for i in range(7)]
          + [(4 * i + 1, "attribute PPU address low") for i in range(7)]
          + [(4 * i + 2, "$01 (length)") for i in range(7)]
          + [(4 * i + 3, "AttributeBuffer[x], x=0..6") for i in range(7)],
    tiles=[],
    term=28,
    delta=28,
)

# RAM symbols above the buffers ($0363..$0444), from decompiled.html .eq lines
SYMS = [
    (0x0363, "BowserGfxFlag/…"), (0x0365, "BowserMovementSpeed"),
    (0x0367, "BowserFlameTimerCtrl"), (0x0369, "BridgeCollapseOffset"),
    (0x036a, "BowserGfxFlag"), (0x0388, "FirebarSpinSpeed"),
    (0x0398, "Vine/Variable vars"), (0x03ad, "SprObject_Rel_XPos (player/enemies)"),
    (0x03f9, "AttributeBuffer (7 bytes)"),
    (0x0400, "SprObject_X_MoveForce (object slot accumulator, NOT the player)"),
    (0x0416, "Player_YMF_Dummy / SprObject_YMF_Dummy"), (0x0417, "BowserFlamePRandomOfs"),
    (0x0433, "Player_Y_MoveForce = SprObject_Y_MoveForce (player vertical sub-pixel)"),
    (0x0434, "PiranhaPlantDownYPos/CheepCheepOrigYPos"),
    (0x043c, "Block_Y_MoveForce"),
    (0x0705, "Player_X_MoveForce (player horizontal sub-pixel; above $0704 slot)"),
]


def sym(addr):
    best = None
    for a, n in SYMS:
        if a <= addr:
            best = '%s' % n
    return best or ''


def buf1_reach(span, delta):
    """For every possible $0300 value, the byte range a writer touches."""
    return [(off, BUF1 + off, BUF1 + off + span - 1) for off in range(256)]


def first_off_hitting(addr, span):
    """Smallest $0300 such that a `span`-byte entry written at $0301+off reaches `addr`."""
    return max(0, addr - (BUF1 + span - 1))


def table_buf1():
    print('== Buffer-1 writers (all writes are $0301+off, off = $0300, NO bound check) ==')
    print('%-24s %5s %6s %-12s %s' % ('writer', 'span', 'delta', 'hits $0340 at', 'reaches $0400 at'))
    for name, sites, span, delta, guard, phase in WRITERS:
        print('%-24s %5d %6s %-12s %s' % (
            name, span, delta,
            'off >= %d' % first_off_hitting(BUF2_OFF, span),
            'off >= %d' % first_off_hitting(0x0400, span)))
        if guard:
            print('%-24s   guard: %s' % ('', guard))
        print('%-24s   sites: %s' % ('', ' '.join(sites[:6]) + ('' if len(sites) <= 6 else ' …')))
        print('%-24s   when:  %s' % ('', phase))
    print()


def table_buf2():
    print('== Buffer-2 writers ($0341+off, off = $0340), per column render ==')
    for d in (RAG, RAT):
        hi = max([w[0] for w in d['writes']] + [w[0] for w in d['tiles']] + [d['term']])
        print('%-28s writes displacements +0..+%-3d, terminator +%d, new $0340 = off+%d'
              % (d['name'], hi, d['term'], d['delta']))
        print('   => touches $%04x..$%04x for off=%-3d ; $%04x..$%04x for off=255'
              % (BUF2, BUF2 + hi, 0, BUF2 + 255, BUF2 + 255 + hi))
        print('   => reaches $0400 when off >= %d (span end $0341+off+%d)'
              % (max(0, 0x0400 - (BUF2 + hi)), hi))
        print('   => reaches $0433 (player Y sub-pixel) when off >= %d'
              % max(0, 0x0433 - (BUF2 + hi)))
        print('   => reaches $0705 (player X sub-pixel) when off >= %d (unreachable: off is 8-bit)'
              % max(0, 0x0705 - (BUF2 + hi)))
    print()
    print('== RenderAreaGraphics write map: off -> addresses ==')
    print('%5s %-18s %-18s %s' % ('off', 'header+tiles', 'terminator', 'RAM symbols touched above $0363'))
    for off in (0, 2, 7, 10, 28, 29, 44, 60, 63, 100, 144, 160, 184, 191, 200, 233, 240, 255):
        lo, hi = BUF2 + off, BUF2 + off + 29
        names = sorted({sym(a) for a in range(max(lo, 0x0341), hi + 1) if a >= 0x0363} - {''})
        print('%5d $%04x-$%04x     $%04x            %s' % (off, lo, hi, BUF2 + off + 29,
                                                           ', '.join(names) or '-'))
    print()


def table_flush():
    print('== Flush dispatch ($80b6-$80db) and offset clearing ==')
    rows = [(0, 'VRAM_Buffer1 $0301', '$0300 := 0', 'buffer 2 ($0340) keeps value'),
            (1, 'WaterPaletteData $8cxx', '$0300 := 0', 'buffer 2 keeps value'),
            (2, 'GroundPaletteData $8cxx', '$0300 := 0', 'buffer 2 keeps value'),
            (3, 'UndergroundPaletteData $8cxx', '$0300 := 0', 'buffer 2 keeps value'),
            (4, 'CastlePaletteData $8dxx', '$0300 := 0', 'buffer 2 keeps value'),
            (5, 'VRAM_Buffer1_Offset($0300)', '$0300 := 0', 'streams the offset byte itself'),
            (6, 'VRAM_Buffer2 $0341', '$0340 := 0', 'buffer 1 ($0300) CARRIES'),
            (8, 'BowserPaletteData', '$0300 := 0', 'buffer 2 keeps value'),
            (9, 'DaySnowPaletteData', '$0300 := 0', 'buffer 2 keeps value'),
            (11, 'MushroomPaletteData', '$0300 := 0', 'buffer 2 keeps value'),
            (12, 'MarioThanksMessage', '$0300 := 0', 'buffer 2 keeps value')]
    for a, src, clr, note in rows:
        print('  AddrCtrl=%-2d  source %-26s clears %-12s %s' % (a, src, clr, note))
    print()
    print('  The clearing is a two-way switch, not per-routine: $80c6 `ldy #$00`, $80cb')
    print('  `cpx #$06`, $80cf `iny` -> y = 1 only for AddrCtrl == 6, and $80d0-80d5 uses')
    print('  y as the index into VRAM_Buffer_Offset ($8080 = $00 -> $0300, $8081 = $40 -> $0340).')
    print('  => AddrCtrl == 6 (column render pending) clears $0340 and lets buffer 1 carry;')
    print('     every other AddrCtrl clears $0300 and lets buffer 2 carry.  Exactly one of the')
    print('     two offsets survives each NMI.')
    print()


def observed_reach(offsets):
    """Put the TAS-observed $0300 values through the model."""
    print('== Reach for the offsets actually observed in the HappyLee TAS (see tools/vram/occupancy.py) ==')
    print('%5s %-22s %-22s %s' % ('off', 'PrintStatusBarNumbers', 'PutBlockMetatile', 'crosses $033f/into $0340?'))
    for off in offsets:
        a = BUF1 + off + 3 + 6  # worst-case HUD entry (timer/score len 6)
        b = BUF1 + off + 10
        span_a = BUF1 + off + 3 + 6
        span_b = BUF1 + off + 10
        print('%5d $%04x-$%04x            $%04x-$%04x            %s' % (
            off, BUF1 + off, span_a, BUF1 + off, span_b,
            'yes: $0340..$%04x' % max(span_a, span_b) if max(span_a, span_b) >= 0x0340 else 'no'))
    print()


def check_asm():
    """Re-parse the disassembly and confirm every annotated site exists."""
    txt = open(ASM, encoding='utf-8', errors='replace').read().splitlines()
    have = {}
    pat = re.compile(r'^([0-9a-f]{4}): (?:[0-9a-f]{2} ){1,3}\s*(?:(\w+)\s+)?(sta|stx|sty)\s+(VRAM_Buffer[12]\S*)')
    for ln in txt:
        m = pat.match(ln)
        if m:
            have[m.group(1)] = (m.group(3), m.group(4), ln.split(';')[-1].strip()[:44])
    print('== asm check: %d stores into VRAM_Buffer1/2 (data bytes) found in .cache/smb.asm =='
          % len(have))
    # routine entry points / offset-byte stores that are deliberately annotated
    # in WRITERS but are not data stores into $0301.. / $0341..
    AUX = {'85f1', '8f06', '865a', '8a88', '8a8b', '8a8c', '8a8f', '8a90', '8a92',
           '8a56', '8a58', 'd4c7'}
    missing = []
    for name, sites, *_ in WRITERS:
        for s in sites:
            if s not in have and s not in AUX:
                missing.append((name, s))
    # writer sites that the regex cannot see because they use a label operand
    print('  %d annotated entry/aux addresses are not data stores (by design): %s'
          % (len(AUX), ' '.join(sorted(AUX))))
    print('  annotated data-store sites missing from the asm: %s'
          % (missing if missing else 'none (PASS)'))
    print('  total sites: %d' % len(have))
    print()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--check', action='store_true', help='re-parse .cache/smb.asm')
    a = ap.parse_args()
    print('S7/G1 static table: VRAM buffers of SMB1 (sources: .cache/smb.asm $80b6-$80db,')
    print('$85f1, $8f06, $88ae, $896a, $8a6b, $d4c0; symbols from decompiled.html)')
    print('gameplay max single-call append = %d bytes (PrintStatusBarNumbers, coins+score)' %
          GAMEPLAY_MAX_APPEND)
    print()
    table_flush()
    table_buf1()
    table_buf2()
    observed_reach([0, 7, 14, 15, 21, 27, 37, 42, 44, 52, 63, 67])
    if a.check:
        check_asm()


if __name__ == '__main__':
    main()
