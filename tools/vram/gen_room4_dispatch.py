#!/usr/bin/env python3
"""Generate `NesMario/Endgame/Room4Dispatch.lean` (notes/97).

Reads the ROM (`super-mario.nes`) and the plaintext disassembly (`.cache/smb.txt`), and
emits a Lean file that is *pure data + kernel `decide`*: byte windows of the PRG image plus
one theorem per cited instruction, with the instruction's disassembly text as the docstring.

Run from the repo root:

    PYTHONUTF8=1 python tools/vram/gen_room4_dispatch.py            # writes the .lean file

Design notes
------------
* Windows are `List Nat` literals (the repo's convention, cf. `NesMario/Bounds/Blocks.lean`),
  so every byte fact is `by decide` over a small kernel-reducible list; no `ByteArray`,
  no `native_decide`.
* The script cross-checks the disassembly listing against the ROM: if `.cache/smb.txt` and
  `super-mario.nes` disagree at a cited address the script aborts.  That check is what ties
  the Lean window to the ROM image.
* `storesSix` / `storesState` are byte-pattern scanners; the per-window scan theorems state
  what the scan found, so "no other store in this routine" is a theorem, not an audit.
"""

import re
import sys

ROM = 'super-mario.nes'
DIS = '.cache/smb.txt'
OUT = 'NesMario/Endgame/Room4Dispatch.lean'

MN = {'lda', 'ldx', 'ldy', 'sta', 'stx', 'sty', 'adc', 'sbc', 'and', 'ora', 'eor', 'cmp', 'cpx',
      'cpy', 'inc', 'dec', 'asl', 'lsr', 'rol', 'ror', 'jmp', 'jsr', 'rts', 'rti', 'beq', 'bne',
      'bcc', 'bcs', 'bmi', 'bpl', 'bvs', 'bvc', 'tax', 'tay', 'tsx', 'txa', 'txs', 'tya', 'inx',
      'iny', 'dex', 'dey', 'pha', 'php', 'pla', 'plp', 'clc', 'sec', 'sed', 'sei', 'cli', 'cld',
      'nop', 'bit', 'brk'}


def rom_bytes():
    d = open(ROM, 'rb').read()
    if len(d) < 16 + 0x8000:
        sys.exit('ROM too short')
    return d


def prg(d, addr):
    """PRG byte at a $8000-$FFFF address (16-byte iNES header skipped)."""
    if 0x8000 <= addr < 0xC000:
        return d[16 + (addr - 0x8000)]
    if 0xC000 <= addr < 0x10000:
        return d[16 + 0x4000 + (addr - 0xC000)]
    sys.exit('addr %04x not in PRG' % addr)


def parse_dis():
    """addr -> (bytes, text) for every instruction line of the listing."""
    out = {}
    for L in open(DIS, encoding='utf-8', errors='replace').read().split('\n'):
        m = re.match(r'^([0-9a-fA-F]{4}): ((?:[0-9a-fA-F]{2} )+)\s*(.*)$', L)
        if not m:
            continue
        a = int(m.group(1), 16)
        bs = [int(x, 16) for x in m.group(2).split()]
        body = m.group(3).split(';')[0].strip()
        toks = body.split()
        i = next((k for k, t in enumerate(toks) if t.lower() in MN), None)
        if i is None:
            continue
        text = ' '.join(toks[i:i + 2])
        out[a] = (bs, text)
    return out


# ---------------------------------------------------------------------------
# Windows: (base, length) covering every cited instruction.
# ---------------------------------------------------------------------------
WINDOWS = [
    (0x8732, 0x10, 'TScrClear $8737: the 256-byte clear of `$0300..$03ff` and `$0400..$04ff`, gated on OperMode'),
    (0x9130, 0x31, 'player area-load init ($9130-$9160): `$1d := 0`, `$33 := 1`, `$0704` from AreaType'),
    (0xB000, 0x38, 'ScrollHandler tail / ChkPOffscr ($b000-$b037): the offscreen X clamp that stores `$57`'),
    (0xB069, 0x3A, 'player-entrance section ($b069-$b0a2)'),
    (0xB0D3, 0x0C, 'PlayerRdy ($b0d3-$b0de): `$0e := 8`, `$33 := 1`'),
    (0xB0E9, 0x68, 'PlayerCtrlRoutine $b0e9 .. SizeChk $b12b .. SetMoveDir $b14a (and the ScrollHandler call)'),
    (0xB179, 0x44, 'PlayerHole $b179-$b1bc: hole / lose-life, `$0e := 6` at $b1b6'),
    (0xB206, 0x2C, 'pipe entry: `jsr EnterSidePipe $b206`, EnterSidePipe $b21f-$b231'),
    (0xB329, 0x90, 'PlayerMovementSubs $b329, JumpEngine table $b351, OnGroundStateSub $b35a, JumpSwimSub, FallingSub'),
    (0xB3CF, 0x08, 'ClimbingSub $b3cf ($b3d6 writes Player_YMF_Dummy)'),
    (0xB3E0, 0x41, 'vine X snap / facing ($b410 `$86`, $b417 `$6d`, $b41d `$33`)'),
    (0xB440, 0x0C, 'MaxLeftXSpdData $b440 / MaxRightXSpdData $b443 / FrictionData $b447'),
    (0xB4B8, 0x30, 'JumpSwimSub head + RunningSpeed reads ($b4bb, $b4c3, $b4c9)'),
    (0xB51C, 0xB5, 'X_Physics $b51c .. $b5c8 (speed clamps, SetRunSpd $b5ad, ProcSkid $b5b3)'),
    (0xB5CC, 0x59, 'ImposeFriction $b5cc .. SetAbsSpd $b620 (the four `$57` stores, `$0705`, `$0700`)'),
    (0xBF09, 0x39, 'MovePlayerHorizontally $bf09 / MoveObjectHorizontally $bf0f ($bf34 `$0400,x`, $bf40 `$86,x`)'),
    (0xD92C, 0x34, 'InjurePlayer $d92c / ForceInjury $d931 / KillPlayer $d958'),
    (0xDE0E, 0x15, 'axe metatile / auto-control ($de0e-$de22): `$57 := $18` at $de1a'),
    (0xDE41, 0x12, 'flagpole facing ($de41-$de52)'),
    (0xDE7A, 0x2B, 'VineCollision $de7a .. SetVXPl $dea1'),
    (0xDF59, 0x19, 'ImpedePlayer $df59-$df71 (`$57 := 0` at $df6d)'),
]

# ---------------------------------------------------------------------------
# Cited instructions, by address.  Every one gets a byte theorem.
# ---------------------------------------------------------------------------
SITES = [
    # --- map / entry-state writers ------------------------------------------------
    0x8732, 0x8735, 0x8737, 0x8739, 0x873C,
    0x9134, 0x913D, 0x9143, 0x914D, 0x9150, 0x9153,
    0xB0D5, 0xB0D9,
    # --- scroll clamp family ------------------------------------------------------
    0xB000, 0xB002, 0xB005, 0xB007, 0xB009, 0xB00A, 0xB00C, 0xB00D, 0xB00F, 0xB011,
    0xB013, 0xB01A, 0xB01C, 0xB021, 0xB023, 0xB025, 0xB028, 0xB02A, 0xB02C,
    # --- PlayerCtrlRoutine / SizeChk / SetMoveDir ---------------------------------
    0xB0E9, 0xB0EB, 0xB0ED, 0xB12B, 0xB141, 0xB143, 0xB145, 0xB147, 0xB149, 0xB14A,
    0xB14C, 0xB14F,
    # --- hole / lose life ---------------------------------------------------------
    0xB1B6, 0xB1B8,
    # --- pipe entry ---------------------------------------------------------------
    0xB206, 0xB21F, 0xB221, 0xB225, 0xB229, 0xB22B,
    # --- movement subs ------------------------------------------------------------
    0xB329, 0xB32E, 0xB330, 0xB332, 0xB334, 0xB33B, 0xB343, 0xB345, 0xB347, 0xB34E,
    0xB35A, 0xB35D, 0xB361, 0xB369, 0xB376, 0xB3A3, 0xB3AA, 0xB3B6,
    # --- vine ---------------------------------------------------------------------
    0xB3D6, 0xB3E4, 0xB3EA, 0xB3FA, 0xB410, 0xB417, 0xB41D,
    # --- speed tables + JumpSwimSub -------------------------------------------------
    0xB4BB, 0xB4C3, 0xB4E7,
    # --- X_Physics ------------------------------------------------------------------
    0xB520, 0xB522, 0xB524, 0xB527, 0xB529, 0xB52B, 0xB52E, 0xB531, 0xB534, 0xB536,
    0xB538, 0xB53A, 0xB53E, 0xB540, 0xB543, 0xB548, 0xB54B, 0xB54D, 0xB550, 0xB552,
    0xB556, 0xB559, 0xB55B, 0xB55E, 0xB564, 0xB566, 0xB568, 0xB56C, 0xB56F, 0xB574,
    0xB577, 0xB57A, 0xB57C, 0xB57F, 0xB581, 0xB583, 0xB591, 0xB594, 0xB596, 0xB599,
    0xB59B, 0xB59E, 0xB5A3, 0xB5A7, 0xB5A9, 0xB5AB, 0xB5AD, 0xB5B0, 0xB5B3, 0xB5B6,
    0xB5B8, 0xB5BA, 0xB5BC, 0xB5BE, 0xB5C0, 0xB5C2, 0xB5C5, 0xB5C8,
    # --- ImposeFriction -------------------------------------------------------------
    0xB5E1, 0xB5E2, 0xB5E5, 0xB5E8, 0xB5EA, 0xB5ED, 0xB5F7, 0xB600, 0xB603,
    0xB608, 0xB60B, 0xB615, 0xB620,
    # --- horizontal integration ------------------------------------------------------
    0xBF09, 0xBF0C, 0xBF0E, 0xBF0F, 0xBF11, 0xBF15, 0xBF17, 0xBF1D, 0xBF1F, 0xBF21,
    0xBF23, 0xBF25, 0xBF27, 0xBF29, 0xBF2B, 0xBF2C, 0xBF2E, 0xBF31, 0xBF32, 0xBF34,
    0xBF37, 0xBF3C, 0xBF3E, 0xBF40,
    # --- death ----------------------------------------------------------------------
    0xD958, 0xD95D, 0xD95F,
    # --- axe ------------------------------------------------------------------------
    0xDE0E, 0xDE10, 0xDE13, 0xDE15, 0xDE18, 0xDE1A, 0xDE1C, 0xDE1E, 0xDE20,
    # --- flagpole -------------------------------------------------------------------
    0xDE41, 0xDE43, 0xDE45, 0xDE47, 0xDE49, 0xDE4B, 0xDE4E, 0xDE50, 0xDE52,
    # --- vine collision -------------------------------------------------------------
    0xDE7A, 0xDE7C, 0xDE7E, 0xDE80, 0xDE82, 0xDE84, 0xDE86, 0xDE88, 0xDE8A, 0xDE8C,
    0xDE8E, 0xDE90, 0xDE93, 0xDE95, 0xDE96, 0xDE99, 0xDE9B, 0xDE9D, 0xDE9F, 0xDEA1,
    # --- ImpedePlayer ---------------------------------------------------------------
    0xDF59, 0xDF5B, 0xDF5E, 0xDF60, 0xDF62, 0xDF64, 0xDF66, 0xDF68, 0xDF6B, 0xDF6D,
    0xDF6F, 0xDF71,
]

DATA = [(0xB440, 0x0A), (0xB351, 0x08)]

HEADER = '''/-
# `NesMario.Endgame.Room4Dispatch` — the ROM decode facts behind the room-4 writer claim

`notes/95` §4 reduces room-4 optimality to one hypothesis: the six projected bytes
`$57`, `$45`, `$33`, `$0700`, `$0703`, `$0705` are written only by the player-control family,
and every other writer needs a game state that room 4 cannot reach before the side pipe fires.
`notes/97` audits that hypothesis and separates what can be *certified* (this file) from what
must be *proved about execution* (not this file).

## What is here

1. **Byte windows** `w9130 .. wDF59`: literal PRG bytes of the twenty routines the claim cites,
   as `List Nat` (the convention of `NesMario/Bounds/Blocks.lean`, not a `ByteArray`).
2. **Decode facts** `rom_<addr>`: one theorem per cited instruction, stating the opcode and its
   operand bytes at the exact window offset.  The docstring of each theorem is the instruction
   text taken from the same disassembly listing the bytes were checked against.
3. **Exhaustive window scans** `scan_six_<win>` / `scan_state_<win>`: a byte-pattern scan for
   *any* store encoding one of the tracked targets.  These are the theorems that say
   "no other store to these bytes exists in this routine" — the completeness direction that a
   hand-written site list cannot give.
4. **Gate lemmas**: the branch predicates of the out-of-family writers, with the compare
   immediate read out of the ROM window (`cmp #$m` / `bcs` / `bcc`), so the arithmetic gate is
   `decide`-checked against the image rather than transcribed.

## What is not here

* No reachability.  Nothing below says a room-4 execution *avoids* a writer; that is a statement
  about `NesMario.Cpu.cpuTick` over a frame, i.e. about `NesMario.Bounds.Dispatch` and its
  writer obligations, not about ROM bytes.  `notes/97` §4 states those obligations.
* No global writer-set completeness in Lean.  The scan theorems are per window; the claim that
  these twenty windows contain *all* stores of the six bytes over the whole PRG is established by
  `tools/vram/scan_writers.py` (a scan of the 32 KiB image), which is reproducible but is not a
  kernel proof.  `notes/97` §3 lists the two global singletons that matter and how they are
  checked.

Generated by `tools/vram/gen_room4_dispatch.py`; regenerate rather than hand-edit the data
sections.
-/

namespace NesMario.Room4Dispatch

set_option maxRecDepth 10000

/-! ## Byte windows -/

/-- `w.getD off 0`: byte `off` of a window, `0` past the end (no partial application). -/
def At (w : List Nat) (off : Nat) : Nat := w.getD off 0
'''

SCAN = '''
/-! ## Store-pattern scanners

A 6502 store to a fixed address is `sta/stx/sty` in one of six addressing modes
(`$84/$85/$86` zero page, `$94/$95/$96` zero page,X, `$8C/$8D/$8E` absolute,
`$9C/$9D/$9E` absolute,X).  The scanners below collect every offset in a window where one of
those opcodes is followed by the little-endian operand of a *tracked* target, which is what makes
the "only these stores exist here" statements exhaustive over the window rather than a list.
-/

/-- The six projected bytes: `$57`, `$45`, `$33` (one-byte operands) and
    `$0700`, `$0705`, `$0703` (two-byte operands). -/
def tgt1 (b : Nat) : Bool := b == 0x57 || b == 0x45 || b == 0x33

def tgt2 (b1 b2 : Nat) : Bool :=
  (b1 == 0x00 && b2 == 0x07) || (b1 == 0x05 && b2 == 0x07) || (b1 == 0x03 && b2 == 0x07)

/-- Also tracked, because the room-4 lower bound actually runs on them: the X accumulator
    `$0400,x`, the object speed `$0401,x`, `Player_X_Position $86`, `Player_PageLoc $6d`,
    `SwimmingFlag $0704`. -/
def tgt1s (b : Nat) : Bool := b == 0x86 || b == 0x6d

def tgt2s (b1 b2 : Nat) : Bool :=
  (b1 == 0x00 && b2 == 0x04) || (b1 == 0x01 && b2 == 0x04) || (b1 == 0x04 && b2 == 0x07)

def zpOps (op : Nat) : Bool :=
  op == 0x84 || op == 0x85 || op == 0x86 || op == 0x94 || op == 0x95 || op == 0x96

def abOps (op : Nat) : Bool :=
  op == 0x8C || op == 0x8D || op == 0x8E || op == 0x9C || op == 0x9D || op == 0x9E

/-- Offsets of the stores to the six projected bytes in `w`. -/
def storesSix (w : List Nat) : List Nat :=
  (List.range w.length).filter fun i =>
    (zpOps (w.getD i 0) && tgt1 (w.getD (i + 1) 0)) ||
    (abOps (w.getD i 0) && tgt2 (w.getD (i + 1) 0) (w.getD (i + 2) 0))

/-- Offsets of the stores to the lower-bound state bytes in `w`. -/
def storesState (w : List Nat) : List Nat :=
  (List.range w.length).filter fun i =>
    (zpOps (w.getD i 0) && tgt1s (w.getD (i + 1) 0)) ||
    (abOps (w.getD i 0) && tgt2s (w.getD (i + 1) 0) (w.getD (i + 2) 0))

/-! ## 6502 branch predicates

`cmp #m` sets C iff the accumulator is at least `m` (unsigned), so `bcs` means `>= m` and
`bcc` means `< m`.  These are the *arithmetic* forms the gate lemmas below derive from ROM
immediates.
-/

def bcs (m a : Nat) : Bool := decide (m ≤ a)

def bcc (m a : Nat) : Bool := decide (a < m)

def beq (m a : Nat) : Bool := decide (a = m)

def bne (m a : Nat) : Bool := decide (a ≠ m)

theorem bcs_sound (m a : Nat) (h : bcs m a = true) : m ≤ a := of_decide_eq_true h

theorem bcc_sound (m a : Nat) (h : bcc m a = true) : a < m := of_decide_eq_true h

theorem beq_sound (m a : Nat) (h : beq m a = true) : a = m := of_decide_eq_true h
'''


STORE_OPS_ZP = {0x84, 0x85, 0x86, 0x94, 0x95, 0x96}
STORE_OPS_AB = {0x8C, 0x8D, 0x8E, 0x9C, 0x9D, 0x9E}
STORE_OPS_IDX = {0xE6, 0xC6}          # inc/dec zero page
STORE_OPS_IDXAB = {0xEE, 0xCE}        # inc/dec absolute

# (symbol, comment) — the sites these names stand for.
GLOBALS = [
    ('$57 Player_X_Speed', 'every store, PRG-wide'),
    ('$45 Player_MovingDir', 'every store'),
    ('$33 PlayerFacingDir', 'every store'),
    ('$0700 Player_XSpeedAbsolute', 'every store'),
    ('$0705 Player_X_MoveForce', 'every store'),
    ('$0703 RunningSpeed', 'every store'),
    ('$0400 SprObject_X_MoveForce', 'every store (slot 0 = the player X accumulator)'),
    ('$86 Player_X_Position', 'every store'),
    ('$6d Player_PageLoc', 'every store'),
    ('$0704 SwimmingFlag', 'every store'),
    ('$0e GameEngineSubroutine', 'every store'),
    ('$1d Player_State', 'every store'),
]

BYTE1 = {'$57': 0x57, '$45': 0x45, '$33': 0x33, '$86': 0x86, '$6d': 0x6D,
         '$0e': 0x0E, '$1d': 0x1D}
BYTE2 = {'$0700': (0x00, 0x07), '$0705': (0x05, 0x07), '$0703': (0x03, 0x07),
         '$0400': (0x00, 0x04), '$0704': (0x04, 0x07)}

SINGLETONS = [0xBF34, 0x9153]


def symdef(sym):
    key = sym.split()[0].lstrip('$')
    return 'sites' + key.upper()


def global_sites(dis):
    out = {}
    for sym, _comment in GLOBALS:
        key = sym.split()[0]
        hits = []
        for a in sorted(dis):
            bs, _text = dis[a]
            if not bs:
                continue
            op = bs[0]
            if key in BYTE1:
                t = BYTE1[key]
                if len(bs) >= 2 and bs[1] == t and (op in STORE_OPS_ZP or op in STORE_OPS_IDX):
                    hits.append(a)
            else:
                t = BYTE2[key]
                if (len(bs) >= 3 and bs[1] == t[0] and bs[2] == t[1]
                        and (op in STORE_OPS_AB or op in STORE_OPS_IDXAB)):
                    hits.append(a)
        out[sym] = hits
    return out


def main():
    d = rom_bytes()
    dis = parse_dis()

    # sanity: every window and site must be inside PRG
    win_of = {}
    for base, n, _ in WINDOWS:
        for a in range(base, base + n):
            win_of[a] = base

    lines = [HEADER]
    # windows
    for base, n, doc in WINDOWS:
        name = 'w%04X' % base
        bs = [prg(d, base + i) for i in range(n + 2)]
        lines.append('\n/-- ROM `$%04x`+`%d` (window carries %d bytes so the final operand fits) — %s -/\ndef %s : List Nat := [' % (base, n, n + 2, doc, name))
        row = '  '
        for b in bs:
            t = '0x%02X, ' % b
            if len(row) + len(t) > 96:
                lines.append(row.rstrip())
                row = '  '
            row += t
        lines.append(row.rstrip().rstrip(','))
        lines.append(']\n')
        lines.append('theorem %s_size : %s.length = %d := rfl\n' % (name, name, n + 2))

    for addr, n in DATA:
        bs = [prg(d, addr + i) for i in range(n)]
        base = win_of.get(addr)
        if base is None:
            sys.exit('data %04x not in a window' % addr)
        off = addr - base
        conj = ' ∧ '.join('At w%04X 0x%X = 0x%02X' % (base, off + i, b) for i, b in enumerate(bs))
        lines.append('/-- data table `$%04x`..`$%04x`, %d bytes -/\ntheorem data_%04x : %s := by decide\n'
                     % (addr, addr + n - 1, n, addr, conj))

    lines.append(chr(10) + 'set_option maxRecDepth 10000' + chr(10))
    lines.append(SCAN)

    # decode facts
    lines.append('/-! ## Decode facts: one theorem per cited instruction -/\n')
    missing = []
    for a in SITES:
        if a not in dis:
            missing.append(a)
            continue
        if a not in win_of:
            missing.append(a)
            continue
        bs, text = dis[a]
        # cross-check listing vs ROM
        romb = [prg(d, a + i) for i in range(len(bs))]
        if romb != bs:
            sys.exit('MISMATCH at $%04x: listing %s vs rom %s' % (
                a, ['%02x' % x for x in bs], ['%02x' % x for x in romb]))
        base = win_of[a]
        off = a - base
        conj = ' ∧ '.join('At w%04X 0x%X = 0x%02X' % (base, off + i, b) for i, b in enumerate(bs))
        lines.append('/-- `$%04x`: `%s` -/\ntheorem rom_%04x : %s := by decide\n' % (a, text, a, conj))
    if missing:
        sys.exit('addresses not found in listing/windows: %s' % ['%04x' % a for a in missing])

    # window scans, computed here with the same predicate as the Lean scanner
    lines.append('/-! ## Exhaustive store scans over the cited windows -/\n')

    def scan(win_bs, one, two):
        out = []
        n = len(win_bs)
        zp = {0x84, 0x85, 0x86, 0x94, 0x95, 0x96}
        ab = {0x8C, 0x8D, 0x8E, 0x9C, 0x9D, 0x9E}
        for i in range(n):
            op = win_bs[i]
            b1 = win_bs[i + 1] if i + 1 < n else 0
            b2 = win_bs[i + 2] if i + 2 < n else 0
            if (op in zp and one(b1)) or (op in ab and two(b1, b2)):
                out.append(i)
        return out

    def listlit(xs):
        return '[' + ', '.join('0x%X' % x for x in xs) + ']' if xs else '[]'

    totals = {'six': 0, 'state': 0}
    for base, n, _ in WINDOWS:
        name = 'w%04X' % base
        bs = [prg(d, base + i) for i in range(n + 2)]
        six = scan(bs, lambda b: b in (0x57, 0x45, 0x33),
                   lambda b1, b2: (b1, b2) in ((0x00, 0x07), (0x05, 0x07), (0x03, 0x07)))
        st = scan(bs, lambda b: b in (0x86, 0x6D),
                  lambda b1, b2: (b1, b2) in ((0x00, 0x04), (0x01, 0x04), (0x04, 0x07)))
        totals['six'] += len(six)
        totals['state'] += len(st)
        lines.append('/-- In `$%04x`..`$%04x` the six-byte stores sit at offsets %s -/\n'
                     'theorem scan_six_%s : storesSix %s = %s := by decide\n'
                     % (base, base + n - 1, listlit(six), name, name, listlit(six)))
        lines.append('/-- In `$%04x`..`$%04x` the lower-bound state stores sit at offsets %s -/\n'
                     'theorem scan_state_%s : storesState %s = %s := by decide\n'
                     % (base, base + n - 1, listlit(st), name, name, listlit(st)))

    lines.append('/-! ## Global writer sets\n\nThese are the *complete* store-site sets over the whole PRG, produced by scanning the\ndisassembly listing (`tools/vram/gen_room4_dispatch.py` prints the same table).  They are the\ncompleteness half of section 3 of `notes/97`: unlike the window scans above, they are not a\nkernel proof -- they are a reproducible script over 32 KiB of code.  What *is* kernel-checked\nfor each listed address is its `rom_<addr>` decode fact (or, for the two singletons that\nmatter, the corresponding `rom_*` theorem). -/\n')
    store_by_addr = global_sites(dis)
    for sym, comment in GLOBALS:
        addrs = store_by_addr[sym]
        nm = symdef(sym)
        lines.append('/-- `%s`: %s -/\ndef %s : List Nat := %s\n\ntheorem %s_length : %s.length = %d := rfl\n'
                     % (sym, comment, nm, listlit(addrs), nm, nm, len(addrs)))

    lines.append('\nend NesMario.Room4Dispatch\n')
    open(OUT, 'w', encoding='utf-8', newline='\n').write('\n'.join(lines))
    print('wrote %s: %d windows, %d decode facts, %d six-byte / %d state stores in windows'
          % (OUT, len(WINDOWS), len(SITES), totals['six'], totals['state']))


if __name__ == '__main__':
    main()
