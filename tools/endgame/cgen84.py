#!/usr/bin/env python3
"""Generate a native (Rust) SMB engine for the 8-4 endgame search (task L2).

The PRG ROM is fixed, so every instruction the game will execute is known at build time.
Instead of interpreting opcodes we emit one Rust `match` arm per *instruction address*, with
the opcode semantics inlined and the operand folded into a constant where the addressing mode
allows it.  Nothing of the game's own logic is translated: only the 6502 that runs it, so the
engine is exact by construction (modulo the PPU/APU/controller stubs below).

Instruction inventory comes from the SourceGen listing `.cache/smb.asm`; the opcode ->
(mnemonic, mode) map comes from `NesMario/Cpu.lean`'s `opTable`, which `tools/ace_opcodes.py
--check` pins to cynes.  Every listing line's byte count is checked against the opcode's
length and against the ROM image, so a misparse cannot silently emit wrong code.

Frame model: one frame = one pass of the NMI handler at $8082, which is where SMB runs
`ReadJoypads` and `OperModeExecutionTree`; the whole game logic of a frame lives inside it and
`rti` at $8181 ends the frame (see notes/46).  Engine state = the 2 KiB of RAM ($0000-$07FF).
Stubs: `$2002` returns an alternating vblank/sprite-0 status (the game only polls it in
"wait for sprite 0" loops); `$4016` is a real 8-bit shift register fed with the pad byte;
PPU/APU writes are dropped.

Usage:
    python tools/endgame/cgen84.py --emit      # write tools/endgame/gen84.rs
    python tools/endgame/cgen84.py --stats     # parse + validate, print inventory
"""
import argparse
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
ASM = os.path.join(ROOT, '.cache', 'smb.asm')
CPU = os.path.join(ROOT, 'NesMario', 'Cpu.lean')
ROMF = os.path.join(ROOT, 'super-mario.nes')
OUT = os.path.join(ROOT, 'tools', 'endgame', 'gen84.rs')
OUT_T = os.path.join(ROOT, 'tools', 'endgame', 'gen84t.rs')

MODE_NORM = {'axm': 'axr', 'aym': 'ayr', 'zxm': 'zxr', 'zym': 'zyr', 'ixm': 'ixr', 'iym': 'iyr'}

ALIAS = {'AAL': 'asl', 'LAR': 'lsr', 'RAL': 'rol', 'RAR': 'ror'}

MNEMONICS = set('''adc and asl bcc bcs beq bit bmi bne bpl brk bvc bvs clc cld cli clv cmp cpx cpy
dec dex dey eor inc inx iny jmp jsr lda ldx ldy lsr nop ora pha php pla plp rol ror rti rts sbc
sec sed sei sta stx sty tax tay tsx txa txs tya'''.split())

def _msize(mode):
    """Instruction length from a Lean opTable mode name (`r`ead/`w`rite/`m`odify suffix)."""
    if mode in ('imp', 'acc'):
        return 1
    if mode in ('imm', 'rel'):
        return 2
    if mode == 'ind':
        return 3
    base = mode[:2]
    return {'ab': 3, 'ax': 3, 'ay': 3, 'zp': 2, 'zx': 2, 'zy': 2, 'ix': 2, 'iy': 2}[base]


MODE_SIZE = {}   # filled lazily by size_of()
def size_of(mode):
    if mode not in MODE_SIZE:
        MODE_SIZE[mode] = _msize(mode)
    return MODE_SIZE[mode]

LINE = re.compile(r'^([0-9a-f]{4}): ((?:[0-9a-f]{2} )+)\s*(\S+)?\s*(.*)$')


def op_table():
    src = open(CPU, encoding='utf-8').read()
    start = src.index('def opTable')
    body = src[start:src.index(']', start)]
    pairs = re.findall(r'\(\.(\w+), \.(\w+)\)', body)
    assert len(pairs) == 256, len(pairs)
    return pairs


def parse_asm(tab):
    """`{addr: (length, mnem, opcode, mode, bytes)}` for instruction lines; data lines get None."""
    items, bad = {}, []
    for raw in open(ASM, encoding='utf-8', errors='replace'):
        m = LINE.match(raw.rstrip('\n'))
        if not m:
            continue
        addr = int(m.group(1), 16)
        bs = bytes.fromhex(m.group(2).strip())
        rest = ((m.group(3) or '') + ' ' + m.group(4)).split(';')[0].strip()
        toks = rest.split()
        mn = None
        if toks and not toks[0].startswith('.'):
            if toks[0].lower() in MNEMONICS:
                mn = toks[0].lower()
            elif len(toks) > 1 and toks[1].lower() in MNEMONICS:
                mn = toks[1].lower()
        if addr in items:
            if mn is not None or items[addr][1] is not None:
                bad.append((addr, 'duplicate code address'))
            continue
        if mn is None:
            items[addr] = (len(bs), None, None, None, bs)
            continue
        opc = bs[0]
        tmn, mode = tab[opc]
        mode = MODE_NORM.get(mode, mode)
        if ALIAS.get(tmn, tmn.lower()) != mn:
            bad.append((addr, 'mnemonic %s vs opcode %02x=%s/%s' % (mn, opc, tmn, mode)))
            continue
        if mn == 'bit' and len(bs) == 1 and mode == 'abr':
            # SourceGen hides the two operand bytes of the `bit abs` "skip" trick
            # (MoveAllSpritesOffscreen $8222, QuestionBlockRow $996a, Bridge_* $997b/$997e):
            # they are the first bytes of the *next* routine, so they overlap real code.
            bs = bs + rom()[addr - 0x8000 + 1:addr - 0x8000 + 3]
        if size_of(mode) != len(bs):
            bad.append((addr, 'len %d vs %s/%s=%d' % (len(bs), tmn, mode, size_of(mode))))
            continue
        items[addr] = (len(bs), mn, opc, mode, bs)
    return items, bad


def rom():
    d = open(ROMF, 'rb').read()[16:16 + 0x8000]
    assert len(d) == 0x8000
    return d


IO_RD = {0x2002: 'ppu_status()', 0x4016: 'joy_rd()', 0x4017: '0u8', 0x4015: '0u8'}
IO_WR = range(0x2000, 0x2008)


def ab(bs):
    return (bs[1] if len(bs) > 1 else 0) | ((bs[2] if len(bs) > 2 else 0) << 8)


def is_plain(mode):
    return mode in ('zpr', 'zpw', 'abr', 'abw')


def ea_expr(mode, bs):
    lo, hi = (bs[1] if len(bs) > 1 else 0), (bs[2] if len(bs) > 2 else 0)
    a = lo | (hi << 8)
    if mode in ('zpr', 'zpw'):
        return '0x%04xu16' % a
    if mode in ('zxr', 'zxw'):
        return '((0x%02xu8).wrapping_add(x) as u16)' % lo
    if mode in ('zyr', 'zyw'):
        return '((0x%02xu8).wrapping_add(y) as u16)' % lo
    if mode in ('abr', 'abw'):
        return '0x%04xu16' % a
    if mode in ('axr', 'axw'):
        return '(0x%04xu16).wrapping_add(x as u16)' % a
    if mode in ('ayr', 'ayw'):
        return '(0x%04xu16).wrapping_add(y as u16)' % a
    if mode in ('ixr', 'ixw'):
        return ('{ let zp = ((0x%02xu8).wrapping_add(x) as usize) & 0xFF; '
                '(M[zp] as u16) | ((M[(zp + 1) & 0xFF] as u16) << 8) }' % lo)
    if mode in ('iyr', 'iyw'):
        return ('{ let zp = 0x%02xusize; '
                '((M[zp] as u16) | ((M[(zp + 1) & 0xFF] as u16) << 8)).wrapping_add(y as u16) }' % lo)
    if mode == 'ind':
        return ('{ let p = 0x%04xusize; (M[p] as u16) | ((M[p + 1] as u16) << 8) }' % a)
    raise AssertionError(mode)


# PPUSTATUS ($2002) reads inside the NMI handler.  On hardware the two sprite-0
# waits below spin until the raster reaches sprite 0; the spin touches no RAM (only A
# and the status bits), and it sits after the pre-game-logic RAM writes and before
# OperModeExecutionTree, so returning the "already past" value is RAM-equivalent for
# a frame that we define as ending at the handler's rti.  $813d waits for bit6 clear,
# $8150 waits for bit6 set (see the listing at 813d-8155).
STATUS = {0x813d: '0x00', 0x8150: '0x40'}


def rd(mode, bs, addr=0):
    if mode == 'imm':
        return '0x%02xu8' % bs[1]
    if is_plain(mode) and ab(bs) == 0x2002:
        return STATUS.get(addr, '0x00')
    if is_plain(mode) and ab(bs) in IO_RD:
        return IO_RD[ab(bs)]
    return 'M[(%s) as usize]' % ea_expr(mode, bs)


def wr(mode, bs, val):
    if is_plain(mode):
        a = ab(bs)
        if a == 0x4016:
            return 'joy_strobe(%s);' % val
        if a in IO_WR or 0x4000 <= a < 0x4018:
            return ''
    return 'M[(%s) as usize] = %s;' % (ea_expr(mode, bs), val)


def emit(mn, mode, bs, addr, ln):
    """Rust statements for one instruction.  `pc`/`continue` handled here for transfers."""
    nxt = addr + ln
    if mn in ('lda', 'ldx', 'ldy'):
        r = {'lda': 'a', 'ldx': 'x', 'ldy': 'y'}[mn]
        return ['%s = %s; nz!(%s);' % (r, rd(mode, bs, addr), r)]
    if mn in ('sta', 'stx', 'sty'):
        return [wr(mode, bs, {'sta': 'a', 'stx': 'x', 'sty': 'y'}[mn])]
    if mn in ('cmp', 'cpx', 'cpy'):
        return ['cmpf!(%s, %s);' % ({'cmp': 'a', 'cpx': 'x', 'cpy': 'y'}[mn], rd(mode, bs, addr))]
    if mn in ('and', 'ora', 'eor'):
        op = {'and': '&=', 'ora': '|=', 'eor': '^='}[mn]
        return ['a %s %s; nz!(a);' % (op, rd(mode, bs, addr))]
    if mn in ('adc', 'sbc'):
        return ['%s!(%s);' % (mn, rd(mode, bs, addr))]
    if mn == 'bit':
        return ['{ let m = %s; z = (a & m) == 0; n = (m & 0x80) != 0; v = (m & 0x40) != 0; }'
                % rd(mode, bs, addr)]
    if mn in ('asl', 'lsr', 'rol', 'ror'):
        if mode == 'acc':
            return ['rmw_acc!(%s);' % mn]
        return ['{ let e = (%s) as usize; let m = M[e]; %s }' % (
            ea_expr(mode, bs),
            {'asl': 'let t = m << 1; c = (m & 0x80) != 0; M[e] = t; nz!(t);',
             'lsr': 'let t = m >> 1; c = (m & 1) != 0; M[e] = t; nz!(t);',
             'rol': 'let t = (m << 1) | (c as u8); c = (m & 0x80) != 0; M[e] = t; nz!(t);',
             'ror': 'let t = (m >> 1) | ((c as u8) << 7); c = (m & 1) != 0; M[e] = t; nz!(t);'}[mn])]
    if mn in ('inc', 'dec'):
        op = 'wrapping_add(1)' if mn == 'inc' else 'wrapping_sub(1)'
        return ['{ let e = (%s) as usize; let t = M[e].%s; M[e] = t; nz!(t); }' % (ea_expr(mode, bs), op)]
    if mn == 'jmp':
        return ['pc = %s; continue;' % ea_expr(mode, bs)]
    if mn == 'jsr':
        return ['push16!(0x%04x); pc = 0x%04x; continue;' % (nxt, ab(bs))]
    if mn == 'rts':
        return ['pc = pop16!().wrapping_add(1); continue;']
    if mn in ('rti', 'brk'):
        return ['STEPSN = steps; return;']
    br = {'bcc': '!c', 'bcs': 'c', 'beq': 'z', 'bne': '!z', 'bmi': 'n', 'bpl': '!n',
          'bvc': '!v', 'bvs': 'v'}
    if mn in br:
        rel = bs[1] - 256 if bs[1] > 127 else bs[1]
        return ['if %s { pc = 0x%04x; } else { pc = 0x%04x; } continue;'
                % (br[mn], (nxt + rel) & 0xFFFF, nxt)]
    if mn == 'pha':
        return ['push!(a);']
    if mn == 'php':
        return ['push!(0x20 | ((c as u8) << 0) | ((z as u8) << 1) | ((d as u8) << 3)'
                ' | ((v as u8) << 6) | ((n as u8) << 7));']
    if mn == 'pla':
        return ['a = pop!(); nz!(a);']
    if mn == 'plp':
        return ['{ let p = pop!(); c = p & 1 != 0; z = p & 2 != 0; d = p & 8 != 0;'
                ' v = p & 0x40 != 0; n = p & 0x80 != 0; }']
    if mn in ('tax', 'tay', 'txa', 'tya', 'tsx'):
        d = {'tax': ('x', 'a'), 'tay': ('y', 'a'), 'txa': ('a', 'x'),
             'tya': ('a', 'y'), 'tsx': ('x', 'sp')}[mn]
        return ['%s = %s; nz!(%s);' % (d[0], d[1], d[0])]
    if mn == 'txs':
        return ['sp = x;']
    if mn in ('inx', 'iny', 'dex', 'dey'):
        r = {'inx': 'x', 'iny': 'y', 'dex': 'x', 'dey': 'y'}[mn]
        op = 'wrapping_add(1)' if mn in ('inx', 'iny') else 'wrapping_sub(1)'
        return ['%s = %s.%s; nz!(%s);' % (r, r, op, r)]
    if mn in ('clc', 'sec', 'cld', 'sed', 'clv', 'cli', 'sei', 'nop'):
        return {'clc': ['c = false;'], 'sec': ['c = true;'], 'cld': ['d = false;'],
                'sed': ['d = true;'], 'clv': ['v = false;']}.get(mn, [])
    raise AssertionError('unhandled ' + mn)


PRELUDE = r'''// @generated by tools/endgame/cgen84.py -- do not edit.
// Native re-compilation of the SMB PRG (mapper 0, $8000-$FFFF) for the 8-4 endgame search.
#![allow(dead_code, unused_assignments, unused_variables, unused_mut, unused_parens,
         unused_must_use, non_snake_case, static_mut_refs, clippy::all)]
use std::io::{self, BufRead, Write};

const ROM: [u8; 0x8000] = [%ROM%];

static mut M: [u8; 0x10000] = [0u8; 0x10000];
static mut JOY0: u8 = 0;
static mut JOY_IDX: u32 = 0;
static mut JOY_STROBE: u8 = 0;
static mut PPU_READS: u32 = 0;
static mut BUSTED: u32 = 0;
static mut RING: [u16; 256] = [0u16; 256];
static mut STEPSN: u32 = 0;

#[inline(always)]
unsafe fn ppu_status() -> u8 {
    PPU_READS += 1;
    if PPU_READS & 1 == 0 { 0x40 } else { 0x00 }
}

#[inline(always)]
unsafe fn joy_rd() -> u8 {
    let b = (JOY0 >> (JOY_IDX & 7)) & 1;
    if JOY_STROBE == 0 && JOY_IDX < 8 { JOY_IDX += 1; }
    b
}

#[inline(always)]
unsafe fn joy_strobe(v: u8) {
    JOY_STROBE = v & 1;
    if JOY_STROBE != 0 { JOY_IDX = 0; }
}
'''

MACROS = r'''macro_rules! nz { ($v:expr) => {{ let t = $v; z = t == 0; n = (t & 0x80) != 0; }} }

macro_rules! cmpf { ($r:expr, $m:expr) => {{
    let r = $r; let m = $m; let t = r.wrapping_sub(m);
    c = r >= m; z = t == 0; n = (t & 0x80) != 0;
}} }

macro_rules! adc { ($m:expr) => {{
    let m = $m;
    let bin = (a as u16) + (m as u16) + (c as u16);
    v = (((a ^ m) & 0x80) == 0) && (((a ^ (bin as u8)) & 0x80) != 0);
    if d {
        let mut lo = (a & 0x0F) as u16 + (m & 0x0F) as u16 + (c as u16);
        let mut hi = (a >> 4) as u16 + (m >> 4) as u16;
        if lo > 9 { lo += 6; hi += 1; }
        if hi > 9 { hi += 6; }
        a = (((hi & 0x0F) << 4) | (lo & 0x0F)) as u8;
        c = hi > 0x0F;
        z = a == 0;
        n = (a & 0x80) != 0;
    } else {
        a = bin as u8;
        c = bin > 0xFF;
        z = a == 0;
        n = (a & 0x80) != 0;
    }
}} }

macro_rules! sbc { ($m:expr) => {{
    let m = $m;
    let borrow = 1 - (c as u16);
    let bin = (a as u16).wrapping_sub(m as u16).wrapping_sub(borrow);
    v = (((a ^ m) & 0x80) != 0) && (((a ^ (bin as u8)) & 0x80) != 0);
    if d {
        let mut lo = (a & 0x0F) as i16 - (m & 0x0F) as i16 - borrow as i16;
        let mut hi = (a >> 4) as i16 - (m >> 4) as i16;
        if lo < 0 { lo += 10; hi -= 1; }
        if hi < 0 { hi += 10; }
        a = (((hi & 0x0F) << 4) | (lo & 0x0F)) as u8;
        c = bin < 0x100;
        z = a == 0;
        n = (a & 0x80) != 0;
    } else {
        a = bin as u8;
        c = bin <= 0xFF;
        z = a == 0;
        n = (a & 0x80) != 0;
    }
}} }

macro_rules! rmw_acc { ($mn:ident) => {{
    match stringify!($mn) {
        "asl" => { c = (a & 0x80) != 0; a = a << 1; nz!(a); }
        "lsr" => { c = (a & 1) != 0; a = a >> 1; nz!(a); }
        "rol" => { let t = (a << 1) | (c as u8); c = (a & 0x80) != 0; a = t; nz!(a); }
        "ror" => { let t = (a >> 1) | ((c as u8) << 7); c = (a & 1) != 0; a = t; nz!(a); }
        _ => unreachable!(),
    }
}} }

macro_rules! push { ($v:expr) => {{ M[(0x100 | sp as usize)] = $v; sp = sp.wrapping_sub(1); }} }
macro_rules! pop { () => {{ sp = sp.wrapping_add(1); M[(0x100 | sp as usize)] }} }
macro_rules! push16 { ($v:expr) => {{
    let t = $v;
    push!(((t >> 8) & 0xFF) as u8);
    push!((t & 0xFF) as u8);
}} }
macro_rules! pop16 { () => {{
    let lo = pop!() as u16;
    let hi = pop!() as u16;
    (hi << 8) | lo
}} }

'''

MAIN = r'''
// ---------------------------------------------------------------- harness
unsafe fn ram() -> &'static mut [u8] { &mut M[0..0x800] }

unsafe fn boot() { M[0x8000..0x10000].copy_from_slice(&ROM); }

fn hex(b: &[u8]) -> String {
    let mut s = String::with_capacity(b.len() * 2);
    for x in b { s.push_str(&format!("{:02x}", x)); }
    s
}

fn unhex(s: &str) -> Vec<u8> {
    let s = s.trim();
    let b = s.as_bytes();
    let mut v = Vec::with_capacity(b.len() / 2);
    let mut i = 0;
    while i + 1 < b.len() {
        let hi = (b[i] as char).to_digit(16).expect("hex") as u8;
        let lo = (b[i + 1] as char).to_digit(16).expect("hex") as u8;
        v.push((hi << 4) | lo);
        i += 2;
    }
    v
}

fn main() {
    unsafe { boot(); }
    let stdin = io::stdin();
    let mut out = io::stdout();
    for line in stdin.lock().lines() {
        let line = match line { Ok(l) => l, Err(_) => break };
        let mut it = line.split_whitespace();
        let cmd = match it.next() { Some(c) => c, None => continue };
        match cmd {
            "LOAD" => {
                let v = unhex(it.next().unwrap_or(""));
                unsafe { ram()[..v.len()].copy_from_slice(&v); }
                writeln!(out, "OK").unwrap();
            }
            "STATE" => {
                let v: Vec<u8> = unsafe { ram().to_vec() };
                writeln!(out, "S {}", hex(&v)).unwrap();
            }
            "RUN" => {
                let n: usize = it.next().unwrap().parse().unwrap();
                let ps = unhex(it.next().unwrap_or(""));
                for i in 0..n {
                    let pad = if ps.is_empty() { 0 } else { ps[i % ps.len()] };
                    unsafe { frame(pad); }
                }
                let v: Vec<u8> = unsafe { ram().to_vec() };
                writeln!(out, "S {}", hex(&v)).unwrap();
            }
            "RUNONE" => {
                let pad = it.next().map(|s| u8::from_str_radix(s, 16).unwrap()).unwrap_or(0);
                unsafe { frame(pad); }
                let v: Vec<u8> = unsafe { ram().to_vec() };
                writeln!(out, "S {} B{}", hex(&v), unsafe { BUSTED }).unwrap();
            }
            "OPERMODE" => {
                let v = unsafe { M[0x0770] as i32 };
                let b = unsafe { BUSTED };
                writeln!(out, "O {} {}", v, b).unwrap();
            }
            "BENCH" => {
                let n: usize = it.next().unwrap().parse().unwrap();
                let t = std::time::Instant::now();
                for _ in 0..n { unsafe { frame(0x01) }; }
                let dt = t.elapsed().as_secs_f64();
                writeln!(out, "B {} {:.3}", n, dt).unwrap();
            }
            "RING" => {
                let n = unsafe { STEPSN } as usize;
                let mut v = String::new();
                for i in 0..256usize {
                    let k = (n + i) & 0xFF;
                    v.push_str(&format!("{:04x} ", unsafe { RING[k] }));
                }
                writeln!(out, "R {}", v).unwrap();
            }
            "QUIT" => break,
            _ => { writeln!(out, "ERR").unwrap(); }
        }
        out.flush().unwrap();
    }
}
'''


def build(do_emit=False, stats=False, trace=False):
    tab = op_table()
    items, bad = parse_asm(tab)
    if bad:
        for a, why in bad[:20]:
            print('PARSE ERROR %04x: %s' % (a, why))
        raise SystemExit('parse errors: %d' % len(bad))
    code = {a: v for a, v in items.items() if v[1] is not None}
    r = rom()
    for a, (ln, mn, opc, mode, bs) in code.items():
        if r[a - 0x8000:a - 0x8000 + ln] != bs:
            raise SystemExit('ROM mismatch at %04x: listing %s rom %s'
                             % (a, bs.hex(), r[a - 0x8000:a - 0x8000 + ln].hex()))
    if stats:
        print('instructions %d, data-bearing listing lines %d' % (len(code), len(items) - len(code)))
        lo, hi = min(code), max(code)
        print('code range %04x..%04x' % (lo, hi))
    if not do_emit:
        return code
    oneline = ','.join('0x%02x' % b for b in r)
    src = [PRELUDE.replace('%ROM%', oneline)]
    src.append('pub unsafe fn frame(pad: u8) {')
    src.append('    JOY0 = pad; JOY_IDX = 0; JOY_STROBE = 0; PPU_READS = 0; BUSTED = 0;')
    src.append('    let mut a: u8 = 0; let mut x: u8 = 0; let mut y: u8 = 0;')
    src.append('    let mut sp: u8 = 0xfd;')
    src.append('    let mut c = false; let mut z = false; let mut n = false;')
    src.append('    let mut v = false; let mut d = false;')
    src.append(MACROS)
    src.append('    let mut pc: u16 = 0x8082;')
    src.append('    let mut steps: u32 = 0;')
    src.append('    loop {')
    src.append('        steps += 1;')
    src.append('        if steps > 400_000 { BUSTED = 1; STEPSN = steps; return; }')
    src.append('        match pc {')
    for a in sorted(code):
        ln, mn, opc, mode, bs = code[a]
        body = emit(mn, mode, bs, a, ln)
        if trace and body:
            body = ['RING[(steps & 0xFF) as usize] = 0x%04xu16;' % a] + body
        if body:
            src.append('        0x%04x => { %s }' % (a, ' '.join(body)))
        else:
            src.append('        0x%04x => { pc = 0x%04x; }' % (a, a + ln))
    src.append('            _ => { return; }')
    src.append('        }')
    src.append('    }')
    src.append('}')
    src.append(MAIN)
    out = OUT_T if trace else OUT
    with open(out, 'w', encoding='utf-8', newline='\n') as f:
        f.write('\n'.join(src) + '\n')
    print('wrote %s (%d instructions, %d KB)' % (out, len(code), os.path.getsize(out) // 1024))
    return code


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--emit', action='store_true')
    ap.add_argument('--stats', action='store_true')
    ap.add_argument('--trace', action='store_true', help='emit gen84t.rs with a PC ring buffer')
    args = ap.parse_args()
    build(do_emit=args.emit, stats=args.stats, trace=args.trace)
