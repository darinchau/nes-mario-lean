"""Independent writer inventory for the bytes projected by Room4WaterStep.lean.

Resolves equates from .cache/smb.txt and lists every instruction that stores to / alters
$57, $0705, $0700, $33, $45, $0703 (plus $0400 for cross-check), with the enclosing label.
Read-only.
"""
import re, sys

TARGETS = {0x57:'$57 Player_X_Speed', 0x705:'$0705 Player_X_MoveForce',
           0x700:'$0700 Player_XSpeedAbsolute', 0x33:'$33 PlayerFacingDir',
           0x45:'$45 Player_MovingDir', 0x703:'$0703 RunningSpeed',
           0x400:'$0400 SprObject_X_MoveForce', 0x704:'$0704 SwimmingFlag'}
MNEM = set('''adc and asl bcc bcs beq bit bmi bne bpl brk bvc bvs clc cld cli clv cmp cpx cpy dec
dex dey eor inc inx iny jmp jsr lda ldx ldy lsr nop ora pha php pla plp rol ror rti rts sbc sec
sed sei sta stx sty tax tay tsx txa txs tya'''.split())
STORE = {'sta','stx','sty','inc','dec','asl','lsr','rol','ror'}
EQ = re.compile(r'^\s*([A-Za-z_][\w]*)\s+\.eq\s+\$([0-9a-fA-F]+)')
ADDRLINE = re.compile(r'^([0-9a-f]{4}):')
LBL = re.compile(r'^([0-9a-f]{4}):\s+(?:[0-9a-f+]{2} ?)+[ \t]+([A-Za-z_][\w]*)')

eqs = {}
for ln in open('.cache/smb.txt', encoding='utf-8', errors='replace'):
    m = EQ.match(ln)
    if m: eqs.setdefault(m.group(1), int(m.group(2), 16))

def resolve(op):
    m = re.match(r'^([A-Za-z_][\w]*|\$[0-9a-fA-F]+)(?:\s*,\s*([xy]))?$', op)
    if not m: return None, None
    t = m.group(1)
    a = int(t[1:], 16) if t.startswith('$') else eqs.get(t)
    return (a, m.group(2)) if a is not None else (None, None)

lines = open('.cache/smb.txt', encoding='utf-8', errors='replace').read().splitlines()
labels = [(i, int(m.group(1),16), m.group(2)) for i, ln in enumerate(lines)
          if (m := LBL.match(ln))]
hits, indirect = [], []
for i, ln in enumerate(lines):
    am = ADDRLINE.match(ln)
    if not am: continue
    body = ln[am.end():]
    toks = body.split()
    k = next((j for j, t in enumerate(toks) if t in MNEM), None)
    if k is None: continue
    mnem = toks[k]
    operand = ' '.join(toks[k+1:]).split(';')[0].strip()
    cmt = body.split(';',1)[1].strip() if ';' in body else ''
    addr = int(am.group(1),16)
    lab = '?'
    for li, la, name in reversed(labels):
        if li < i: lab = f'{la:04x} {name}'; break
    if mnem in STORE and operand.startswith('('):
        indirect.append((addr, mnem, operand, cmt, lab)); continue
    if mnem not in STORE: continue
    tgt, idx = resolve(operand)
    if tgt in TARGETS:
        hits.append((addr, mnem, operand, cmt, lab, idx))
print(f'{len(hits)} direct writer(s):')
for addr, mnem, operand, cmt, lab, idx in hits:
    print(f'  ${addr:04x} {mnem:4s} {operand:22s} {cmt:46s} in {lab}{"  [+"+idx+"]" if idx else ""}')
print(f'\n{len(indirect)} indirect store site(s):')
for addr, mnem, operand, cmt, lab in indirect:
    print(f'  ${addr:04x} {mnem:4s} {operand:10s} {cmt:46s} in {lab}')
