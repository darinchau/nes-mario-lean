# cynes timing semantics (reference for the Lean model)

Source: cynes `src/{nes,cpu,ppu,apu,mapper}.cpp` (cloned in /c/tmp/pi-github-repos/runtime-*/919c*/src).
These are the facts the Lean model must replicate so Lean frame k == cynes `step` k.

## Bus access = 1 CPU cycle = 3 PPU dots
```
NES::read(a):  apu.tick(true);  ppu.tick(); ppu.tick(); open_bus = read_cpu(a); ppu.tick(); cpu.poll();
NES::write(a): apu.tick(false); ppu.tick(); ppu.tick(); open_bus = v; write_cpu(a,v); ppu.tick(); cpu.poll();
dummy_read:    apu.tick(true);  ppu.tick() x3; cpu.poll();          (open bus unchanged)
```
A register access sees the PPU **after 2 dots** of its cycle.

* `read_cpu`: <$2000 RAM[a&$7FF]; <$4000 ppu.read(a&7); $4016/$4017 controller; <$4018 apu.read
  (only $4015 returns status, others return open bus); else mapper (NROM: $6000-$7FFF PRG-RAM,
  $8000-$FFFF PRG (32K, `super-mario.nes` header 4e45531a 02 01 01 00 → NROM-256, vertical mirroring);
  unmapped ($4018-$5FFF) → open bus).
* `write_cpu`: RAM; PPU regs; $4016: `if !(v&1)` copy pad status into shifters; <$4018 apu.write
  ($4014 = OAM DMA); else mapper.
* Controller read: `v = shifter>>7; shifter <<= 1; return (open_bus & 0xE0) | v` (open bus = $40
  from the high byte of `lda $4016`).
* `NES::step(pad)`: set pad status, then `while (!ppu.is_frame_ready()) cpu.tick()`; frame_ready is
  set at (241,1) and cleared when read → step returns at the end of the instruction (+ any
  interrupt sequence) during which dot (241,1) occurred.

## CPU (cpu.cpp) — every bus access listed
`tick()`: `op = read(pc++)`; addressing mode; instruction; then
`if (delay_nmi || delay_irq)`: read(pc), read(pc), write push PCH, push PCL, push P|U (no B),
set I, PCL = read(vec), PCH = read(vec+1). vec = $FFFA if should_nmi (then should_nmi=false) else $FFFE.

`poll()` (after every cycle): `delay_nmi = should_nmi; if (!edge && line) should_nmi = true; edge = line;`
→ NMI taken after instruction I iff line rose at/before the poll of I's second-to-last cycle.

Addressing modes (after opcode fetch):
* imp/acc: dummy read(pc) (`addr_imp`, `addr_acc` — real reads through NES::read, so they tick).
* imm: read(pc++).
* zpr: read(pc++) → ta; read(ta). zpw: read(pc++) only.
* zxr/zyr: read(pc++) → ta; read(ta) dummy; ta=(ta+X/Y)&$FF; [zxr: read(ta)]. zxw/zyw: no final read.
* abr: read lo, read hi, read(ta). abw: read lo, read hi.
* axr/ayr: read lo; read hi; read((hi<<8)|((lo+i)&$FF)); if page crossed: ta+=$100, read(ta) again.
* axw/ayw: same but the second read is skipped (always 1 dummy read at the unfixed address).
* axm/aym (RMW abs,X): axw then read(ta) — i.e. always 5 accesses before the op.
* ind (JMP): read lo, read hi of pointer; read(ptr), read((ptr&$FF00)|((ptr+1)&$FF)).
* ixr: read(pc++) → p; dummy read(p); p+=X; read(p), read((p+1)&$FF) → ta; read(ta). ixw: no final read.
* iyr: read(pc++) → p; read(p) lo; read((p+1)&$FF) hi; read((hi<<8)|((lo+Y)&$FF)); if carry: read(ta+$100).
  (note: iyr's page test is `translated & 0xFF00` with translated = lo+Y, equivalent.)
* iyw: same, without the fix-up read. iym = iyw + read(ta).
* rel: read(pc++) → offset.

Opcode table: STA/STX/STY use the *w modes; RMW (ASL/LSR/ROL/ROR/INC/DEC) use zpr/zxr/abr/axm
(note: RMW abs,X = axm; zp = zpr; zp,X = zxr; abs = abr); loads/ALU use *r; JMP abs = abw, JMP ind = ind;
JSR = abw.

Instructions (bus accesses beyond the addressing mode):
* RMW: write(ta, old) (dummy write), compute, write(ta, new). Accumulator forms (aal/lar/ral/rar): none.
* Branch taken: if `should_irq && !delay_irq` then should_irq=false; read(pc); if page cross read(pc) again.
  Not taken: nothing extra. (Branch NMI-delay quirk is NOT modelled for NMI in cynes.)
* JSR: read(pc) dummy; pc--; push PCH, push PCL; pc=ta.  (addr mode abw read lo+hi first: total 6)
* RTS: s++; read(pc); read(pc); PCL=read($100|s); PCH=read($100|++s); pc++.  (+ imp dummy read = 6)
* RTI: s++; read(pc); P=read($100|s)&$CF; PCL=read(++s); PCH=read(++s). (+ imp = 6)
* PHA/PHP: write($100|s--, A / P|B|U). (+imp = 3)
* PLA/PLP: s++; read(pc); A=read / P=read&$CF. (+imp = 4)
* BRK: pc++; push PCH, PCL, P|B|U; set I; read vec lo/hi; delay_nmi=false. (vector $FFFA if should_nmi)
* JAM (illegal $02 etc.): frozen = true → `step` returns immediately (cynes freezes).
* P register: cynes stores `P & 0xCF` on PLP/RTI (B and U cleared internally); pushes OR in U (and B for PHP/BRK).
  Power: A=X=Y=0, S=$FD, P=I(0x04). Reset: S-=3, P|=I.
* SBC = ADC with m^0xFF; CMP C = a>=m; BIT sets Z,V,N. No decimal mode.

## PPU (ppu.cpp)
### tick()
```
if x > 339: x = 0; if ++y > 261: y = 0; sprite_count = 0; odd ^= 1; decay timers--
            reset_foreground_data()      // sprite_count_next = count; zero_line = zero_should; ...
            if y == 261: overflow = zero_hit = false; clear fg shifters
else: x++
  if y < 240:  visible-line work (bg shifters x<257 or 321..336; incY at 256; resetX at 257;
               update fg shifter 2..256; x<65 clear secondary OAM; x<257 sprite eval (even x);
               x<321 load fg shifter; x in 1..256: pixel = blend_colors() → may set sprite-0 hit)
  elif y == 240 && x == 1: read_ppu(v)
  elif y == 261: x==1: vblank=false, NMI line=false; bg shifters; incY@256; resetX@257; resetY 280..304;
               fg loads; if rendering && (x==337||x==339): dummy NT read; if x==339 && odd: x = 340
  elif y == 241 && x == 1: if !prevent_vbl { vblank = true; if ctrl.nmi: NMI line = true }
               prevent_vbl = false; frame_ready = true
rendering_enabled_delayed / rendering_enabled = bg||fg  (one-dot delay)
delayed PPUADDR write: counter 3 → v = t (on reaching 0)
```
Power/reset: x = y = 0xFF00 (uint16; first wrap happens after many ticks), vblank=1 at power,
overflow=1 at power, all ctrl/mask false.

### Sprite-0 hit pipeline (needed for SMB's `Sprite0Hit` busy-wait at $8150)
* Evaluation (dots 65..256, even x, rendering enabled) of line y: for OAM sprite n, if
  `0 <= y - OAM[n*4] < size` (size 8 or 16 by ctrl bit5) it is copied to secondary OAM; sprite 0 in range →
  `zero_should = true`. At line end, `zero_line = zero_should` (so the hit applies to line y+1 rendering,
  i.e. sprite Y+1..Y+size scanlines, as on hardware).
* Fetch 257..320 loads pattern bytes from CHR (sprite table by ctrl bit3, or 8x16), flips by attr.
* Per pixel (dot x in 1..256, pixel x-1): sprites with position counter 0 output their MSB bit; first
  opaque sprite wins; if it's sprite 0 and x != 256 → fg_zero_hit. If BG pixel and FG pixel both opaque
  and fg_zero_hit and zero_line and (x>8 || left-clip bits) → status zero_hit = true.
  BG pixel opaque requires mask.bg and (x>8 || bg_left); FG requires mask.fg and (x>8 || fg_left).
* BG pixel = bit (15 - fine_x) of the BG shifters, loaded from nametable/CHR via v.
  ⇒ To decide when sprite-0 hit occurs we need: OAM (from DMA of $0200), nametable VRAM (2 KiB),
  CHR-ROM, ctrl/mask, v/t/fine-x scroll. Palette is irrelevant for opacity.

### Register reads
* $2002: result = (decay & 0x1F) | overflow<<5 | zero_hit<<6 | vblank<<7; vblank=false; NMI line=false;
  w=0; if (y==241 && x==0) prevent_vbl = true.
* $2004: OAM[oamaddr]. $2007: if read_delay==0: buffered read (palette special case), v += inc
  (if not rendering or in vblank, else incX/incY), read_delay = 6. Others: decay (open bus latch).
* Decay: register_decay bits fade after 30 frames without refresh — irrelevant for SMB.

### Register writes
* $2000: t nametable bits; inc; sprite table; bg table; sprite size; nmi enable. If nmi=0: line=false;
  elif vblank: line=true (NMI can be retriggered by writing $2000 during vblank).
* $2001: mask bits. $2003: oamaddr. $2004: if in vblank or not rendering: (attr byte &= $E3) OAM[addr++]=v,
  else addr += 4.
* $2005: w=0: fine_x = v&7, t coarse X; w=1: t fine Y/coarse Y. Toggle w.
* $2006: w=0: t hi = v&$3F (t &= $00FF; t |= v<<8 — note cynes does not mask to $3F here);
  w=1: t lo; delayed v=t after 3 dots.
* $2007: if v>=$3F00 palette write; else if vblank/not rendering write VRAM else glitch write;
  v += inc (or incX/incY during rendering).

## APU (apu.cpp)
* `tick(reading)`: `if reading: perform_pending_dma()`; `latch_cycle ^= 1`; frame counter (IRQ inhibited
  matters only if I flag is clear — SMB never executes CLI, so IRQs are irrelevant).
* DMC: `$4015` bit 4 enables DMC; SMB never enables it, so `load_delta_channel_byte` (which steals
  cycles) never runs. Assert this in the Lean model (fault if bit 4 set).
* OAM DMA: write $4014 sets pending. On the next *read* cycle's apu.tick (before that read's PPU ticks):
  `if !latch_cycle: dummy_read()`; `dummy_read()`; then 256× { v=read(page<<8 | i); write($2004, v) }.
  These nested reads/writes tick PPU/APU/poll normally. So DMA = 513 or 514 cycles inserted *before* the
  triggering read (which in SMB is the opcode fetch of the instruction after `sta $4014`).
* APU reset: writes $4015=0, $4017=... via NES::write (2 cycles).

## Reset / boot
Power: cpu.power (reads reset vector with read_cpu, no ticks), ppu.power, apu.power, palette boot
values, RAM/OAM zero, then 8 dummy reads.
`NES::reset` → cpu.reset (reads vector, no ticks); ppu.reset; apu.reset (2 write cycles); 8 dummy reads.
Our oracle boot (tools/replay.py `boot()`): power, force savestate byte 24 = 0, `step(1)`, `reset()`,
then FM2 frame i ↔ `step` i.

## SMB-specific facts
* NMI handler at $8082; ends with `lda $2002; pla; ora #$80; sta $2000; rti` (re-enable NMI).
  `EndlessLoop` at $8057 (`jmp $8057`).
* $8138: if Sprite0HitDetectFlag ($0722): `Sprite0Clr` loop waits for $2002 bit6 = 0 (end of vblank),
  then MoveSpritesOffscreen/SpriteShuffler, then `Sprite0Hit` loop waits for bit6 = 1, then HBlankDelay
  (ldy #$14 loop), then writes scroll. The sprite-0 wait duration depends on OAM sprite 0
  (Sprite0Data at $8fcb: $18,$ff,$23,$58 → Y=$18, tile $FF, attr $23, X=$58) and status-bar BG tiles.
* No CLI/SED in the code; BRK only via wild jumps (ACE).
