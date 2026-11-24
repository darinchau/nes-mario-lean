#!/usr/bin/env python
"""Reference decoder for SMB (JU) area (level) data — task S2, `notes/44-route-lower-bound.md`.

Everything is derived from the ROM bytes (`super-mario.nes`, PRG at file offset 16). Object
semantics follow `ProcessAreaData`/`DecodeAreaData` ($9508/$9595 of `decompiled.html`).

Commands
  tables    pointer tables + every area-data address
  areas     decode all 34 area-data blobs
  route     decode the areas of the HappyLee route, listing trigger objects
  legs      the ROM-derived per-leg distance table (the deliverable) + TAS sanity check
  canon     canonical text listing of the decoder output (cross-check against Lean)
  romcheck  re-verify the byte ranges embedded in `NesMario/Bounds/Level.lean`
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROM_PATH = os.path.join(os.path.dirname(HERE), "super-mario.nes")


def load_prg(path=ROM_PATH):
    with open(path, "rb") as f:
        rom = f.read()
    assert len(rom) == 40976, len(rom)
    return rom[16:16 + 32768]          # mapper 0: two 16 KiB PRG banks, linear


PRG = load_prg()


def b(addr):
    return PRG[addr - 0x8000]


def bs(addr, n):
    return list(PRG[addr - 0x8000: addr - 0x8000 + n])


# ------------------------------------------------------------------------------------ ROM tables
# Each address is the operand of the load in the disassembly; verified by `tables`/`legs` against
# the TAS RAM trace (`notes/44`).
WORLD_ADDR_OFFSETS = 0x9CB4      # 8 bytes, indexed by WorldNumber ($075f, 0-based)
AREA_ADDR_OFFSETS = 0x9CBC       # 36 bytes, indexed WorldAddrOffsets[world] + area
ENEMY_ADDR_H_OFFSETS = 0x9CE0    # 4 bytes, indexed by AreaType
ENEMY_DATA_ADDR_LOW = 0x9CE4     # 34 bytes
ENEMY_DATA_ADDR_HIGH = 0x9D06    # 34 bytes
AREA_DATA_H_OFFSETS = 0x9D28     # 4 bytes
AREA_DATA_ADDR_LOW = 0x9D2C      # 34 bytes
AREA_DATA_ADDR_HIGH = 0x9D4E     # 34 bytes
PLAYER_STARTING_X_POS = 0x9116   # 4 bytes, indexed by AltEntranceControl ($0752)
CHANGE_AREA_TIMER = 0x30         # $deff: `lda #$30 / sta ChangeAreaTimer` in HandlePipeEntry


def world_addr_offsets():
    return bs(WORLD_ADDR_OFFSETS, 8)


def area_addr_offsets():
    return bs(AREA_ADDR_OFFSETS, 36)


def enemy_addr_h_offsets():
    return bs(ENEMY_ADDR_H_OFFSETS, 4)


def area_data_h_offsets():
    return bs(AREA_DATA_H_OFFSETS, 4)


def area_data_addr_low():
    return bs(AREA_DATA_ADDR_LOW, 34)


def area_data_addr_high():
    return bs(AREA_DATA_ADDR_HIGH, 34)


def enemy_data_addr_low():
    return bs(ENEMY_DATA_ADDR_LOW, 34)


def enemy_data_addr_high():
    return bs(ENEMY_DATA_ADDR_HIGH, 34)


def player_starting_x_pos():
    return bs(PLAYER_STARTING_X_POS, 4)


def area_type(ptr):
    return (ptr & 0x60) >> 5


def find_area_pointer(world, area):
    """`FindAreaPointer`: world 0-7 (WorldNumber), area 0-4."""
    return area_addr_offsets()[world_addr_offsets()[world] + area]


def getd(lst, i, d=0):
    return lst[i] if 0 <= i < len(lst) else d


def area_data_addr(ptr):
    """`GetAreaDataAddrs`.  Out-of-table indices decode as 0 (the ROM never uses them)."""
    idx = getd(area_data_h_offsets(), area_type(ptr)) + (ptr & 0x1F)
    return getd(area_data_addr_low(), idx) | (getd(area_data_addr_high(), idx) << 8)


def enemy_data_addr(ptr):
    idx = getd(enemy_addr_h_offsets(), area_type(ptr)) + (ptr & 0x1F)
    return getd(enemy_data_addr_low(), idx) | (getd(enemy_data_addr_high(), idx) << 8)


# --------------------------------------------------------------------------------- object names
LARGE_OBJECTS = ["VerticalPipe", "AreaStyleObject", "RowOfBricks", "RowOfSolidBlocks",
                 "RowOfCoins", "ColumnOfBricks", "ColumnOfSolidBlocks", "VerticalPipe"]
ROW12_OBJECTS = ["Hole_Empty", "PulleyRopeObject", "Bridge_High", "Bridge_Middle",
                 "Bridge_Low", "Hole_Water", "QuestionBlockRow_High", "QuestionBlockRow_Low"]
ROW15_OBJECTS = ["EndlessRope", "BalancePlatRope", "CastleObject", "StaircaseObject",
                 "ExitPipe", "FlagBalls_Residual"]
SMALL_OBJECTS = ["QuestionBlock", "QuestionBlock", "QuestionBlock", "Hidden1UpBlock",
                 "BrickWithItem", "BrickWithItem", "BrickWithItem", "BrickWithCoins",
                 "BrickWithItem", "WaterPipe", "EmptyBlock", "JumpSpring"]
ROW13_OBJECTS = ["IntroPipe", "FlagpoleObject", "AxeObj", "ChainObj", "CastleBridgeObj",
                 "ScrollLockObject_Warp", "ScrollLockObject", "ScrollLockObject",
                 "FrenzyFlyCheep", "FrenzyBulletOrCheep", "FrenzyStop", "LoopCmdE"]
KINDS = {0: "small", 1: "large", 2: "row12", 3: "row15", 4: "row13", 5: "page", 6: "row14"}


class Obj(object):
    __slots__ = ("off", "page", "col", "row", "kind", "idx", "name", "raw0", "raw1", "x")

    def __init__(self, **kw):
        for k, v in kw.items():
            setattr(self, k, v)

    def __repr__(self):
        return "Obj(off=%3d p%-2d c%-2d row%-2d %-22s x=%5d raw=%02x %02x)" % (
            self.off, self.page, self.col, self.row, self.name, self.x, self.raw0, self.raw1)


def kind_id(row, b1, pagesel):
    """The (kind, id) pair `DecodeAreaData` would select, or None for a page-control object."""
    if row == 0x0D and not (b1 & 0x40):
        return (5, 0)
    if row == 0x0E:
        return (6, b1 & 0x3F)
    if row == 0x0D:
        return (4, b1 & 0x3F)
    if row == 0x0C:
        return (2, (b1 & 0x70) >> 4)
    if row == 0x0F:
        return (3, (b1 & 0x70) >> 4)
    sel = b1 & 0x70
    if sel:
        idx = sel >> 4
        if sel == 0x70 and (b1 & 0x08):
            idx = 0                       # usage-control (warp) pipe decodes as VerticalPipe
        return (1, idx)
    return (0, b1 & 0x0F)


def obj_name(kind, idx):
    if kind == 1:
        return LARGE_OBJECTS[idx]
    if kind == 2:
        return ROW12_OBJECTS[idx]
    if kind == 3:
        return ROW15_OBJECTS[idx]
    if kind == 0:
        return SMALL_OBJECTS[idx]
    if kind == 4:
        return ROW13_OBJECTS[idx] if idx < len(ROW13_OBJECTS) else "Row13_%d" % idx
    if kind == 5:
        return "PageControl"
    return "Row14_AlterAreaAttributes"


def decode_area(base, limit=2048):
    """Decode the object stream at ROM address `base`.

    The first two bytes are the level header, consumed by `GetAreaDataAddrs` ($9c22) *before*
    `ProcessAreaData` runs, so decoding starts at `base + 2` (offset 2 in the ROM's `off` terms).
    """
    objs = []
    off = 2
    page = 0
    pagesel = 0
    while off < limit:
        b0 = b(base + off)
        if b0 == 0xFD:
            break
        b1 = b(base + off + 1)
        row = b0 & 0x0F
        col = b0 >> 4
        if (b1 & 0x80) and pagesel == 0:      # $9520: page-select bit d7
            page += 1
            pagesel = 1
        if row == 0x0D and not (b1 & 0x40):   # $9541: page control (only if page sel clear)
            if pagesel == 0:
                page = b1 & 0x1F
                pagesel = 1
            objs.append(Obj(off=off, page=page, col=col, row=row, kind=5, idx=0,
                            name="PageControl", raw0=b0, raw1=b1, x=page * 256 + col * 16))
            off += 2
            pagesel = 0
            continue
        k, i = kind_id(row, b1, pagesel)
        objs.append(Obj(off=off, page=page, col=col, row=row, kind=k, idx=i,
                        name=obj_name(k, i), raw0=b0, raw1=b1, x=page * 256 + col * 16))
        off += 2
        pagesel = 0
    return objs


def row0e_overrides(ptr, limit=256):
    """Scan an area's `EnemyData` for row-$0e 3-byte objects (`ParseRow0e` $c231).

    Each yields `(world, areaPointer, entrancePage)`: the ROM mechanism that lets one area data
    blob serve several destinations ("multiple uses of the same area, like the underground bonus
    areas").  Enemy objects are 2 bytes, row $0e objects are 3.
    """
    base = enemy_data_addr(ptr)
    out = []
    off = 0
    while off < limit:
        b0 = b(base + off)
        if b0 == 0xFF:
            break
        row = b0 & 0x0F
        if row == 0x0E:
            b1 = b(base + off + 1)
            b2 = b(base + off + 2)
            out.append(((b2 >> 5), b1, b2 & 0x1F, off))
            off += 3
        else:
            off += 2
    return out


# ------------------------------------------------------------------------------- the route
# A leg = one area visit.  `page`/`alt` give the spawn (`EntrancePage`/`AltEntranceControl`), and
# `trig` is the *byte offset* of the trigger object in the area stream (`None` = level end).
class Leg(object):
    __slots__ = ("name", "ptr", "alt", "page", "trig", "corr", "tas_max", "frozen")

    def __init__(self, name, ptr, alt, page, trig, tas_max, corr=16, frozen=0):
        self.name, self.ptr, self.alt, self.page = name, ptr, alt, page
        self.trig, self.corr, self.tas_max, self.frozen = trig, corr, tas_max, frozen


# `tas_max` = max absolute x observed on that leg of the TAS (used only for the sanity check).
ROUTE = [
    Leg("1-1 (1)",            0x25, 0, 0,  18, 916,  frozen=CHANGE_AREA_TIMER),
    Leg("1-1 coin room",      0xC2, 1, 0,  16, 208,  frozen=CHANGE_AREA_TIMER),
    Leg("1-1 (2)",            0x25, 2, 10, 96, 3266),
    Leg("1-2 intro room",     0x29, 0, 0,   4, 160,  frozen=CHANGE_AREA_TIMER),
    Leg("1-2 underground",    0xC0, 0, 0, 148, 2944, frozen=CHANGE_AREA_TIMER),
    Leg("4-1",                0x22, 0, 0,  78, 3698),
    Leg("4-2 intro room",     0x29, 0, 0,   4, 160,  frozen=CHANGE_AREA_TIMER),
    Leg("4-2 underground",    0x41, 0, 0,  72, 1348, frozen=CHANGE_AREA_TIMER),
    Leg("warp zone room",     0x2F, 1, 0,  40, 958,  frozen=CHANGE_AREA_TIMER),
    Leg("8-1",                0x30, 0, 0, 142, 6115),
    Leg("8-2",                0x32, 0, 0, 116, 3449),
    Leg("8-3",                0x21, 0, 0,  98, 3554),
    Leg("8-4 (1)",            0x65, 0, 0,  72, 3457, frozen=CHANGE_AREA_TIMER),
    Leg("8-4 water section",  0x02, 2, 0,  None, 1088),
    Leg("8-4 (2)",            0x65, 2, 16, 106, 4805),
]


def leg_objects(leg):
    return decode_area(area_data_addr(leg.ptr))


def leg_s(leg):
    return leg.page * 256 + player_starting_x_pos()[leg.alt]


def leg_t(leg):
    if leg.trig is None:
        # water section: the exit is at the level's end, i.e. its last page (`ScrollLockObject`)
        objs = leg_objects(leg)
        return max(o.page for o in objs) * 256
    for o in leg_objects(leg):
        if o.off == leg.trig:
            return o.x - leg.corr
    raise SystemExit("leg %s: no object at offset %d" % (leg.name, leg.trig))


def leg_trigobj(leg):
    for o in leg_objects(leg):
        if o.off == leg.trig:
            return o
    return None


def leg_table():
    rows = []
    for leg in ROUTE:
        S, T = leg_s(leg), leg_t(leg)
        D = T - S
        rows.append((leg, S, T, D, (D * 256 + 639) // 640,
                     (D * 256 + 639) // 640 + leg.frozen))
    return rows


def main(argv):
    cmd = argv[1] if len(argv) > 1 else "legs"
    if cmd == "tables":
        def hexs(v):
            return "".join("%02x" % x for x in v)
        print("world_addr_offsets   ", hexs(world_addr_offsets()))
        print("area_addr_offsets    ", hexs(area_addr_offsets()))
        print("area_data_h_offsets  ", area_data_h_offsets())
        print("area_data_addr_low   ", hexs(area_data_addr_low()))
        print("area_data_addr_high  ", hexs(area_data_addr_high()))
        print("enemy_addr_h_offsets ", enemy_addr_h_offsets())
        print("player_starting_x_pos", hexs(player_starting_x_pos()))
        for idx in range(34):
            print("  idx %2d  data=$%04x  enemy=$%04x" % (
                idx, area_data_addr_low()[idx] | (area_data_addr_high()[idx] << 8),
                enemy_data_addr_low()[idx] | (enemy_data_addr_high()[idx] << 8)))
        for w in range(8):
            print("  world %d:" % (w + 1), " ".join(
                "%02x->%04x" % (find_area_pointer(w, a), area_data_addr(find_area_pointer(w, a)))
                for a in range(4)))
    elif cmd == "areas":
        for idx in range(34):
            addr = area_data_addr_low()[idx] | (area_data_addr_high()[idx] << 8)
            objs = decode_area(addr)
            print("== idx %2d  base $%04x  %d objects" % (idx, addr, len(objs)))
            for o in objs:
                print("   ", o)
    elif cmd == "route":
        for leg in ROUTE:
            print("== %-22s ptr %02x alt %d page %2d base $%04x  S=%d T=%d" % (
                leg.name, leg.ptr, leg.alt, leg.page, area_data_addr(leg.ptr),
                leg_s(leg), leg_t(leg)))
            o = leg_trigobj(leg)
            print("   trigger:", o)
            for r in row0e_overrides(leg.ptr):
                print("   row-$0e override: world %d -> area $%02x ($%04x) page %d" % (
                    r[0] + 1, r[1], area_data_addr(r[1]), r[2]))
    elif cmd == "legs":
        print("%-22s %-6s %5s %5s %5s %6s %6s  %s" % (
            "leg", "area", "S", "T", "dist", "bound", "+48", "TAS max x  ok"))
        tot = 0
        totf = 0
        bad = 0
        for leg, S, T, D, bnd, Dw in leg_table():
            ok = "ok" if leg.tas_max >= T else "FAIL"
            if leg.tas_max < T:
                bad += 1
            tot += bnd
            totf += Dw
            print("%-22s $%04x %5d %5d %5d %6d %6d  %8d  %s" % (
                leg.name, area_data_addr(leg.ptr), S, T, D, bnd, Dw,
                leg.tas_max, ok))
        print("%-22s %-6s %5s %5s %5s %6d %6d  %8s  %d bad" % (
            "TOTAL", "", "", "", "", tot, totf, "", bad))
        print("  bound (distance only)          = %d frames" % tot)
        print("  bound (distance + pipe timers) = %d frames" % totf)
        print("  no-input-independent check failures: %d/%d legs" % (bad, len(ROUTE)))
    elif cmd == "canon":
        sys.stdout.write("\n".join(canon_lines()) + "\n")
    elif cmd == "canon-lean":
        # the same lines `boundstool levelcanon` prints (decimal formatting), so `diff` is exact
        for p in range(128):
            print("P %d %d %d" % (p, area_type(p), area_data_addr(p)))
        bases = []
        for leg in ROUTE:
            base = area_data_addr(leg.ptr)
            if base not in bases:
                bases.append(base)
        for base in bases:
            for o in decode_area(base):
                print("O %d %d %d %d %d %d %d %d" % (base, o.off, o.page, o.col, o.row,
                                                     o.kind, o.idx, o.x))
        rows = leg_table()
        for leg, S, T, D, bnd, bndf in rows:
            print("L %d %d %d %d %d" % (S, T, D, bnd, bndf))
        print("BOUND %d %d" % (sum(r[4] for r in rows), sum(r[5] for r in rows)))
    elif cmd == "romcheck":
        romcheck()
    else:
        raise SystemExit("unknown command %r" % cmd)


def canon_lines():
    """Stable text form of the whole decoder output, for the Lean cross-check (gate G2)."""
    def hexs(v):
        return "".join("%02x" % x for x in v)
    L = []
    L.append("T world %s" % hexs(world_addr_offsets()))
    L.append("T area %s" % hexs(area_addr_offsets()))
    L.append("T adho %s" % hexs(area_data_h_offsets()))
    L.append("T adlo %s" % hexs(area_data_addr_low()))
    L.append("T adhi %s" % hexs(area_data_addr_high()))
    L.append("T eaho %s" % hexs(enemy_addr_h_offsets()))
    L.append("T elo %s" % hexs(enemy_data_addr_low()))
    L.append("T ehi %s" % hexs(enemy_data_addr_high()))
    L.append("T startx %s" % hexs(player_starting_x_pos()))
    for ptr in range(0x00, 0x80):
        L.append("P %02x %d %04x" % (ptr, area_type(ptr), area_data_addr(ptr)))
    for idx in range(34):
        base = area_data_addr_low()[idx] | (area_data_addr_high()[idx] << 8)
        objs = decode_area(base)
        for o in objs:
            L.append("O %d %d %d %d %d %d %d %d %d" % (
                idx, o.off, o.page, o.col, o.row, o.kind, o.idx, o.x, o.raw1))
        L.append("E %d %d %d" % (idx, len(objs), base))
    for leg in ROUTE:
        L.append("L %s %d %d %d" % (leg.name.replace(" ", "_"), leg_s(leg), leg_t(leg),
                                    leg_t(leg) - leg_s(leg)))
    return L


def romcheck():
    """Check the byte ranges that `NesMario/Bounds/Level.lean` embeds against the real ROM."""
    import re
    path = os.path.join(os.path.dirname(HERE), "NesMario", "Bounds", "Level.lean")
    src = open(path, encoding="utf-8").read()
    bad = 0
    n = 0
    for m in re.finditer(r"(?:⟨|\()\s*0x([0-9A-Fa-f]+),\s*\[([^\]]*)\]", src):
        addr = int(m.group(1), 16)
        vals = [int(t, 16) for t in re.findall(r"0x([0-9A-Fa-f]{1,2})", m.group(2))]
        n += len(vals)
        real = bs(addr, len(vals))
        if real != vals:
            bad += 1
            print("MISMATCH at $%04x: lean %s rom %s" % (
                addr, "".join("%02x" % v for v in vals[:16]),
                "".join("%02x" % v for v in real[:16])))
    print("Level.lean ROM chunks: %d bytes checked, %d mismatching chunks" % (n, bad))
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv) or 0)
