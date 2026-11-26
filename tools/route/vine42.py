"""Does World 4-2 contain a vine, and what would climbing one cost?

This tool answers the "claim B" half of the 4-2 lower bound: the route that is
allowed to use a vine climb (`GES 1`, `Vine_AutoClimb`).

Part 1 -- the ROM data.  `bounds_level.decode_area` already implements
`DecodeAreaData` ($9595) faithfully, so we only add the vine-specific reading:

  * a **vine block** is the small object with `b1 & 0x70 == 0` and
    `b1 & 0x0f == 5` (`BrickWithItem`, table $9693 index 22+5 = 27,
    comment "brick, vine" at $969d).  `BrickWithItem` ($9b19) turns it into
    metatile `BrickQBlockMetatiles[5 + (AreaType == 1 ? 0 : 5)]` ($bde8),
    i.e. `$56` in the ground tile set and `$5b` in every other tile set.
    `BumpBlock` -> `BumpedBlockChk` -> `BlockCode` ($bdbd) maps both to
    `VineBlock` ($bddf), which calls `Setup_Vine` ($b91e).
  * a **standing vine** is `Enemy_ID $2f` (`VineObjectHandler` $b94b) and is only
    ever created by `Setup_Vine`, never by enemy data.

Part 2 -- the cost model.  See notes/75-vine-scope.md for the derivation; the
constants are from `.cache/smb.asm`:

  * `ProcClimb` ($b450): on the vine with UP held, `Climb_Y_SpeedData[1] = $ff`
    (-1) and `Climb_Y_MForceData[1] = $20`; with DOWN held `$01` / `$ff`;
    with neither, speed 0.  `ClimbingSub` ($b3cf) adds the move-force into the
    subpixel byte and adds the (16-bit) position+subpixel sum, so one frame is
    `speed + mforce/256` px:
    * up:   -1 + 32/256  = -7/8 px/frame   (measured: 47 px in 54 frames)
    * down: +1 + 255/256 = +511/256 px/frame
  * `VineObjectHandler` ($b94b) grows the vine 1 px per 2 frames (`FrameCounter`
    bit 1 test, `lsr A; lsr A; bcc`), `VineHeightData = $30,$60` (48, 96 px), and
    `WrCMTile` ($b999) only writes the climbable metatile `$26` once
    `VineHeight >= $20` (32 px) -- i.e. 64 frames after the bump.
  * `VineCollision` ($de7a) enters `GES 1` only from metatile `$26` with
    `Player_Y_Position < $20`; `Vine_AutoClimb` ($b1c7) then climbs with
    `JoypadOverride = UP` until `Player_Y_HighPos == 0` and
    `Player_Y_Position < $e4`, then sets `AltEntranceControl = 2` and changes
    area.  While on a vine the player's x is frozen (`PutPlayerOnVine` $de88
    sets `Player_X_Speed = 0`, `Player_X_MoveForce = 0`); the only x movement is
    `ClimbXPosAdder` snapping the player onto the vine column, plus the
    `ClimbSlideTimer` nudge (`ClimbAdderLow/High`), which sums to at most
    +14 px per 24 frames while a direction is held.

Usage:
  python tools/route/vine42.py --world 3               # scan every 4-2 stream
  python tools/route/vine42.py --warp                  # bump -> control cost vs the TAS
  python tools/route/vine42.py --ptr 0x41 --dump       # full underground decode
  python tools/route/vine42.py --all                   # every area of every world
  python tools/route/vine42.py --cost 96 --entry-row 3 # cost model sanity check
"""

from __future__ import annotations

import argparse
import os
import sys

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(_HERE))

import bounds_level as BL  # noqa: E402

# ---------------------------------------------------------------------------
# ROM facts (see docstring for the addresses)
# ---------------------------------------------------------------------------

VINE_SMALL_ID = 5                    # BrickWithItem type 5 = "brick, vine"
VINE_METATILE_GROUND = 0x56          # BrickQBlockMetatiles[0 + 5]
VINE_METATILE_OTHER = 0x5B           # BrickQBlockMetatiles[5 + 5]
VINE_METATILE_CLIMB = 0x26           # WrCMTile $b999
VINE_ENEMY_ID = 0x2F                 # Setup_Vine $b91e -> VineObjectHandler $b94b
VINE_OFS_ZERO = 0x0020               # VineCollision $de7a: y < $20 required for GES 1
VINE_HIGH_END = 0xE4                 # Vine_AutoClimb $b1c7: stop when y < $e4

GROWTH_FRAMES_PER_PX = 2             # VineObjectHandler: 1 px on 2 of every 4 frames
VINE_HEIGHTS = (0x30, 0x60)          # VineHeightData $b949
TRANSITION_FRAMES = 58               # GES 1 -> area reloaded (measured 7127 -> 7185)

CLIMB_UP_SUBPX = 224                 # -1 + $20/256 px/frame = 7/8 px
CLIMB_DOWN_SUBPX = 511               # +1 + $ff/256 px/frame
SLIDE_ADDERS = ((0x0E, 0x00), (0x04, 0x00), (0xFC, 0xFF), (0xF2, 0xFF))


def vine_metatile(atype: int) -> int:
    """Metatile `BrickWithItem(5)` writes, by `AreaType` ($bde8)."""
    return VINE_METATILE_GROUND if atype == 1 else VINE_METATILE_OTHER


def scan_area(ptr: int):
    """Return (objects, vine_bricks, header_bytes) for the area stream `ptr`."""
    base = BL.area_data_addr(ptr)
    objs = BL.decode_area(base)
    vines = [o for o in objs if o.kind == 0 and o.idx == VINE_SMALL_ID]
    return objs, vines, (BL.b(base), BL.b(base + 1))


def world_window(world0: int):
    """The world's slice of `AreaAddrOffsets` ($9cbc), indexed by `AreaNumber` $0760."""
    wao = BL.world_addr_offsets()
    aao = BL.area_addr_offsets()
    lo = wao[world0]
    hi = wao[world0 + 1] if world0 + 1 < len(wao) else len(aao)
    return aao[lo:hi]


def scan_world(world0: int):
    """Return (area_number, ptr, objects, vine_bricks, header) for the world's slots."""
    out = []
    for area, ptr in enumerate(world_window(world0)):
        try:
            objs, vines, hdr = scan_area(ptr)
        except Exception:
            continue
        out.append((area, ptr, objs, vines, hdr))
    return out


def scan_all_pointers(lo=0x00, hi=0x7F):
    """Every pointer value the ROM could put in `AreaAddrOffsets`, vine hits only."""
    reachable = set(BL.area_addr_offsets())
    hits = []
    for ptr in range(lo, hi + 1):
        try:
            objs, vines, hdr = scan_area(ptr)
        except Exception:
            continue
        if not objs:
            continue
        for v in vines:
            hits.append((ptr, ptr in reachable, BL.area_type(ptr),
                         BL.area_data_addr(ptr), hdr, v))
    return hits


# ---------------------------------------------------------------------------
# Cost model
# ---------------------------------------------------------------------------


def climb_up_frames(dy_px: int) -> int:
    """Frames to climb `dy_px` upward at 224 subpixels/frame (exact ceiling)."""
    if dy_px <= 0:
        return 0
    return -(-dy_px * 256 // CLIMB_UP_SUBPX)


def climb_down_frames(dy_px: int) -> int:
    """Frames to climb `dy_px` downward at 511 subpixels/frame (exact ceiling)."""
    if dy_px <= 0:
        return 0
    return -(-dy_px * 256 // CLIMB_DOWN_SUBPX)


def vine_warp_cost(gate: int = 0x60, top_y: int = 0x30, trigger_y: int = 227,
                   grow_px: int = 0x20) -> dict:
    """Cost of the whole move: bump -> vine usable -> climb to the GES 1 trigger.

    `top_y` is the player's y when the climb starts (standing on the bumped brick,
    y = $30 = the brick's cell top); `trigger_y` = $e3 is the first value `< $e4`
    after `Player_Y_HighPos` wraps (Vine_AutoClimb $b1c7).  The climb is
    `top_y + (256 - trigger_y - 1)` px = 77 px for the 4-2 brick.

    `gate` is the `VineHeight` value `VineEntr` ($b0ac) demands at the area reload;
    the vine grows at 1 px per `GROWTH_FRAMES_PER_PX` frames and the climb cannot
    finish before `grow(grow_px) + climb(dy)`, so the move costs
    `max(grow(gate), grow($20) + climb(dy)) + transition`.
    """
    dy = top_y + (256 - trigger_y - 1)
    g = grow_frames(gate)
    climb_path = grow_frames(grow_px) + climb_up_frames(dy)
    return {
        "bump": 1,
        "grow": g,
        "climb": climb_up_frames(dy),
        "climb_dy": dy,
        "climb_path": climb_path,
        "transition": TRANSITION_FRAMES,
        "total": 1 + max(g, climb_path) + TRANSITION_FRAMES,
    }


def gate_probe(args):
    """Force `VineHeight = $60` across the vine arrival and see if control returns.

    The vine -> warp-zone transition runs `PlayerEntrance` in `Entrance_2` mode,
    which only places the player off the vine when `VineHeight == $60` ($b0ac);
    otherwise it re-runs `Entrance_2` every frame (`VineEntr` -> `EntrMode2`).
    """
    sys.path.insert(0, os.path.join(_HERE, ".."))
    from replay import boot          # noqa: E402
    from fm2 import parse_fm2        # noqa: E402

    fr = parse_fm2(args.movie or os.path.join(os.path.dirname(_HERE), "..",
                                             "happylee_4m54_032_official.fm2"))
    f0, f1 = (int(v) for v in args.gate_probe.split(":"))
    nes = boot()
    for i, (_, mask) in enumerate(fr):
        nes.controller = mask
        if f0 <= i + 1 <= f1:
            nes[0x0398] = 2                       # VineFlagOffset: as at the bump
            nes[0x0399] = 0x60                    # VineHeight: the VineEntr gate
        nes.step()
        if i + 1 >= f0 and ((i + 1) % 5 == 0 or i + 1 in (f0, f1)):
            print("f%d GES=%d AP=%02x alt=%d x24=%d y=%d xspd=%d VH=%d state=%d"
                  % (i + 1, nes[RAM["GES"]], nes[0x0750], nes[0x0752], _x24(nes),
                     nes[RAM["Player_Y_Position"]], nes[RAM["Player_X_Speed"]],
                     nes[0x0399], nes[RAM["Player_State"]]))
        if i + 1 > f1 + 160:
            break
    return 0


def climb_cost(dy_px: int) -> int:
    """`climb_cost : dy -> frames`; pure vertical travel cost on a vine."""
    return climb_up_frames(dy_px) if dy_px >= 0 else climb_up_frames(-dy_px)


def grow_frames(height_px: int) -> int:
    """Frames after the bump before the vine is `height_px` tall."""
    return height_px * GROWTH_FRAMES_PER_PX


def usable_frames(height_px: int = VINE_HEIGHTS[0]) -> int:
    """Frames before the vine is climbable at all (`WrCMTile`: height >= $20)."""
    return grow_frames(VINE_OFS_ZERO)


def bump_and_climb_cost(dy_px: int, height_px: int = VINE_HEIGHTS[0],
                        wait_full: bool = True) -> dict:
    """Total frames for "bump the brick, wait, climb `dy_px`".

    `wait_full` waits for the whole `VineHeightData` growth (what the TAS would
    have to do if it needs the full height); otherwise only until the vine is
    climbable (`$20` px).
    """
    wait = grow_frames(height_px) if wait_full else usable_frames()
    return {
        "bump": 1,
        "wait": wait,
        "climb": climb_cost(dy_px),
        "total": 1 + wait + climb_cost(dy_px),
    }


# ---------------------------------------------------------------------------
# Live-RAM probe (cynes)
# ---------------------------------------------------------------------------

# RAM vocabulary (decompiled.html equates, all verified against `.cache/smb.asm`)
RAM = {
    "GES": 0x000E,
    "AreaPointer": 0x0750,
    "EntrancePage": 0x0751,
    "AltEntrance": 0x0752,
    "HalfwayPage": 0x075B,
    "LevelNumber": 0x075C,
    "WorldNumber": 0x075F,
    "AreaNumber": 0x0760,
    "AreaType": 0x074E,
    "OperMode": 0x0770,
    "Task": 0x0772,
    "ChangeAreaTimer": 0x06DE,
    "WarpZoneControl": 0x06D6,
    "Player_State": 0x001D,
    "Player_Y_HighPos": 0x00B5,
    "Player_Y_Position": 0x00CE,
    "Player_X_Speed": 0x0057,
    "ScreenLeft_PageLoc": 0x071A,
    "VineFlagOffset": 0x0398,
    "VineHeight": 0x0399,
    "ClimbSlideTimer": 0x0789,
    "VineObj_Page": 0x0073,      # Enemy_PageLoc+5  (slot 5)
    "VineObj_X": 0x008C,         # Enemy_X_Position+5
    "VineObj_Y": 0x00D4,         # Enemy_Y_Position+5
    "VineObj_Flag": 0x0014,      # Enemy_Flag+5
}

COLUMNS = ["AreaPointer", "EntrancePage", "AltEntrance", "HalfwayPage", "LevelNumber",
           "AreaNumber", "AreaType", "GES", "Task", "Player_State", "Player_Y_HighPos",
           "Player_Y_Position", "VineHeight", "VineObj_Flag", "VineObj_Page", "VineObj_X",
           "VineObj_Y", "ChangeAreaTimer"]


def _x24(nes):
    return (nes[0x006D] << 8) | nes[0x0086]


def _s8(v):
    return v - 256 if v > 127 else v


def _snap(nes):
    return tuple(nes[RAM[c]] for c in COLUMNS)


def _block_buffer(nes, base=0x0500, nrow=13, ncol=16):
    """One block-buffer page as [row][col].

    `GetBlockBufferAddr` ($9be1) takes a byte offset `A` whose high nibble selects the
    page buffer (`BlockBufferAddr` $9bdd = $0500/$06d0) and whose low nibble is the column;
    the row is added into the base low byte by the caller, and `WrCMTile` (:6190) then
    indexes `($06),y` with `y = $02 < $d0`.  So the byte index is row*16 + col.
    """
    return [[nes[base + r * 16 + c] for c in range(ncol)] for r in range(nrow)]


def _show_buffer(nes, name="", addr=None):
    """Print both playfield pages (B1 $0500, B2 $06d0) and list 0x26/0x5b cells."""
    for base, tag in ((0x0500, "B1 $0500"), (0x06d0, "B2 $06d0")):
        g = _block_buffer(nes, base)
        print("  %s %s %s" % (name, tag, "(rows 0-12 top-down, cols 0-15 = page)"))
        print("      " + "".join("%4d" % c for c in range(16)))
        for r in range(13):
            print("  r%2d " % r + "".join("%4x" % g[r][c] for c in range(16)))
        hits = [(r, c, g[r][c]) for r in range(13) for c in range(16) if g[r][c] in (0x26, 0x5B)]
        print("  %s %s metatiles 0x26/0x5b (row,col,val):" % (name, tag),
              [(r, c, "0x%02x" % v) for r, c, v in hits])


def _run(nes, base, pads):
    """Load `base`, feed `pads`; log (x24, y, state, VineHeight, VineFlagOffset, GES, AreaPointer)."""
    nes.load(bytearray(base))
    log = []
    for pad in pads:
        nes.controller = pad
        nes.step()
        log.append((_x24(nes), nes[RAM["Player_Y_Position"]], nes[RAM["Player_State"]],
                    nes[RAM["VineHeight"]], nes[RAM["VineFlagOffset"]],
                    nes[RAM["GES"]], nes[RAM["AreaPointer"]]))
    return log


def search(args):
    """Branch at movie frame `args.search`; try jump timings; report vine bumps."""
    sys.path.insert(0, os.path.join(_HERE, ".."))
    from replay import boot          # noqa: E402
    from fm2 import parse_fm2        # noqa: E402

    movie = args.movie or os.path.join(os.path.dirname(_HERE), "..",
                                       "happylee_4m54_032_official.fm2")
    fr = parse_fm2(movie)
    nes = boot()
    f0 = args.search
    for i, (_, m) in enumerate(fr):
        if i >= f0:
            break
        nes.controller = m
        nes.step()
    base = nes.save()
    print("branch frame %d: x24=%d y=%d state=%d vine=%d/%d GES=%d" %
          (f0, _x24(nes), nes[RAM["Player_Y_Position"]], nes[RAM["Player_State"]],
           nes[RAM["VineFlagOffset"]], nes[RAM["VineHeight"]], nes[RAM["GES"]]))

    holds = list(range(0, args.max_hold + 1, args.hold_step))
    bumps = []
    for k in holds:
        pads = [(0x81 if j < k else 0x01) for j in range(args.horizon)]
        log = _run(nes, base, pads)
        hit = [j for j, l in enumerate(log) if l[3] >= VINE_OFS_ZERO]
        miny = min(l[1] for l in log)
        last = log[-1]
        print("  Ahold=%-3d miny=%-3d vine@%s  end x24=%d y=%d state=%d vine=%d GES=%d" %
              (k, miny, (hit[0] + f0 + 1) if hit else None, last[0], last[1], last[2],
               last[3], last[5]))
        if hit:
            bumps.append((hit[0] + f0 + 1, k))
    if bumps:
        print("bumps: earliest frame %d with A-hold %d" % min(bumps))
    else:
        print("no bump: no A-hold length in this family reaches the vine block")
    return 0


def _sweep_one(nes, base, pads):
    """Run `pads` from `base`; return (min head y, first climbable-vine frame, GES 1, #0x26).

    A frame counts only once `VineHeight >= $20` (WrCMTile's gate), so the phantom vines
    `ChkOverR` plants on area entry (`VineHeight` 1..24, never $26 anywhere) do not count.
    """
    nes.load(bytearray(base))
    miny, hit, ges = 255, None, False
    for j, pad in enumerate(pads):
        nes.controller = pad
        nes.step()
        y = nes[RAM["Player_Y_Position"]]
        if y < miny:
            miny = y
        if hit is None and nes[0x0399] >= VINE_OFS_ZERO:
            hit = j
        if nes[RAM["GES"]] == 1:
            ges = True
    cells = sum(1 for b in (0x0500, 0x05D0) for i in range(208) if nes[b + i] == 0x26)
    return miny, hit, ges, cells


# Pad programs tried from every saved state: (hold-right frames, A frames, tail pad, tail len)
SWEEP_PROGS = [
    (k, 0, 0x81, 0x01, 48) for k in (0, 2, 4, 6, 8, 10, 12, 14)
] + [
    (k, a, 0x81, 0x01, 48) for k in (0, 2, 4, 6) for a in (2, 4, 8, 12, 16, 20)
]


def sweep(args):
    """Save a state on each frame of a window, then try to bump the vine block."""
    sys.path.insert(0, os.path.join(_HERE, ".."))
    from replay import boot          # noqa: E402
    from fm2 import parse_fm2        # noqa: E402

    movie = args.movie or os.path.join(os.path.dirname(_HERE), "..",
                                       "happylee_4m54_032_official.fm2")
    fr = parse_fm2(movie)
    nes = boot()
    lo, hi = (int(v) for v in args.sweep.split(":"))
    states = {}
    for i, (_, mask) in enumerate(fr):
        nes.controller = mask
        nes.step()
        if lo <= i <= hi:
            states[i] = nes.save()
        if i >= hi:
            break
    print("saved %d states %d..%d; x24=%d y=%d ScreenLeft=%d CurrentPage=%d"
          % (len(states), lo, hi, _x24(nes), nes[RAM["Player_Y_Position"]],
             nes[RAM["ScreenLeft_PageLoc"]], nes[0x0725]))
    hits = []
    for f in sorted(states):
        for (k, a, pa, pt, n) in SWEEP_PROGS:
            pads = ([0x01] * k) + ([pa] * a) + ([pt] * n)
            miny, hit, ges, cells = _sweep_one(nes, states[f], pads)
            if hit is not None or cells:
                hits.append((f, k, a, miny, (hit or 0) + f + 1, ges, cells))
                print("  HIT branch=%d lead=%d Ahold=%d miny=%d vine@%d GES1=%s cells26=%d"
                      % (f, k, a, miny, (hit or 0) + f + 1, ges, cells))
    print("hits: %d" % len(hits))
    return 0


REACH_PROGS = []
# (pad1, len1) walk, (pad2, len2) jump, (pad3, len3) tail -- lengths in frames.
for _p1, _n1 in ((0x02, 4), (0x02, 8), (0x02, 12), (0x02, 16), (0x02, 20),
                 (0x02, 24), (0x02, 28), (0x02, 34), (0x00, 0)):
    for _p2, _n2 in ((0x82, 16), (0x82, 24), (0x82, 32), (0x80, 24)):
        for _p3 in (0x02, 0x00):
            REACH_PROGS.append(((_p1, _n1), (_p2, _n2), (_p3, 40)))


def _reach_one(nes, base, pads, xlo=1024, xhi=1040):
    """Run pads; return (min y in vine column, saw state 3, saw GES 1, saw a 0x26 tile)."""
    nes.load(bytearray(base))
    miny, st, ges, climb, cells = 255, None, False, False, 0
    for pad in pads:
        nes.controller = pad
        nes.step()
        if xlo <= _x24(nes) <= xhi:
            y = nes[RAM["Player_Y_Position"]]
            if y < miny:
                miny, st = y, nes[RAM["Player_State"]]
        if nes[RAM["Player_State"]] == 3:
            climb = True
        if nes[RAM["GES"]] == 1:
            ges = True
        c = sum(1 for i in range(208) if nes[0x0500 + i] == 0x26)
        cells = max(cells, c)
    return miny, st, ges, climb, cells


def reach(args):
    """Branch on frames lo..hi; try jump programs; best (min y) inside the vine column."""
    sys.path.insert(0, os.path.join(_HERE, ".."))
    from replay import boot          # noqa: E402
    from fm2 import parse_fm2        # noqa: E402

    movie = args.movie or os.path.join(os.path.dirname(_HERE), "..",
                                       "happylee_4m54_032_official.fm2")
    fr = parse_fm2(movie)
    nes = boot()
    lo, hi = (int(v) for v in args.reach.split(":"))
    step = args.step
    states = {}
    for i, (_, mask) in enumerate(fr):
        nes.controller = mask
        nes.step()
        if lo <= i <= hi and (i - lo) % step == 0:
            states[i] = nes.save()
        if i >= hi:
            break
    print("branch frames %d..%d step %d (%d states); frame %d: x24=%d y=%d state=%d"
          % (lo, hi, step, len(states), hi, _x24(nes), nes[RAM["Player_Y_Position"]],
             nes[RAM["Player_State"]]))
    best = {}
    for f in sorted(states):
        w = None
        for prog in REACH_PROGS:
            pads = []
            for pad, n in prog:
                pads += [pad] * n
            miny, st, ges, climb, cells = _reach_one(nes, states[f], pads)
            if ges or climb:
                print("  !! vine contact: branch=%d prog=%s GES1=%s state3=%s miny=%d"
                      % (f, prog, ges, climb, miny))
                if ges:
                    return 0
            cand = (miny,) + prog + (st, cells)
            if w is None or cand < w:
                w = cand
        best[f] = w
        print("  branch %5d  min y in column = %3d (state %s)  prog=%s cells26=%d"
              % (f, w[0], w[-2], w[1:-2], w[-1]))
    if best:
        f, w = min(best.items(), key=lambda kv: kv[1][0])
        print("BEST: frame %d, y=%d inside the vine column (need y<=63 for the vine tile)"
              % (f, w[0]))
    return 0


def _branch(nes, fr, f, prelude=""):
    """Replay the movie to frame `f`, then apply an optional `pad:n` prelude."""
    for i, (_, m) in enumerate(fr):
        if i >= f:
            break
        nes.controller = m
        nes.step()
    for chunk in (prelude or "").split(","):
        if not chunk.strip():
            continue
        pad_s, _, n_s = chunk.partition(":")
        pad, n = int(pad_s, 16), int(n_s or 1)
        for _ in range(n):
            nes.controller = pad
            nes.step()


def vinerun(args):
    """Run left n frames, then jump left m frames; look for a vine grab at the vine column.

    Branch frame must be grounded and right of the vine (default: 7067, x24=1094).
    Success = Player_State 3 (grab) or GES 1 (auto-climb) at any frame.
    """
    sys.path.insert(0, os.path.join(_HERE, ".."))
    from replay import boot          # noqa: E402
    from fm2 import parse_fm2        # noqa: E402

    movie = args.movie or os.path.join(os.path.dirname(_HERE), "..",
                                       "happylee_4m54_032_official.fm2")
    fr = parse_fm2(movie)
    nes = boot()
    f = args.vinerun or args.search
    _branch(nes, fr, f, args.prelude)
    print("branch frame %d: x24=%d y=%d state=%d" %
          (f, _x24(nes), nes[RAM["Player_Y_Position"]], nes[RAM["Player_State"]]))
    base = nes.save()
    hits, best = [], None
    for n in range(0, 34, 2):
        for m in range(6, 34, 2):
            nes.load(bytearray(base))
            pads = ([0x02] * n) + ([0x82] * m) + ([0x02] * 40)
            miny, st, climb, ges = 255, None, False, False
            for j, pad in enumerate(pads):
                nes.controller = pad
                nes.step()
                x, y = _x24(nes), nes[RAM["Player_Y_Position"]]
                if 1024 <= x <= 1040:
                    if y < miny:
                        miny, st = y, nes[RAM["Player_State"]]
                if nes[RAM["Player_State"]] == 3:
                    climb = True
                if nes[RAM["GES"]] == 1:
                    ges = True
                    break
            if climb or ges:
                hits.append((n, m, miny, st, climb, ges))
                print("  HIT run=%d jump=%d miny=%d state=%s climb=%s GES1=%s"
                      % (n, m, miny, st, climb, ges))
            cand = (miny, n, m, st)
            if best is None or cand < best:
                best = cand
    print("best: min y in column = %d (run %d, jump %d, state %s)" % (best[0], best[1], best[2], best[3]))
    print("hits: %d" % len(hits))
    return 0


def jumpenv(args):
    """Measure the jump envelope: max rise and the airborne window above a height.

    Branches on the (grounded) frame `--jumpenv F` and holds A for k frames, then nothing.
    Prints, per k: peak y and the number of frames spent at or above each height band.
    """
    sys.path.insert(0, os.path.join(_HERE, ".."))
    from replay import boot          # noqa: E402
    from fm2 import parse_fm2        # noqa: E402

    movie = args.movie or os.path.join(os.path.dirname(_HERE), "..",
                                       "happylee_4m54_032_official.fm2")
    fr = parse_fm2(movie)
    nes = boot()
    f = args.jumpenv or args.search
    _branch(nes, fr, f, args.prelude)
    y0 = nes[RAM["Player_Y_Position"]]
    x0 = _x24(nes)
    base = nes.save()
    print("grounded frame %d: x24=%d y=%d state=%d" %
          (f, x0, y0, nes[RAM["Player_State"]]))
    best = None
    jp, tail = getattr(args, "jp", 0x80), getattr(args, "tail", 0x00)
    for k in range(1, 45):
        nes.load(bytearray(base))
        prof = []
        airborne = False
        for j in range(70):
            nes.controller = jp if j < k else tail
            nes.step()
            y = nes[RAM["Player_Y_Position"]]
            prof.append((_x24(nes), y))
            if y < y0 - 8:
                airborne = True
            elif airborne and nes[RAM["Player_State"]] == 0:
                break            # landed: stop the first jump here, no second jump
        peak = min(p[1] for p in prof)
        rise = y0 - peak
        if best is None or rise > best[1]:
            best = (k, rise, prof)
        if k % 4 == 0:
            print("  Ahold=%-2d peak y=%-3d rise=%-3d" % (k, peak, rise))
    k, rise, prof = best
    print("MAX RISE %d px (Ahold %d, from y=%d)" % (rise, k, y0))
    for thresh in (16, 32, 47, 63, 79, 95):
        win = [i for i, p in enumerate(prof) if p[1] <= y0 - (y0 - thresh) and p[1] <= thresh]
        if thresh >= y0:
            win = []
        if win:
            dxs = [prof[i][0] - x0 for i in win]
            print("  y<=%3d : frames %s (window %d f) dx %d..%d"
                  % (thresh, win[:6], len(win), min(dxs), max(dxs)))
        else:
            print("  y<=%3d : not reached" % thresh)
    return 0


def script(args):
    """Branch at `--search F`, then play a pad script: `--script "81:12,0:60"`."""
    sys.path.insert(0, os.path.join(_HERE, ".."))
    from replay import boot          # noqa: E402
    from fm2 import parse_fm2        # noqa: E402

    movie = args.movie or os.path.join(os.path.dirname(_HERE), "..",
                                       "happylee_4m54_032_official.fm2")
    fr = parse_fm2(movie)
    nes = boot()
    f0 = args.search
    for i, (_, m) in enumerate(fr):
        if i >= f0:
            break
        nes.controller = m
        nes.step()
    print("branch frame %d: x24=%d y=%d state=%d GES=%d vine=%d/%d pad=%02x" %
          (f0, _x24(nes), nes[RAM["Player_Y_Position"]], nes[RAM["Player_State"]],
           nes[RAM["GES"]], nes[RAM["VineFlagOffset"]], nes[RAM["VineHeight"]],
           nes[RAM.get("SavedJoypadBits",0x03)]))
    f = f0
    miny_col, miny_at, state3, ges1, maxup = 255, None, False, False, 0
    pokes = {}
    for spec in (args.poke_ram or "").split(","):
        if spec.strip():
            k, _, v = spec.partition("=")
            pokes[int(k, 0)] = int(v, 0)
    for chunk in args.script.split(","):
        if not chunk.strip():
            continue
        pad_s, _, n_s = chunk.partition(":")
        pad = int(pad_s, 16)
        n = int(n_s or 1)
        for _ in range(n):
            nes.controller = pad
            nes.step()
            f += 1
            if pokes and args.poke_at == f:
                for a, v in pokes.items():
                    nes[a] = v
                print("  ** poke %s at frame %d\n" %
                      ({"0x%x" % k: "0x%x" % v for k, v in pokes.items()}, f))
            if 1024 <= _x24(nes) <= 1040:
                if nes[RAM["Player_Y_Position"]] < miny_col:
                    miny_col, miny_at = nes[RAM["Player_Y_Position"]], f
            if nes[RAM["Player_State"]] == 3:
                state3 = True
            if nes[RAM["GES"]] == 1:
                ges1 = True
            print("  %5d pad=%02x x24=%-5d pg=%d pos=%-3d y=%-3d yhp=%d yspd=%-4d state=%d "
                  "GES=%d vine=%d/%d AP=%02x alt=%d\n" %
                  (f, pad, _x24(nes), nes[0x006D],
                   nes[0x0086], nes[RAM["Player_Y_Position"]],
                   nes[RAM["Player_Y_HighPos"]], _s8(nes[0x009F]),
                   nes[RAM["Player_State"]], nes[RAM["GES"]],
                   nes[RAM["VineFlagOffset"]], nes[RAM["VineHeight"]],
                   nes[RAM["AreaPointer"]], nes[RAM["AltEntrance"]]), end="")
            if nes[RAM["GES"]] == 1:
                print("  ** GES=1 (vine autoclimb) at frame %d, y=%d\n"
                      % (f, nes[RAM["Player_Y_Position"]]))
            if args.dump_buffer:
                for spec in str(args.dump_buffer).replace(" ", "").split(","):
                    if spec and f == int(spec):
                        print(" == frame %d  x24=%d  page=%d  VineHeight=%d" %
                              (f, _x24(nes), nes[0x006D], nes[RAM["VineHeight"]]))
                        _show_buffer(nes)
            if _x24(nes) == 1348:
                print("  ** x24=1348 at frame %d" % f)
                break
    print("SUMMARY min y in vine column = %d (frame %s), state3=%s GES1=%s"
          % (miny_col, miny_at, state3, ges1))

    if args.resume:
        print("== resuming movie pads at %d (area-load frames first)" % args.resume)
        i = args.resume
        horizon = args.resume_horizon
        while i < min(len(fr), args.resume + horizon):
            nes.controller = fr[i][1]
            nes.step()
            f += 1
            i += 1
            if (f - (args.resume + f0)) % 10 == 0 or f < args.resume + f0 + 40:
                print("  %5d pad=%02x x24=%-5d y=%-3d yhp=%d state=%d GES=%d AP=%02x alt=%d "
                      "W=%d L=%d A=%d\n" %
                      (f, fr[i - 1][1], _x24(nes), nes[RAM["Player_Y_Position"]],
                       nes[RAM["Player_Y_HighPos"]], nes[RAM["Player_State"]],
                       nes[RAM["GES"]], nes[RAM["AreaPointer"]],
                       nes[RAM["AltEntrance"]], nes[RAM["WorldNumber"]],
                       nes[RAM["LevelNumber"]], nes[RAM["AreaNumber"]]), end="")
            if nes[RAM["WorldNumber"]] == 7 and nes[RAM["LevelNumber"]] == 0:
                print("  ** 8-1 reached at frame %d (movie pad index %d)" % (f, i))
                break
    return 0


def probe(args):
    """Replay the movie and log RAM transitions; optionally poke at one frame."""
    sys.path.insert(0, os.path.join(_HERE, ".."))
    from replay import boot          # noqa: E402
    from fm2 import parse_fm2        # noqa: E402

    movie = args.movie or os.path.join(os.path.dirname(_HERE), "..",
                                       "happylee_4m54_032_official.fm2")
    fr = parse_fm2(movie)
    nes = boot()

    _dumplist = set()
    if args.dump_buffer:
        _dumplist = {int(v) for v in str(args.dump_buffer).replace(" ", "").split(",") if v}

    pads_from, pad_sched = None, None
    if args.pads_from:
        fs, spec = args.pads_from.split(":")
        pads_from = int(fs)
        pad_sched = []
        for item in spec.split(","):
            if "x" in item:
                v, n = item.split("x")
                pad_sched.extend([int(v, 16)] * int(n))
            else:
                pad_sched.append(int(item, 16))

    pokes = {}
    for spec in (args.poke_ram or "").split(","):
        if not spec:
            continue
        k, v = spec.split("=")
        pokes[int(k, 0)] = int(v, 0)

    print("movie %s  frames=%d  window %d..%d  pokes=%s frame=%s" %
          (os.path.basename(movie), len(fr), args.f0, args.f1,
           {hex(k): hex(v) for k, v in pokes.items()}, args.poke_frame))
    hdr = "frame   x24 " + " ".join("%s" % c for c in COLUMNS)
    prev = None
    xprev = None
    for i, (_, mask) in enumerate(fr):
        if pads_from is not None and i >= pads_from:
            j = i - pads_from
            mask = pad_sched[min(j, len(pad_sched) - 1)]
        nes.controller = mask
        if args.poke_frame is not None and i == args.poke_frame:
            for a, v in pokes.items():
                nes[a] = v
            print("  ** poked %s at frame %d" %
                  ({"0x%x" % k: "0x%x" % v for k, v in pokes.items()}, i))
        nes.step()
        if i < args.f0 or i > args.f1:
            if i > args.f1 and args.stop_after_change and prev is not None:
                break
            continue
        snap = _snap(nes)
        x = _x24(nes)
        if args.dump_buffer and i in _dumplist:
            print("== frame %d  x24=%d  page=%d  ScreenLeft=%d.%d  ScreenRight=%d.%d" %
                  (i, x, nes[0x006D], nes[RAM["ScreenLeft_PageLoc"]], nes[0x071C],
                   nes[0x071E], nes[0x071F]))
            _show_buffer(nes)
        if snap != prev or x != xprev or args.every:
            if prev is None or args.every or args.verbose:
                print(hdr)
            print("%5d %5d " % (i, x) + " ".join("%d" % v for v in snap))
            prev, xprev = snap, x
    return 0


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def _dump(objs):
    for o in objs:
        print("  off=%3d page=%2d col=%2d row=%2d kind=%d idx=%2d %-22s x=%5d raw=%02x %02x"
              % (o.off, o.page, o.col, o.row, o.kind, o.idx, o.name, o.x, o.raw0, o.raw1))


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--rom", default="super-mario.nes")
    ap.add_argument("--world", type=int, default=3,
                    help="0-based world index (3 = World 4)")
    ap.add_argument("--ptr", type=lambda s: int(s, 0), default=None)
    ap.add_argument("--dump", action="store_true")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--cost", type=int, default=None, help="dy in px for the cost model")
    ap.add_argument("--warp", action="store_true",
                    help="full bump -> control cost, compared with the TAS's 184 frames")
    ap.add_argument("--gate-probe", default=None,
                    help="F0:F1 -- force VineHeight=$60 there, watch whether control returns")
    ap.add_argument("--probe", action="store_true", help="replay the movie and log RAM")
    ap.add_argument("--movie", default=None)
    ap.add_argument("--f0", type=int, default=0)
    ap.add_argument("--f1", type=int, default=10 ** 9)
    ap.add_argument("--poke-frame", type=int, default=None)
    ap.add_argument("--poke-at", type=int, default=None,
                    help="poke inside --script at this absolute movie frame")
    ap.add_argument("--resume", type=int, default=None,
                    help="after the script, continue with movie pads from this index")
    ap.add_argument("--resume-horizon", type=int, default=2000)
    ap.add_argument("--poke-ram", default=None, help="comma list addr=val, e.g. 0xe=1,0x1d=3")
    ap.add_argument("--every", action="store_true")
    ap.add_argument("--verbose", action="store_true")
    ap.add_argument("--stop-after-change", action="store_true")
    ap.add_argument("--dump-buffer", type=str, default=None,
                    help="dump the block buffer at this frame")
    ap.add_argument("--vinerun", type=int, default=None,
                    help="branch on this grounded frame and sweep running-left jumps at the vine")
    ap.add_argument("--jumpenv", type=int, default=None,
                    help="branch on this grounded frame and measure the jump envelope")
    ap.add_argument("--prelude", default="",
                    help='pad spec applied after the branch, e.g. "81:14,0:60"')
    ap.add_argument("--jp", type=lambda v: int(v, 0), default=0x80, help="jump pad")
    ap.add_argument("--tail", type=lambda v: int(v, 0), default=0x00, help="post-jump pad")
    ap.add_argument("--reach", default=None,
                    help='"lo:hi" branch frames for the vine-reach sweep')
    ap.add_argument("--step", type=int, default=3)
    ap.add_argument("--script", default=None,
                    help='pad script after the branch: "81:12,0:60" (pad:frames)')
    ap.add_argument("--entry-row", type=int, default=None,
                    help="vine-brick row; climb length = row*16 px")
    ap.add_argument("--pads-from", type=str, default=None,
                    help="override pads from FRAME with spec, e.g. 7024:81x12,01")
    ap.add_argument("--search", type=int, default=None,
                    help="branch at this movie frame and try jump timings")
    ap.add_argument("--sweep", default=None,
                    help="window F0:F1 -- try pad programs from every frame, look for a vine bump")
    ap.add_argument("--max-hold", type=int, default=32)
    ap.add_argument("--hold-step", type=int, default=2)
    ap.add_argument("--horizon", type=int, default=48)
    args = ap.parse_args(argv)

    BL.load_prg(args.rom)

    if args.probe:
        return probe(args)

    if args.sweep:
        return sweep(args)

    if args.vinerun is not None:
        return vinerun(args)

    if args.jumpenv is not None:
        return jumpenv(args)

    if args.reach is not None:
        return reach(args)

    if args.search is not None and args.script:
        return script(args)

    if args.search is not None:
        return search(args)

    if args.warp:
        c = vine_warp_cost()
        print("vine warp: bump %d + grow(gate $60) %d / climb path %d (%d px) + transition %d"
              " = %d frames" % (c["bump"], c["grow"], c["climb_path"], c["climb_dy"],
                                c["transition"], c["total"]))
        print("TAS pipe: bump 7038 -> control in $2f at 7222 = 184 frames; delta = %+d"
              % (c["total"] - 184))
        return 0

    if args.gate_probe:
        return gate_probe(args)

    if args.cost is not None:
        dy = args.cost
        print("climb_cost(%d) = %d frames up" % (dy, climb_up_frames(dy)))
        print("grow to $20 (climbable): %d frames; full $30: %d; $60: %d"
              % (usable_frames(), grow_frames(VINE_HEIGHTS[0]), grow_frames(VINE_HEIGHTS[1])))
        print("bump+wait(full)+climb:", bump_and_climb_cost(dy))
        return 0

    if args.all:
        for w in range(8):
            slots = world_window(w)
            print("world %d window %s" % (w + 1, [hex(p) for p in slots]))
            for area, ptr, objs, vines, hdr in scan_world(w):
                atype = BL.area_type(ptr)
                tag = "VINE" if vines else "    "
                print("  %s A=%d ptr=0x%02x base=0x%04x type=%d hdr=%02x %02x n=%d %s"
                      % (tag, area, ptr, BL.area_data_addr(ptr), atype, hdr[0], hdr[1],
                         len(objs), ["x=%d row=%d raw=%02x %02x" %
                                     (v.x, v.row, v.raw0, v.raw1) for v in vines]))
        print("== every pointer 0x00..0x7f with a vine brick (R = in AreaAddrOffsets):")
        for ptr, in_table, atype, base, hdr, v in scan_all_pointers():
            print("  %s ptr=0x%02x base=0x%04x type=%d hdr=%02x %02x  x=%d row=%d raw=%02x %02x"
                  % ("R" if in_table else "-", ptr, base, atype, hdr[0], hdr[1],
                     v.x, v.row, v.raw0, v.raw1))
        return 0

    if args.ptr is not None:
        objs, vines, hdr = scan_area(args.ptr)
        print("ptr=0x%02x base=0x%04x type=%d hdr=%02x %02x objects=%d"
              % (args.ptr, BL.area_data_addr(args.ptr), BL.area_type(args.ptr),
                 hdr[0], hdr[1], len(objs)))
        if args.dump:
            _dump(objs)
        print("vine blocks:", vines)
        return 0

    for area, ptr, objs, vines, hdr in scan_world(args.world):
        atype = BL.area_type(ptr)
        print("== world %d area-slot %d ptr=0x%02x base=0x%04x type=%d hdr=%02x %02x "
              "objects=%d" % (args.world + 1, area, ptr, BL.area_data_addr(ptr), atype,
                              hdr[0], hdr[1], len(objs)))
        for v in vines:
            print("   VINE BLOCK %s -> metatile 0x%02x" % (v, vine_metatile(atype)))
        if args.dump:
            _dump(objs)
    return 0


if __name__ == "__main__":
    sys.exit(main())
