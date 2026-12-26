#!/usr/bin/env python3
"""Independent Python checker for NesMario/Bounds/SkeletonPaths.lean.

Cross-checks directly against super-mario.nes, tools/route/census.py,
tools/bounds_level.py, and HappyLee's happylee_4m54_032_official.fm2:
1. ROM dispatch bytes ($B078, $904F, $B2FD, $DE73, $B8A8, $A832, $AD08).
2. Uniqueness of PlayerEntranceCtrl ∈ {6, 7} at 0x29 across all 34 area blobs,
   36 world-area slots, and 34 enemy streams.
3. Exact 16 {1, 4, 8} skeleton collapse (15 ROM-illegal, 1 = referencePath)
   and full 4,717-path collapse (4,697 eliminated, 20 ROM-legal).
4. Upgraded edgeCostV2 (+A2 +Task3 +F-7 +Room84Early=2622) vs HappyLee
   movie_graph.json deltas, Room42Main replacement (16,183), DAG DP, full
   4,717-path enumeration, and all sensitivities.
5. Sub-variants: 1-1 direct vs coin room (with cynes check) and 4-2 pipe vs vine.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT / "tools"))
sys.path.insert(0, str(HERE))

import bounds_level as L  # noqa: E402
import census as C  # noqa: E402
import all_paths_bounds as apb  # noqa: E402

TAS_FRAMES = 17671
ROOM84_TIER1 = 2622
ROOM84_TIER1_CONSERV = 2619
ROOM42_TIER1 = 1626
TASK3_FRAMES = 32
INF = 1_000_000

_AREA_CACHE: dict[int, list[L.Obj]] = {}
_R0E_CACHE: dict[int, list[tuple[int, int, int, int]]] = {}


def decode_area_c(ptr: int) -> list[L.Obj]:
    if ptr not in _AREA_CACHE:
        _AREA_CACHE[ptr] = L.decode_area(L.area_data_addr(ptr))
    return _AREA_CACHE[ptr]


def r0e_c(ptr: int) -> list[tuple[int, int, int, int]]:
    if ptr not in _R0E_CACHE:
        _R0E_CACHE[ptr] = L.row0e_overrides(ptr)
    return _R0E_CACHE[ptr]


def area_hdr0(ptr: int) -> int:
    return L.b(L.area_data_addr(ptr))


def entr_ctrl(ptr: int) -> int:
    return (area_hdr0(ptr) >> 3) & 7


def timer_setting(ptr: int) -> int:
    return (area_hdr0(ptr) >> 6) & 3


def timer_init(ptr: int) -> int:
    data = L.bs(0x912D, 4)
    return data[timer_setting(ptr)] * 100 + 1


def seg_refund(timer_l: int, n: int) -> int:
    return timer_l + 1 + (23 * n) // 24


def seg_refund3(timer_l: int, n1: int, n2: int, n3: int) -> int:
    return (
        timer_l
        + 1
        + (n1 - (n1 + 23) // 24)
        + (n2 - (n2 + 23) // 24)
        + (n3 - (n3 + 23) // 24)
    )


def vpot_frames(d: int) -> int:
    v, acc = 152, 0
    for k in range(1, 5000):
        v = min(10495, v + (304 if v < 6400 else 456))
        acc += 16 * (v // 256)
        if acc >= 256 * d:
            return k
    raise AssertionError(f"vPot did not cover {d}")


def has_flagpole_or_r0e(w: int, ptr: int) -> bool:
    if any(apb.is_flagpole(o) for o in decode_area_c(ptr)):
        return True
    return any(
        rw == w and any(apb.is_flagpole(o) for o in decode_area_c(rp))
        for rw, rp, _rpg, _off in r0e_c(ptr)
    )


def rom_legal_edge(u: tuple[int, int, int], kind: str) -> bool:
    w, _lv, a = u
    ptr = L.find_area_pointer(w, a)
    if kind == "pipe":
        return entr_ctrl(ptr) in (6, 7)
    if kind == "flagpole":
        return has_flagpole_or_r0e(w, ptr)
    return True


def is_rom_legal_path(keys: list[tuple[int, int, int]]) -> bool:
    for u, v in zip(keys, keys[1:]):
        if not any(dest == v and rom_legal_edge(u, kind) for dest, kind in C.edges(u)):
            return False
    return True


def sub_area_min_v2(
    w: int, ptr: int, target_x: int, vine_ids: tuple[int, ...] = (5,), use_a2: bool = False
) -> int:
    objs = decode_area_c(ptr)
    s0 = apb.spawn0_x()
    alt1 = apb.min_alt_spawn_x()
    timer_l = timer_init(ptr) if use_a2 else 0
    t_dir = apb.travel_cost(ptr, max(0, target_x - s0))
    best = seg_refund(timer_l, t_dir) if use_a2 else t_dir
    for rw, rp, rpg, _off in r0e_c(ptr):
        if rw != w or (rp & 0x7F) == (ptr & 0x7F):
            continue
        r_objs = decode_area_c(rp)
        r_backs = [
            rrpg
            for rrw, rrp, rrpg, _off in r0e_c(rp)
            if rrw == w and (rrp & 0x7F) == (ptr & 0x7F)
        ]
        if not r_backs:
            continue
        ret_spawn = max(r_backs) * 256 + alt1
        leg_after = apb.travel_cost(ptr, max(0, target_x - ret_spawn))
        sub_spawn = rpg * 256 + alt1
        r_exits = [
            o.x - 16
            for o in r_objs
            if (apb.is_exit_pipe(o) or apb.is_water_pipe(o)) and o.x - 16 >= sub_spawn
        ]
        sub_travel = apb.travel_cost(rp, min(r_exits) - sub_spawn) if r_exits else 0
        is_pipe_rm = (rp & 0x7F) in (0x42, 0x00, 0x02)
        if is_pipe_rm:
            entries = [o.x - 16 for o in objs if apb.is_usage_pipe(o) and o.x - 16 < target_x]
            io = apb.PIPE_SHORT_HANDOFF
        else:
            entries = [
                o.x - 16 for o in objs if apb.is_vine_block(o, vine_ids) and o.x - 16 < target_x
            ]
            io = apb.HANDOFF_RELOAD
        if not entries:
            continue
        t1 = apb.travel_cost(ptr, max(0, min(entries) - s0))
        if use_a2:
            cand = seg_refund3(timer_l, t1, sub_travel, leg_after) + io + io
        else:
            cand = t1 + io + sub_travel + io + leg_after
        if cand < best:
            best = cand
    return best


def edge_cost_v2(
    u: tuple[int, int, int],
    kind: str,
    vine_ids: tuple[int, ...] = (5,),
    pipe_strict: bool = True,
    use_f7: bool = True,
    use_a2_t3: bool = True,
) -> int:
    w, _lv, a = u
    ptr = L.find_area_pointer(w, a)
    objs = decode_area_c(ptr)
    load = apb.entry_load_cost(u)
    shift = 9 if use_f7 else 0
    t3 = TASK3_FRAMES if use_a2_t3 else 0

    def first_min(pred):
        xs = [o.x - 16 for o in objs if pred(o)]
        return min(xs) if xs else None

    if kind == "flagpole":
        tx = first_min(apb.is_flagpole)
        if tx is not None:
            return load + sub_area_min_v2(w, ptr, tx + shift, vine_ids, use_a2_t3) + t3 + 106
        for pred in (apb.is_intro_pipe, apb.is_water_pipe, apb.is_exit_pipe):
            tx = first_min(pred)
            if tx is not None:
                return load + sub_area_min_v2(w, ptr, tx, vine_ids, False) + 74
        return load + 106
    if kind == "world":
        tx = first_min(apb.is_axe)
        if tx is not None:
            return load + sub_area_min_v2(w, ptr, tx, vine_ids, False) + 106
        tx = first_min(apb.is_flagpole)
        if tx is not None:
            return load + sub_area_min_v2(w, ptr, tx + shift, vine_ids, use_a2_t3) + t3 + 106
        return load + 106
    if kind == "pipe":
        for pred in (apb.is_intro_pipe, apb.is_water_pipe):
            tx = first_min(pred)
            if tx is not None:
                return load + sub_area_min_v2(w, ptr, tx, vine_ids, False) + 74
        if not pipe_strict:
            return load
        tx = first_min(apb.is_flagpole)
        if tx is not None:
            return load + sub_area_min_v2(w, ptr, tx + shift, vine_ids, use_a2_t3) + t3 + 106
        tx = first_min(apb.is_exit_pipe)
        if tx is not None:
            return load + sub_area_min_v2(w, ptr, tx, vine_ids, False) + 74
        return load + 74
    return load + apb.warp_exit_cost(u, vine_ids)


def build_cache(**kw) -> dict[tuple[tuple[int, int, int], tuple[int, int, int]], int]:
    cache: dict[tuple[tuple[int, int, int], tuple[int, int, int]], int] = {}
    for u in C.all_keys():
        for v, kind in C.edges(u):
            c = edge_cost_v2(u, kind, **kw)
            pair = (u, v)
            cache[pair] = min(cache[pair], c) if pair in cache else c
    return cache


def solve_dp(cache: dict, fin_cost: int) -> tuple[int, int]:
    keys = sorted(C.all_keys(), key=lambda k: -(k[0] * 20 + k[1] * 5 + k[2]))
    dp_all = {(7, 3, 3): fin_cost}
    dp_other = {((7, 3, 3), True): fin_cost, ((7, 3, 3), False): INF}
    for u in keys:
        if u == (7, 3, 3):
            continue
        es = list(C.edges(u))
        if not es:
            dp_all[u] = INF
            dp_other[(u, False)] = INF
            dp_other[(u, True)] = INF
            continue
        dp_all[u] = min(cache[(u, v)] + dp_all.get(v, INF) for v, _ in es)
        for seen in (False, True):
            dp_other[(u, seen)] = min(
                cache[(u, v)] + dp_other.get((v, seen or (v[0] not in (0, 3, 7))), INF)
                for v, _ in es
            )
    return dp_all[(0, 0, 0)], dp_other[((0, 0, 0), False)]


def check_rom_dispatch() -> None:
    assert L.bs(0xB078, 35) == [
        0xAD, 0x10, 0x07, 0xC9, 0x06, 0xF0, 0x04, 0xC9, 0x07, 0xD0, 0x50,
        0xAD, 0xC4, 0x03, 0xD0, 0x05, 0xA9, 0x01, 0x4C, 0xE6, 0xB0,
        0x20, 0x1F, 0xB2, 0xCE, 0xDE, 0x06, 0xD0, 0x50,
        0xEE, 0x69, 0x07, 0x4C, 0x15, 0xB3,
    ]
    assert L.bs(0x904F, 5) == [0xA9, 0x02, 0x8D, 0x10, 0x07]
    assert L.bs(0xB2FD, 27) == [
        0xEE, 0x5C, 0x07, 0xAD, 0x5C, 0x07, 0xC9, 0x03, 0xD0, 0x0E,
        0xAC, 0x5F, 0x07, 0xAD, 0x48, 0x07, 0xD9, 0xC2, 0xB2, 0x90,
        0x03, 0xEE, 0x5D, 0x07, 0xEE, 0x60, 0x07,
    ]
    assert L.bs(0xDE73, 4) == [0xA9, 0x04, 0x85, 0x0E]
    assert L.bs(0xB8A8, 4) == [0xA9, 0x05, 0x85, 0x0E]
    assert L.bs(0xA832, 9) == [0x38, 0x11, 0x0F, 0x26, 0xAD, 0x40, 0x3D, 0xC7, 0xFD]
    assert L.bs(0xAD08, 2) == [0x03, 0x85]

    ad_lo, ad_hi = L.area_data_addr_low(), L.area_data_addr_high()
    en_lo, en_hi = L.enemy_data_addr_low(), L.enemy_data_addr_high()
    ec67 = []
    for idx in range(34):
        addr = ad_lo[idx] | (ad_hi[idx] << 8)
        ec = (L.b(addr) >> 3) & 7
        if ec in (6, 7):
            ec67.append((idx, addr))
    assert ec67 == [(12, 0xA832)], ec67

    wsz = C.world_sizes()
    slots67 = [
        (w, a, L.find_area_pointer(w, a))
        for w in range(8)
        for a in range(wsz[w])
        if entr_ctrl(L.find_area_pointer(w, a)) in (6, 7)
    ]
    assert slots67 == [(0, 1, 0x29), (1, 1, 0x29), (3, 1, 0x29), (6, 1, 0x29)], slots67

    for idx in range(34):
        ea = en_lo[idx] | (en_hi[idx] << 8)
        off = 0
        for _ in range(200):
            b0 = L.b(ea + off)
            if b0 == 0xFF:
                break
            if (b0 & 0x0F) == 0x0E:
                rp = L.b(ea + off + 1)
                assert (rp & 0x7F) != 0x29, f"Unexpected redirect to 0x29 in enemy idx {idx}"
                off += 3
            else:
                off += 2

    assert not any(apb.is_flagpole(o) for o in decode_area_c(0x29))
    assert r0e_c(0x29) == []
    assert [timer_init(p) for p in (0x25, 0x22, 0x30, 0x32, 0x21)] == [401, 401, 301, 401, 301]
    print("ROM dispatch & PlayerEntranceCtrl uniqueness: OK")


def check_cynes_11() -> None:
    import replay
    from fm2 import parse_fm2

    fr = parse_fm2(str(ROOT / "happylee_4m54_032_official.fm2"))
    nes = replay.boot()
    f_ctrl = None
    f_end = None
    ges8_play = 0
    for f in range(1950):
        nes.controller = fr[f][1]
        nes.step()
        if f_ctrl is None and nes[0x770] == 1 and nes[0x772] == 3 and nes[0x0E] == 8:
            f_ctrl = f
        if f_ctrl is not None and f_end is None and nes[0x750] == 0x29:
            f_end = f
        if f_ctrl is not None and f_end is None and nes[0x0E] == 8:
            ges8_play += 1
    assert f_ctrl == 195 and f_end == 1943 and ges8_play == 719, (f_ctrl, f_end, ges8_play)
    post_load = f_end - f_ctrl
    assert post_load == 1748
    # Play + pipes + A2 (excl. Task 0=126, Task 3=32, Task 4=126, Task 5=1)
    assert post_load - (126 + 32 + 126 + 1) == 1463
    print(f"1-1 cynes check: ctrl={f_ctrl}, end={f_end}, post_load={post_load}, play={ges8_play}: OK")


def main() -> int:
    check_rom_dispatch()

    paths, truncated = C.enumerate_paths(max_depth=40, max_paths=1_000_000)
    assert not truncated and len(paths) == 4717
    ref = C.reference_path()

    # 1. Exact 16-path skeleton collapse & 4,717-path ROM-legal filter
    skel = [ks for ks, _ in paths if apb.is_ref_skeleton(ks)]
    assert len(skel) == 16
    skel_leg = [ks for ks in skel if is_rom_legal_path(ks)]
    assert skel_leg == [ref], skel_leg
    all_leg = [ks for ks, _ in paths if is_rom_legal_path(ks)]
    assert len(all_leg) == 20
    assert all(not apb.is_ref_skeleton(ks) for ks in all_leg if ks != ref)
    print("Skeleton collapse: 15/16 eliminated -> [referencePath]; all 4,717 -> 20 ROM-legal: OK")

    # 2. V2 edge costs & HappyLee check
    cache_v2 = build_cache()
    fin_v2 = apb.LEVEL_LOAD + ROOM84_TIER1
    assert fin_v2 == 2773
    mg = json.loads((ROOT / ".cache" / "route" / "movie_graph.json").read_text(encoding="utf-8"))
    hl_times = [0] + [t["frame"] for t in mg["transitions"]] + [17867]
    expected_ref = [1479, 277, 1175, 2062, 277, 785, 2889, 2007, 1895]
    got_ref = [cache_v2[(u, v)] for u, v in zip(ref, ref[1:])]
    assert got_ref == expected_ref, got_ref
    for i, (u, v) in enumerate(zip(ref, ref[1:])):
        actual = hl_times[i + 1] - hl_times[i]
        assert got_ref[i] <= actual, (i, got_ref[i], actual)
    assert fin_v2 <= hl_times[-1] - hl_times[-2]
    assert sum(got_ref) + fin_v2 == 15619
    assert 15619 - (277 + 785) + ROOM42_TIER1 == 16183 <= 17867
    print(f"V2 HappyLee check: ref={sum(got_ref) + fin_v2} (with Room42=16183) <= 17867: OK")

    # 3. Full 4,717-path V2 enumeration vs DAG DP
    costs_v2 = [(fin_v2 + sum(cache_v2[(u, v)] for u, v in zip(ks, ks[1:])), ks) for ks, _ in paths]
    under = [ks for c, ks in costs_v2 if c <= TAS_FRAMES]
    under_leg = [ks for c, ks in costs_v2 if is_rom_legal_path(ks) and c <= TAS_FRAMES]
    assert under == skel
    assert under_leg == [ref]
    min_all = min(c for c, _ in costs_v2)
    min_non_skel = min(c for c, ks in costs_v2 if not apb.is_ref_skeleton(ks))
    dp_all, dp_other = solve_dp(cache_v2, fin_v2)
    assert min_all == dp_all == 15619
    assert min_non_skel == dp_other == 21691
    assert all(
        c >= 21691 for c, ks in costs_v2 if is_rom_legal_path(ks) and ks != ref
    )
    print(f"V2 4,717-path & DP check: min_all={min_all}, min_non_skel={min_non_skel} (+{min_non_skel - TAS_FRAMES}): OK")

    # 4. World-set table
    by_ws: dict[tuple[int, ...], list[int]] = {}
    for c, ks in costs_v2:
        ws = tuple(sorted({k[0] + 1 for k in ks}))
        by_ws.setdefault(ws, []).append(c)
    print("=== V2 World-Set Minima ===")
    for ws, cs in sorted(by_ws.items(), key=lambda kv: min(kv[1])):
        print(f"  {str(ws):26s} ({len(cs):4d}): min={min(cs):5d}  margin={min(cs) - TAS_FRAMES:+6d}")

    # 5. Sensitivities
    sens = [
        ("V2 conserv (R84=2619)", build_cache(), 151 + ROOM84_TIER1_CONSERV, 15616, 21688),
        ("V2 noR84 (2076)", build_cache(), 151 + 2076, 15073, 21145),
        ("V2 raw84 (1594)", build_cache(), 1594, 14440, 20512),
        ("V2 allBricks {4,5,6,8}", build_cache(vine_ids=(4, 5, 6, 8)), fin_v2, 15389, 21435),
        ("V2 zeroPipe (phantom=0)", build_cache(pipe_strict=False), fin_v2, 12380, 18198),
    ]
    print("=== V2 Sensitivity Checks ===")
    for label, cc, ff, exp_all, exp_other in sens:
        da, do = solve_dp(cc, ff)
        assert (da, do) == (exp_all, exp_other), (label, da, do, exp_all, exp_other)
        print(f"  {label:26s}: all={da:5d}  non_skel={do:5d}  margin={do - TAS_FRAMES:+6d}")

    # 6. Sub-variants: 1-1 direct vs coin room, 4-2 pipe vs vine
    d11_dir = 3168 - 7 - 40
    assert d11_dir == 3121
    assert apb.flat_min_ramp(d11_dir) == 1258
    assert seg_refund(401, 1258) == 1607
    assert seg_refund(401, 1258) + 32 + 106 + 151 == 1896
    assert vpot_frames(d11_dir) == 1264
    assert seg_refund(401, 1264) == 1613
    assert seg_refund(401, 1264) + 32 + 106 == 1751
    assert seg_refund(401, 1264) + 32 + 106 + 151 == 1902
    assert seg_refund3(401, 352, 77, 241) + 148 == 1190
    assert seg_refund3(401, 358, 83, 234) + 148 == 1196
    check_cynes_11()

    pipe42 = apb.travel_cost(0x41, 1328 - 40) + 26 + apb.travel_cost(0x2F, 784 - 24) + 48
    vine42 = apb.travel_cost(0x41, 1008 - 40) + 26 + apb.travel_cost(0x2F, 784 - 24) + 48
    assert pipe42 == 913 and vine42 == 785
    assert pipe42 < vine42 + 291
    assert any(apb.is_usage_pipe(o) and o.x - 16 == 1328 for o in decode_area_c(0x41))
    assert any(apb.is_vine_block(o, (5,)) and o.x - 16 == 1008 for o in decode_area_c(0x41))
    print(f"4-2 pipe vs vine: pipe={pipe42}, vine_base={vine42}, vine+291={vine42 + 291}: OK")

    print("\nALL CHECKS PASSED (0 diffs).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
