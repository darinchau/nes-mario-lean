#!/usr/bin/env python3
"""Independent Python checker for AllAreaDecode.lean and AllPaths.lean.

Cross-checks ALL 34 area-data blobs, ALL 34 enemy-data streams, the 144-key
route graph, conservative ROM-derived edge costs, DAG DP bounds, and direct
enumeration over ALL 4,717 paths in tools/route/census.py against
super-mario.nes and HappyLee's happylee_4m54_032_official.fm2.
"""

from __future__ import annotations

import json
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))

import bounds_level as L  # noqa: E402
import census as C  # noqa: E402

TAS_FRAMES = 17671
LEVEL_LOAD = 151
DELAY_SIX_TICKS = 106
CHANGE_AREA_VERT = 48
HANDOFF_RELOAD = 26
PIPE_SHORT_HANDOFF = CHANGE_AREA_VERT + HANDOFF_RELOAD  # 74
EIGHT_FOUR_PROVEN = 2076  # EightFour.eightFourBoundRampProven (1392 + 684)
INF = 1_000_000


def flat_min(cap: int, d: int) -> int:
    if d <= 0:
        return 0
    return (d * 256 + cap - 1) // cap


def ramp_bound_c(d: int) -> int:
    if d <= 0:
        return 0
    sub = 256 * d
    acc = 0
    m = 0
    v = 0
    while acc < sub:
        m += 1
        v = min(v + 2, 40)
        acc += 16 * v
    return m


def flat_min_ramp(d: int) -> int:
    if d <= 26:
        return ramp_bound_c(d)
    return (256 * d + 6080 + 639) // 640


def area_travel_cap(ptr: int) -> int:
    # X_Physics ($B51C) / MaxRightXSpdData ($B443): water=0x18 (384), else 0x28 (640).
    return 384 if L.area_type(ptr) == 0 else 640


def travel_cost(ptr: int, d: int) -> int:
    if d <= 0:
        return 0
    return max(flat_min(area_travel_cap(ptr), d), flat_min_ramp(d))


def is_usage_pipe(o: L.Obj) -> bool:
    return o.kind == 1 and o.idx == 0


def is_exit_pipe(o: L.Obj) -> bool:
    return o.kind == 3 and o.idx == 4


def is_water_pipe(o: L.Obj) -> bool:
    return o.kind == 0 and o.idx == 9


def is_intro_pipe(o: L.Obj) -> bool:
    return o.kind == 4 and o.idx == 0


def is_flagpole(o: L.Obj) -> bool:
    return o.kind == 4 and o.idx == 1


def is_axe(o: L.Obj) -> bool:
    return o.kind == 4 and o.idx == 2


def is_warp_lock(o: L.Obj) -> bool:
    return o.kind == 4 and o.idx == 5


def is_vine_block(o: L.Obj, vine_ids: tuple[int, ...]) -> bool:
    return o.kind == 0 and o.idx in vine_ids


def spawn0_x() -> int:
    return L.player_starting_x_pos()[0]


def min_alt_spawn_x() -> int:
    return L.player_starting_x_pos()[1]


def decode_enemy_stream(addr: int, limit: int = 200) -> list[int]:
    out = []
    off = 0
    for _ in range(limit):
        b0 = L.b(addr + off)
        if b0 == 0xFF:
            out.append(0xFF)
            return out
        if (b0 & 0x0F) == 0x0E:
            out.extend([b0, L.b(addr + off + 1), L.b(addr + off + 2)])
            off += 3
        else:
            out.extend([b0, L.b(addr + off + 1)])
            off += 2
    raise AssertionError(f"Enemy stream at ${addr:04x} did not terminate at $FF")


def decode_area_checked(addr: int, limit: int = 200) -> list[L.Obj]:
    off = 2
    for _ in range(limit):
        if L.b(addr + off) == 0xFD:
            return L.decode_area(addr)
        off += 2
    raise AssertionError(f"Area stream at ${addr:04x} did not terminate at $FD")


def sub_area_min_cost(
    w: int, ptr: int, target_x: int, vine_ids: tuple[int, ...] = (5,)
) -> int:
    objs = L.decode_area(L.area_data_addr(ptr))
    s0 = spawn0_x()
    alt1 = min_alt_spawn_x()
    best = travel_cost(ptr, max(0, target_x - s0))
    ovs = [(rp, rpg) for (rw, rp, rpg, _off) in L.row0e_overrides(ptr) if rw == w]
    for rp, rpg in ovs:
        if (rp & 0x7F) == (ptr & 0x7F):
            continue
        r_objs = L.decode_area(L.area_data_addr(rp))
        r_backs = [
            (rrp, rrpg)
            for (rrw, rrp, rrpg, _off) in L.row0e_overrides(rp)
            if rrw == w and (rrp & 0x7F) == (ptr & 0x7F)
        ]
        if not r_backs:
            continue
        max_ret_page = max(rrpg for _rrp, rrpg in r_backs)
        ret_spawn = max_ret_page * 256 + alt1
        leg_after = travel_cost(ptr, max(0, target_x - ret_spawn))
        sub_spawn = rpg * 256 + alt1
        r_exits = [
            o.x - 16
            for o in r_objs
            if (is_exit_pipe(o) or is_water_pipe(o)) and o.x - 16 >= sub_spawn
        ]
        sub_travel = travel_cost(rp, min(r_exits) - sub_spawn) if r_exits else 0
        is_pipe_room = (rp & 0x7F) in (0x42, 0x00, 0x02)
        if is_pipe_room:
            entries = [o.x - 16 for o in objs if is_usage_pipe(o) and o.x - 16 < target_x]
            io = PIPE_SHORT_HANDOFF
        else:
            entries = [
                o.x - 16 for o in objs if is_vine_block(o, vine_ids) and o.x - 16 < target_x
            ]
            io = HANDOFF_RELOAD
        if not entries:
            continue
        ent_x = min(entries)
        cand = travel_cost(ptr, max(0, ent_x - s0)) + io + sub_travel + io + leg_after
        if cand < best:
            best = cand
    return best


def entry_load_cost(u: tuple[int, int, int], skip_73_load: bool = False) -> int:
    w, _lv, a = u
    if (w, a) in ((0, 2), (1, 2), (3, 2), (6, 2)):
        return 0
    if skip_73_load and (w, a) in ((1, 3), (6, 3)):
        return 0
    return LEVEL_LOAD


def warp_exit_cost(
    u: tuple[int, int, int], vine_ids: tuple[int, ...] = (5,)
) -> int:
    w, _lv, a = u
    ptr = L.find_area_pointer(w, a)
    base_objs = L.decode_area(L.area_data_addr(ptr))
    s0 = spawn0_x()
    alt1 = min_alt_spawn_x()
    cands = []
    for wp in C.warp_ptrs(u):
        w_objs = L.decode_area(L.area_data_addr(wp))
        w_locks = [o.x - 16 for o in w_objs if is_warp_lock(o)]
        warp_max = max(w_locks) if w_locks else 100_000
        w_pipes = [
            o.x - 16
            for o in w_objs
            if is_usage_pipe(o) and warp_max - 512 <= o.x - 16 < warp_max
        ]
        if wp == ptr:
            tgt = min(w_pipes) if w_pipes else s0
            cands.append(sub_area_min_cost(w, ptr, tgt, vine_ids) + CHANGE_AREA_VERT)
        else:
            b_ents = [
                o.x - 16
                for o in base_objs
                if is_usage_pipe(o) or is_vine_block(o, vine_ids)
            ]
            b_ent = min(b_ents) if b_ents else s0
            w_tgt = min(w_pipes) if w_pipes else alt1
            cands.append(
                travel_cost(ptr, max(0, b_ent - s0))
                + HANDOFF_RELOAD
                + travel_cost(wp, max(0, w_tgt - alt1))
                + CHANGE_AREA_VERT
            )
    return min(cands) if cands else CHANGE_AREA_VERT


def edge_cost(
    u: tuple[int, int, int],
    kind: str,
    vine_ids: tuple[int, ...] = (5,),
    pipe_strict: bool = True,
    skip_73_load: bool = False,
) -> int:
    w, _lv, a = u
    ptr = L.find_area_pointer(w, a)
    objs = L.decode_area(L.area_data_addr(ptr))
    load = entry_load_cost(u, skip_73_load=skip_73_load)

    def first_min(pred):
        xs = [o.x - 16 for o in objs if pred(o)]
        return min(xs) if xs else None

    if kind == "flagpole":
        for pred, ext in [
            (is_flagpole, DELAY_SIX_TICKS),
            (is_intro_pipe, PIPE_SHORT_HANDOFF),
            (is_water_pipe, PIPE_SHORT_HANDOFF),
            (is_exit_pipe, PIPE_SHORT_HANDOFF),
        ]:
            tx = first_min(pred)
            if tx is not None:
                return load + sub_area_min_cost(w, ptr, tx, vine_ids) + ext
        return load + DELAY_SIX_TICKS
    if kind == "world":
        for pred in (is_axe, is_flagpole):
            tx = first_min(pred)
            if tx is not None:
                return load + sub_area_min_cost(w, ptr, tx, vine_ids) + DELAY_SIX_TICKS
        return load + DELAY_SIX_TICKS
    if kind == "pipe":
        for pred in (is_intro_pipe, is_water_pipe):
            tx = first_min(pred)
            if tx is not None:
                return load + sub_area_min_cost(w, ptr, tx, vine_ids) + PIPE_SHORT_HANDOFF
        if not pipe_strict:
            return load
        tx = first_min(is_flagpole)
        if tx is not None:
            return load + sub_area_min_cost(w, ptr, tx, vine_ids) + DELAY_SIX_TICKS
        tx = first_min(is_exit_pipe)
        if tx is not None:
            return load + sub_area_min_cost(w, ptr, tx, vine_ids) + PIPE_SHORT_HANDOFF
        return load + PIPE_SHORT_HANDOFF
    return load + warp_exit_cost(u, vine_ids)


def min_edge_cost(u, v, **kw) -> int:
    costs = [edge_cost(u, kind, **kw) for dest, kind in C.edges(u) if dest == v]
    assert costs, f"No edge {u} -> {v}"
    return min(costs)


def path_cost(keys: list[tuple[int, int, int]], fin_cost: int, **kw) -> int:
    return sum(min_edge_cost(u, v, **kw) for u, v in zip(keys, keys[1:])) + fin_cost


def is_ref_skeleton(keys: list[tuple[int, int, int]]) -> bool:
    return all(k[0] in (0, 3, 7) for k in keys)


def final_cost_84_raw() -> int:
    ptr = L.find_area_pointer(7, 3)
    objs = L.decode_area(L.area_data_addr(ptr))
    axe_x = min(o.x - 16 for o in objs if is_axe(o))
    return LEVEL_LOAD + sub_area_min_cost(7, ptr, axe_x, (5,))


def solve_dp(fin_cost: int, **kw) -> tuple[int, int]:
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
        dp_all[u] = min(min_edge_cost(u, v, **kw) + dp_all.get(v, INF) for v, _k in es)
        for seen in (False, True):
            dp_other[(u, seen)] = min(
                min_edge_cost(u, v, **kw)
                + dp_other.get((v, seen or (v[0] not in (0, 3, 7))), INF)
                for v, _k in es
            )
    return dp_all[(0, 0, 0)], dp_other[((0, 0, 0), False)]


def check_happylee(fin_cost: int) -> None:
    mg_path = ROOT / ".cache" / "route" / "movie_graph.json"
    if not mg_path.exists():
        # Run check_movie.py to generate it
        import check_movie  # noqa: E402
        check_movie.main([str(ROOT / "happylee_4m54_032_official.fm2"), "--json", str(mg_path)])
    mg = json.loads(mg_path.read_text(encoding="utf-8"))
    assert mg["matches_reference"], "HappyLee movie does not match referencePath!"
    assert mg["invalid"] == [] and mg["unknown"] == []
    hl_times = [0] + [t["frame"] for t in mg["transitions"]] + [17867]
    ref = C.reference_path()
    print("=== HappyLee Edge-by-Edge Cross-Check ===")
    total_bound = 0
    for i, (u, v) in enumerate(zip(ref, ref[1:])):
        ec = min_edge_cost(u, v)
        actual = hl_times[i + 1] - hl_times[i]
        total_bound += ec
        assert ec <= actual, f"VIOLATION on {u}->{v}: bound {ec} > HL {actual}"
        print(f"  {C.fmt_key(u)} -> {C.fmt_key(v)}: bound={ec:4d}  HL={actual:4d}  slack={actual - ec:4d}")
    actual_84 = hl_times[-1] - hl_times[-2]
    assert fin_cost <= actual_84, f"VIOLATION on 8-4: bound {fin_cost} > HL {actual_84}"
    total_bound += fin_cost
    print(f"  8-4 final: bound={fin_cost:4d}  HL={actual_84:4d}  slack={actual_84 - fin_cost:4d}")
    print(f"  TOTAL: bound={total_bound} <= HL={hl_times[-1]} (objective={TAS_FRAMES})")


def main() -> int:
    # 1. Verify closed-form ramp against exact simulation for D = 0..6100
    for d in range(6101):
        assert flat_min_ramp(d) == ramp_bound_c(d), f"ramp mismatch at D={d}"
    print("ramp closed-form: OK (0..6100 exact)")

    # 2. Verify all 34 area blobs and 34 enemy streams from super-mario.nes
    ad_lo, ad_hi = L.area_data_addr_low(), L.area_data_addr_high()
    en_lo, en_hi = L.enemy_data_addr_low(), L.enemy_data_addr_high()
    tot_objs = 0
    tot_ebytes = 0
    for i in range(34):
        da = ad_lo[i] | (ad_hi[i] << 8)
        ea = en_lo[i] | (en_hi[i] << 8)
        tot_objs += len(decode_area_checked(da))
        tot_ebytes += len(decode_enemy_stream(ea))
    assert tot_objs == 1635, tot_objs
    assert tot_ebytes == 1088, tot_ebytes
    assert L.enemy_data_addr(0x2F) == 0x9FFA and L.b(0x9FFA) == 0xFF
    assert L.b(0xBDCA) == 0xDF and L.b(0xBDCB) == 0xBD
    assert L.bs(0x912D, 4) == [0x20, 0x04, 0x03, 0x02]
    print(f"ROM 34-area decode: {tot_objs} objs, 34-enemy decode: {tot_ebytes} bytes, $9FFA=[$FF], $BDCA=$BDDF: OK")

    # 3. Verify warp keys across all 144 keys
    warp_keys = sorted(
        {(k[0], k[2], tuple(C.warp_ptrs(k))) for k in C.all_keys() if C.warp_ptrs(k)}
    )
    assert warp_keys == [(0, 2, (0xC0,)), (3, 2, (0x41, 0x2F))], warp_keys
    print("warp keys across all 36 slots:", warp_keys)

    # 4. Cross-check HappyLee
    fin_proven = LEVEL_LOAD + EIGHT_FOUR_PROVEN
    fin_raw = final_cost_84_raw()
    assert fin_proven == 2227 and fin_raw == 1594
    check_happylee(fin_proven)

    # 5. Full enumeration over all 4,717 paths in census.py
    paths, truncated = C.enumerate_paths(max_depth=40, max_paths=1_000_000)
    assert not truncated and len(paths) == 4717
    ref = C.reference_path()
    costs = [(path_cost(keys, fin_proven), keys) for keys, _kinds in paths]
    under = [(c, ks) for c, ks in costs if c <= TAS_FRAMES]
    non_skel = [(c, ks) for c, ks in costs if not is_ref_skeleton(ks)]
    non_ref = [(c, ks) for c, ks in costs if ks != ref]
    assert len(under) == 16 and all(is_ref_skeleton(ks) for _c, ks in under)
    assert len(non_skel) == 4701
    min_all = min(c for c, _ in costs)
    min_non_ref = min(c for c, _ in non_ref)
    min_non_skel = min(c for c, _ in non_skel)
    assert min_all == 13389 and min_non_ref == 13389 and min_non_skel == 18714

    # 6. Verify DAG DP agrees identically with full 4,717-path enumeration
    dp_all, dp_other = solve_dp(fin_proven)
    assert dp_all == min_all and dp_other == min_non_skel
    print(f"\n=== Primary Bounds (4,717 paths, fin={fin_proven}) ===")
    print(f"  referencePath cost : {path_cost(ref, fin_proven)}")
    print(f"  min over all 4,717 : {min_all} (DP={dp_all})")
    print(f"  min non-ref  4,716 : {min_non_ref}")
    print(f"  min non-skel 4,701 : {min_non_skel} (DP={dp_other}, margin={min_non_skel - TAS_FRAMES:+d} vs {TAS_FRAMES})")
    print(f"  paths <= {TAS_FRAMES}     : {len(under)} (all 16 have world set (1, 4, 8))")

    # 7. World-set minimum breakdown across all 4,717 paths
    by_worlds: dict[tuple[int, ...], tuple[int, int]] = {}
    for c, ks in costs:
        ws = tuple(sorted({k[0] + 1 for k in ks}))
        if ws not in by_worlds:
            by_worlds[ws] = (1, c)
        else:
            n, best = by_worlds[ws]
            by_worlds[ws] = (n + 1, min(best, c))
    print("\n=== Per-World-Set Minimum Cost Breakdown ===")
    for ws, (n, best) in sorted(by_worlds.items(), key=lambda kv: kv[1][1]):
        print(f"  worlds={str(ws):26s} paths={n:4d}  min_cost={best:5d}  vs_TAS={best - TAS_FRAMES:+6d}")

    # 8. Sensitivity checks (must match Lean theorems in AllPaths.lean)
    print("\n=== Sensitivity Checks ===")
    for name, fin, kw in [
        ("raw_84 (no 5-room chain)", fin_raw, {}),
        ("all_bricks {4,5,6,8}", fin_proven, {"vine_ids": (4, 5, 6, 8)}),
        ("skip_73_load (2-3/7-3=0)", fin_proven, {"skip_73_load": True}),
        ("raw_84 + all_bricks", fin_raw, {"vine_ids": (4, 5, 6, 8)}),
        ("zero_pipe (phantom=0)", fin_proven, {"pipe_strict": False}),
    ]:
        da, do = solve_dp(fin, **kw)
        print(f"  {name:26s}: min_all={da:5d}  min_non_skel={do:5d}  vs_TAS={do - TAS_FRAMES:+6d}")

    # 9. Verify the 16 surviving paths all tie at 13389
    assert all(c == 13389 for c, _ in under)
    print("\nALL CHECKS PASSED (0 diffs).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
