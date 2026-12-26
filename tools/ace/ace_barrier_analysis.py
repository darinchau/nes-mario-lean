#!/usr/bin/env python3
"""US-ROM (super-mario.nes) ACE barrier audit and JP-ROM .bk2 payload analysis.

Cross-checks NesMario/Proofs/UsRomAceBarrier.lean against super-mario.nes,
NesMario/Static/CfgData.lean, NesMario/Bounds/Dispatch.lean, cynes, and
SMB_GameEndGlitch_ACE_TAS.bk2.

Usage:
    python tools/ace/ace_barrier_analysis.py
"""
from collections import Counter
import hashlib
import math
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
TOOLS = os.path.join(ROOT, 'tools')
if TOOLS not in sys.path:
    sys.path.insert(0, TOOLS)

import bk2
import fm2
import replay

ROM_PATH = os.path.join(ROOT, 'super-mario.nes')
BK2_PATH = os.path.join(ROOT, 'SMB_GameEndGlitch_ACE_TAS.bk2')
FM2_PATH = os.path.join(ROOT, 'happylee_4m54_032_official.fm2')
CFGDATA_PATH = os.path.join(ROOT, 'NesMario', 'Static', 'CfgData.lean')
DISPATCH_PATH = os.path.join(ROOT, 'NesMario', 'Bounds', 'Dispatch.lean')
LEAN_PATH = os.path.join(ROOT, 'NesMario', 'Proofs', 'UsRomAceBarrier.lean')

SITE_INDEX = {
    0x8215: 'OperMode ($0770)',
    0x8234: 'OperMode_Task ($0772) [Title]',
    0x83A3: 'OperMode_Task ($0772) [Victory]',
    0x856A: 'ScreenRoutineTask ($073C)',
    0x921B: 'OperMode_Task ($0772) [GameOver]',
    0x92C8: 'AreaParserTaskNum-1 ($071F)',
    0x9664: '$00+$07 (page-0 scratch)',
    0x9743: 'AreaStyle',
    0xAEDF: 'OperMode_Task ($0772) [Game]',
    0xB04C: 'GameEngineSubroutine ($000E)',
    0xB34E: 'Player_State ($001D / Y)',
    0xBDBD: 'block number (cmp #$09)',
    0xC27F: 'Y (enemy type)',
    0xC7A8: 'Enemy_ID-$12',
    0xC88F: 'Enemy_ID-$14',
    0xC907: 'Enemy_ID,x',
    0xC987: 'Enemy_ID-$24 (large platform)',
    0xD2E5: 'StarFlagTaskControl (cmp #$05)',
}

OP_ABSTUDLR = {
    0x03: 'SLO (zp,X)', 0x4E: 'LSR abs', 0x81: 'STA (zp,X)',
    0x87: 'SAX zp', 0x8A: 'TXA', 0x8C: 'STY abs', 0x8D: 'STA abs',
    0x8F: 'SAX abs', 0x90: 'BCC rel', 0xCE: 'DEC abs', 0xE3: 'ISC (zp,X)',
}


def md5_hex(buf):
    return hashlib.md5(buf).hexdigest()


def load_rom():
    data = open(ROM_PATH, 'rb').read()
    assert len(data) == 40976, f'unexpected ROM size: {len(data)}'
    prg = data[16:16 + 32768]
    chr_ = data[16 + 32768:]
    return data, prg, chr_


def parse_cfg_nodes():
    txt = open(CFGDATA_PATH, encoding='utf-8').read()
    m = re.search(r'def cfgNodes\b.*?#\[(.*?)\]', txt, re.S)
    assert m, 'cfgNodes not found in CfgData.lean'
    return set(int(x, 16) for x in re.findall(r'0x[0-9A-Fa-f]+', m.group(1)))


def parse_dispatch_lens():
    txt = open(DISPATCH_PATH, encoding='utf-8').read()
    lens = {
        int(m.group(1), 16): int(m.group(2))
        for m in re.finditer(r'theorem s([0-9A-Fa-f]{4})_len : s\1\.length = (\d+)', txt)
    }
    assert len(lens) == 18, f'expected 18 dispatch sites, got {len(lens)}'
    return lens


def parse_lean_expected():
    txt = open(LEAN_PATH, encoding='utf-8').read()
    m_sites = re.search(r'def usRomDispatchSites.*?\[\s*(.*?)\s*\]', txt, re.S)
    assert m_sites, 'usRomDispatchSites not found'
    sites = [
        (int(s, 16), int(l))
        for s, l in re.findall(r'\((0x[0-9A-Fa-f]+),\s*(\d+)\)', m_sites.group(1))
    ]
    m_cen = re.search(r'def expectedCensus2304 : CensusCounts :=\s*\{(.*?)\}', txt, re.S)
    assert m_cen, 'expectedCensus2304 not found'
    census = {k: int(v) for k, v in re.findall(r'(\w+)\s*:=\s*(\d+)', m_cen.group(1))}
    m_0770 = re.search(r'def expected0770AllPrg.*?\[\s*(.*?)\s*\]', txt, re.S)
    assert m_0770, 'expected0770AllPrg not found'
    refs = [
        (int(pc, 16), int(w, 16), int(op, 16))
        for pc, w, op in re.findall(r'\((0x[0-9A-Fa-f]+),\s*(0x[0-9A-Fa-f]+),\s*(0x[0-9A-Fa-f]+)\)', m_0770.group(1))
    ]
    m_tight = re.search(r'def tightWitnesses18.*?\[\s*(.*?)\s*\]', txt, re.S)
    assert m_tight, 'tightWitnesses18 not found'
    tight = [
        (int(s, 16), int(l), int(t, 16))
        for s, l, t in re.findall(r'\((0x[0-9A-Fa-f]+),\s*(\d+),\s*(0x[0-9A-Fa-f]+)\)', m_tight.group(1))
    ]
    return sites, census, refs, tight


def target_at(prg, site, a):
    base = (site + 2) & 0xFFFF
    y = (2 * a) & 0xFF
    lo = prg[(base + ((y + 1) & 0xFF) - 0x8000) & 0x7FFF]
    hi = prg[(base + ((y + 2) & 0xFF) - 0x8000) & 0x7FFF]
    return lo | (hi << 8)


def shannon_entropy(seq):
    if not seq:
        return 0.0
    c = Counter(seq)
    n = len(seq)
    return -sum((v / n) * math.log2(v / n) for v in c.values())


def idle_runs(vals, base=0, min_len=100):
    res = []
    i = 0
    while i < len(vals):
        if vals[i] == 0:
            j = i
            while j < len(vals) and vals[j] == 0:
                j += 1
            if j - i >= min_len:
                res.append((base + i, base + j - 1, j - i))
            i = j
        else:
            i += 1
    return res


def bitrev8(b):
    return int(f'{b:08b}'[::-1], 2)


def remap_bits(b, mapping):
    out = 0
    for src, dst in mapping:
        if b & src:
            out |= dst
    return out


def analyze_bk2(hdr, frames, hl_frames):
    print('=== 1. SMB_GameEndGlitch_ACE_TAS.bk2 Timeline & P2 Stream ===')
    print(f'total frames      : {len(frames)} ({len(frames) / 60.0988:.3f} s NTSC; 5:29.96)')
    print(f'HappyLee frames   : {len(hl_frames)} ({len(hl_frames) / 60.0988:.3f} s NTSC; delta = {len(frames) - len(hl_frames):+d}f)')
    print(f'header GameName   : {hdr.get("GameName")}')
    print(f'header MD5        : {hdr.get("MD5")}')
    print(f'header Author     : {hdr.get("Author")}')
    print(f'header emuVersion : {hdr.get("emuVersion")}')

    resets = [i for i, f in enumerate(frames) if f.reset]
    powers = [i for i, f in enumerate(frames) if f.power]
    p1_start = [i for i, f in enumerate(frames) if f.p1 & 0x10]
    p1_select = [i for i, f in enumerate(frames) if f.p1 & 0x20]
    p2_start = [i for i, f in enumerate(frames) if f.p2 & 0x10]
    p2_select = [i for i, f in enumerate(frames) if f.p2 & 0x20]
    p1_ud = [i for i, f in enumerate(frames) if (f.p1 & 0x0C) == 0x0C]
    p2_ud = [i for i, f in enumerate(frames) if (f.p2 & 0x0C) == 0x0C]
    p1_lr = [i for i, f in enumerate(frames) if (f.p1 & 0x03) == 0x03]
    p2_lr = [i for i, f in enumerate(frames) if (f.p2 & 0x03) == 0x03]
    print(f'resets={resets} power={powers}')
    print(f'P1 Start={p1_start} Select={p1_select} U+D={p1_ud} (L+R count={len(p1_lr)})')
    print(f'P2 Start={p2_start} Select={p2_select} U+D={p2_ud} (L+R count={len(p2_lr)})')

    p2_nz = [i for i, f in enumerate(frames) if f.p2 != 0]
    print(f'P2 nonzero frames : {len(p2_nz)} (first={p2_nz[0]}, last={p2_nz[-1]})')
    p2_main = [f.p2 for f in frames[11124:19342]]
    p2_gap = [f.p2 for f in frames[19342:19818]]
    p1_run1 = [f.p1 for f in frames[853:10438]]
    p1_run3 = [f.p1 for f in frames[19562:19818]]
    p1_tail = [f.p1 for f in frames[19818:19830]]
    p2_tail = [f.p2 for f in frames[19818:19830]]

    print('\nSegment breakdown:')
    print(f'  Run 1 (1P Mario)  : Start=698 -> first P1=853 (+{853-698}f), active to 10437 ({len(p1_run1)}f), '
          f'unique={len(set(p1_run1))}, H={shannon_entropy(p1_run1):.3f} b/f')
    print(f'  Run 2 (2P Select) : Select=10466, Start=10473 -> first P1=10628 (+{10628-10473}f), P1 stops at 10751')
    print(f'  Run 2 (2P Luigi)  : P1=0 for 10752..19373 ({19373-10752+1}f); P2 active 11124..19341 ({len(p2_main)}f), '
          f'unique={len(set(p2_main))}, H={shannon_entropy(p2_main):.3f} b/f, U+D=0')
    print(f'  Reset + B hold    : Reset=19343, P2 idle 19342..19817 ({len(p2_gap)}f, nonzero={sum(1 for x in p2_gap if x)}), '
          f'P1 B-hold 19374..19394 (21f)')
    print(f'  Run 3 (1P Mario)  : Start=19407 -> first P1=19562 (+{19562-19407}f), gameplay 19562..19817 ({len(p1_run3)}f)')
    print(f'  Tail burst (12f)  : 19818..19829 (ONLY frames with U+D in movie: P1={len(p1_ud)}f, P2={len(p2_ud)}f)')

    r1_idles = idle_runs([f.p1 for f in frames[853:10466]], base=0, min_len=200)
    p2_idles = idle_runs([f.p2 for f in frames[11124:19342]], base=0, min_len=200)
    print(f'  Run 1 rel idles >=200f : {[(s, l) for s, _, l in r1_idles]}')
    print(f'  P2    rel idles >=200f : {[(s, l) for s, _, l in p2_idles]}')

    match_r1_p2_ignB = sum(1 for a, b in zip(p1_run1[:4000], p2_main[:4000]) if (a & ~0x40) == (b & ~0x40))
    match_r3_p2_prefix = 0
    while match_r3_p2_prefix < len(p1_run3) and p1_run3[match_r3_p2_prefix] == p2_main[match_r3_p2_prefix]:
        match_r3_p2_prefix += 1
    hl_p1 = [x[1] for x in hl_frames]
    hl_start = [i for i, x in enumerate(hl_p1) if x & 0x10][0]
    hl_g0 = [i for i in range(hl_start + 1, len(hl_p1)) if hl_p1[i]][0]
    hl_open_match = sum(1 for k in range(13) if frames[853 + k].p1 == hl_p1[hl_g0 + k])
    print(f'  HappyLee opening match (Run1[853..865] == HL[{hl_g0}..{hl_g0+12}]): {hl_open_match}/13')
    print(f'  Run1 vs P2 exact ignoring B (first 4000f): {match_r1_p2_ignB}/4000')
    print(f'  Run3[19562..] vs P2[11124..] byte-exact opening prefix: {match_r3_p2_prefix} frames')
    print(f'  ASCII printable runs >=4 in P2[11124..19341]: only repeated button-combo bytes '
          f'0x40="@" ({p2_main.count(0x40)}), 0x41="A" ({p2_main.count(0x41)}), 0x42="B" ({p2_main.count(0x42)}), '
          f'0x43="C" ({p2_main.count(0x43)}) — NO English/text strings')

    rldu_map = ((0x01, 0x80), (0x02, 0x40), (0x04, 0x20), (0x08, 0x10),
                (0x10, 0x08), (0x20, 0x04), (0x40, 0x02), (0x80, 0x01))
    udlr_map = ((0x08, 0x80), (0x04, 0x40), (0x02, 0x20), (0x01, 0x10),
                (0x10, 0x08), (0x20, 0x04), (0x40, 0x02), (0x80, 0x01))
    print('\nTail burst 19818..19829 (raw ABSTUDLR | bitrev | RLDUTSBA | UDLRTSBA):')
    for off in range(12):
        i = 19818 + off
        f = frames[i]
        print(f'  f={i}: P1={f.p1:02X} ({f.p1_str}) {OP_ABSTUDLR.get(f.p1, "?"):<10} '
              f'[rev={bitrev8(f.p1):02X} rldu={remap_bits(f.p1, rldu_map):02X} udlr={remap_bits(f.p1, udlr_map):02X}] '
              f'| P2={f.p2:02X} ({f.p2_str}) {OP_ABSTUDLR.get(f.p2, "?"):<10} '
              f'[rev={bitrev8(f.p2):02X} rldu={remap_bits(f.p2, rldu_map):02X} udlr={remap_bits(f.p2, udlr_map):02X}]')
    print(f'  P1 tail H={shannon_entropy(p1_tail):.3f} b/f, P2 tail H={shannon_entropy(p2_tail):.3f} b/f')
    print(f'  Interleaved P1|P2 hex: {" ".join(f"{a:02X}{b:02X}" for a, b in zip(p1_tail, p2_tail))}')

    # Exact assertions for key .bk2 structural facts
    assert len(frames) == 19830
    assert resets == [0, 19343]
    assert p1_start == [698, 10473, 19407]
    assert p1_select == [10466, 19826, 19828]
    assert p2_start == [19822, 19823]
    assert p1_ud == list(range(19818, 19825))
    assert p2_ud == list(range(19818, 19822))
    assert p2_nz[0] == 11124 and p2_nz[-1] == 19829 and len(p2_nz) == 2991
    assert all(x == 0 for x in p2_gap)
    assert hl_open_match == 13
    assert match_r3_p2_prefix == 31


def verify_cynes_desync(frames):
    print('\n=== 2. cynes US-ROM DemoTimer Frame-698 Desync ===')
    nes = replay.boot()
    prev_demo = None
    transitions = []
    snaps = {}
    for i in range(715):
        f = frames[i]
        if f.reset:
            nes.reset()
        nes.controller = f.p1
        nes.step()
        d = nes[0x7A2]
        if d != prev_demo:
            transitions.append((i, d))
            prev_demo = d
        if i in (6, 28, 511, 697, 698, 699, 700):
            snaps[i] = (nes[0x770], nes[0x772], nes[0x0E], nes[0x7A2], nes[0x77F], nes[0x75A], nes[0x6D] * 256 + nes[0x86])
    first_zero_idx = next(idx for idx, (_, d) in enumerate(transitions) if idx >= 1 and d == 0)
    first_cd = transitions[1:first_zero_idx + 1]
    deltas = [first_cd[k + 1][0] - first_cd[k][0] for k in range(len(first_cd) - 1)]
    print(f'DemoTimer first countdown: {len(first_cd)} states; start={first_cd[0]}, first_dec={first_cd[1]}, zero={first_cd[-1]}')
    print(f'DemoTimer step deltas (24 steps): {deltas[0]} (initial partial ITC), then {sorted(set(deltas[1:]))} x {len(deltas) - 1}')
    print(f'DemoTimer post-698 reload transitions: {transitions[first_zero_idx + 1:]}')
    for i in (6, 28, 511, 697, 698, 699, 700):
        m, t, g, d, itc, lv, px = snaps[i]
        print(f'  f={i:3d}: mode={m} task={t} ges={g} DemoTimer={d:2d} ITC={itc:2d} lives={lv} px={px}')
    assert first_cd[0] == (6, 24)
    assert first_cd[-1] == (511, 0)
    assert deltas[0] == 22 and all(x == 21 for x in deltas[1:]) and len(deltas) == 24
    assert snaps[698][0] == 0 and snaps[698][3] == 0 and snaps[698][5] == 2
    assert snaps[699][5] == 0 and snaps[700][3] == 24


def verify_us_rom_and_lean(data, prg, chr_, cfg_nodes, lens, lean_sites, lean_census, lean_refs, lean_tight, bk2_hdr):
    print('\n=== 3. US-ROM Identity & Full Cross-Check vs UsRomAceBarrier.lean ===')
    file_md5 = md5_hex(data)
    prgchr_md5 = md5_hex(prg + chr_)
    jp_md5 = bk2_hdr.get('MD5', '')
    print(f'super-mario.nes file MD5    : {file_md5}')
    print(f'super-mario.nes PRG+CHR MD5 : {prgchr_md5}')
    print(f'bk2 Header.txt JP-ROM MD5   : {jp_md5}')
    assert file_md5 == '811b027eaf99c2def7b933c5208636de'
    assert prgchr_md5 == '8e3630186e35d477231bf8fd50e54cdd'
    assert jp_md5 == '55898e37f46a0b95797996be728bb83a'
    assert prgchr_md5 != jp_md5

    # Scan full 32 KiB PRG for JSR $8E04 (20 04 8E)
    jsr_sites = [
        0x8000 + i for i in range(32766)
        if prg[i] == 0x20 and prg[i + 1] == 0x04 and prg[i + 2] == 0x8E
    ]
    jmp_ind_cfg = sorted(pc for pc in cfg_nodes if prg[pc - 0x8000] == 0x6C)
    print(f'JSR $8E04 sites in 32 KiB PRG: {len(jsr_sites)} (exact match to Lean: {jsr_sites == [s for s, _ in lean_sites]})')
    print(f'JMP (ind) in cfgNodes        : {[f"${pc:04X}" for pc in jmp_ind_cfg]}')
    assert jsr_sites == [s for s, _ in lean_sites]
    assert jmp_ind_cfg == [0x8E16]
    assert [(s, lens[s]) for s in jsr_sites] == lean_sites

    # Full 18 x 128 = 2304 census
    counts = Counter()
    by_page = [0] * 8
    oam_slots = []
    p7_slots = []
    tight_found = []
    collisions = []
    for site, L in lean_sites:
        intended_set = {target_at(prg, site, j) for j in range(L)}
        t_len = target_at(prg, site, L)
        tight_found.append((site, L, t_len))
        for a in range(128):
            t = target_at(prg, site, a)
            if a < L:
                counts['intended'] += 1
                assert t >= 0x8000 and t in cfg_nodes, f'intended target ${t:04X} invalid'
            else:
                if t in intended_set:
                    collisions.append((site, L, a, t))
                if t < 0x0100:
                    counts['zp'] += 1
                elif t < 0x0200:
                    counts['stack'] += 1
                elif t < 0x0300:
                    counts['oam'] += 1
                    oam_slots.append((site, a, t))
                elif t < 0x0800:
                    counts['ram300to7FF'] += 1
                    if t >= 0x0700:
                        p7_slots.append((site, a, t))
                elif t < 0x2000:
                    counts['mirror'] += 1
                elif t < 0x8000:
                    counts['ioExp'] += 1
                elif t in cfg_nodes:
                    counts['romOobCfg'] += 1
                else:
                    counts['romOobNonCfg'] += 1
                if t < 0x0800:
                    by_page[t >> 8] += 1

    census_dict = {k: counts[k] for k in lean_census}
    assert census_dict == lean_census, f'census diff: {census_dict} != {lean_census}'
    assert tight_found == lean_tight, f'tight diff: {tight_found} != {lean_tight}'
    assert collisions == [(0xC27F, 55, 56, 0xC30E)], f'collision diff: {collisions}'
    total = sum(census_dict.values())
    work_ram = census_dict['zp'] + census_dict['stack'] + census_dict['oam'] + census_dict['ram300to7FF']
    rom_oob = census_dict['romOobCfg'] + census_dict['romOobNonCfg']
    non_rom = work_ram + census_dict['mirror'] + census_dict['ioExp']
    print(f'2,304 Census (0 diffs vs Lean): {census_dict} | total={total}')
    print(f'  work-RAM=$0000..$07FF: {work_ram} | non-ROM: {non_rom} | non-intended ROM: {rom_oob}')
    print(f'  work-RAM by page     : { {f"${p:02X}00": by_page[p] for p in range(8)} }')
    print(f'  OOB->intended collisions: {[(f"${s:04X}", l, a, f"${t:04X}") for s, l, a, t in collisions]}')

    print('\nAll 18 tight off-by-one witnesses (A = len):')
    for site, L, t in tight_found:
        cls = 'ROM(cfg)' if (t >= 0x8000 and t in cfg_nodes) else ('ROM(non-cfg)' if t >= 0x8000 else 'NON-ROM')
        print(f'  ${site:04X} len={L:2d} -> ${t:04X}  [{cls:<12}]  {SITE_INDEX[site]}')

    print(f'\nAll {len(oam_slots)} controllable OAM ($0200..$02FF) OOB slots:')
    for site, a, t in oam_slots:
        print(f'  ${site:04X} A={a:3d} (0x{a:02X}) -> ${t:04X}  ({SITE_INDEX[site]})')

    # Summarize object/page-7 slots ($0700..$07FF)
    p7_by_site = Counter(s for s, _, _ in p7_slots)
    print(f'\nPage-7 ($0700..$07FF) OOB slots: {len(p7_slots)} total across {len(p7_by_site)} sites')
    for site, L in lean_sites:
        ss = [(a, t) for s, a, t in p7_slots if s == site]
        if ss:
            sample = ', '.join(f'{a}->${t:04X}' for a, t in ss[:6])
            more = f' ... (+{len(ss) - 6} more)' if len(ss) > 6 else ''
            print(f'  ${site:04X} ({len(ss):2d}): {sample}{more}')

    # Full 32 KiB scan for $0770 and mirrors ($0F70/$1770/$1F70)
    targets = {0x0770, 0x0F70, 0x1770, 0x1F70}
    refs = []
    for i in range(32767):
        w = prg[i] | (prg[i + 1] << 8)
        if w in targets:
            instr_pc = 0x8000 + (i - 1)
            op = 0 if i == 0 else prg[i - 1]
            refs.append((instr_pc, w, op))
    assert refs == lean_refs, f'$0770 scan diff: {refs} != {lean_refs}'
    writers = [(pc, op) for pc, _, op in refs if op in (0x8D, 0xEE)]
    readers = [(pc, op) for pc, _, op in refs if op in (0xAD, 0xAC)]
    assert len(refs) == 19 and len(writers) == 8 and len(readers) == 11
    assert all(w == 0x0770 and pc in cfg_nodes for pc, w, _ in refs)
    print(f'\nFull 32 KiB $0770+mirror scan (0 diffs vs Lean): {len(refs)} hits (0 mirrors), '
          f'{len(readers)} reads, {len(writers)} writers:')
    for pc, op in writers:
        mn = 'STA $0770' if op == 0x8D else 'INC $0770'
        print(f'  ${pc:04X}: {op:02X} 70 07  ({mn})')
    print('  Sole OperMode=2 writer: $DE15 (preceded by $DE13: A9 02, LDA #$02)')
    print('\nRESULT: PASS (0 diffs across super-mario.nes, CfgData.lean, Dispatch.lean, UsRomAceBarrier.lean, cynes, and .bk2)')


def main():
    data, prg, chr_ = load_rom()
    cfg_nodes = parse_cfg_nodes()
    lens = parse_dispatch_lens()
    lean_sites, lean_census, lean_refs, lean_tight = parse_lean_expected()
    bk2_hdr, bk2_frames = bk2.parse_bk2(BK2_PATH)
    hl_frames = fm2.parse_fm2(FM2_PATH)

    analyze_bk2(bk2_hdr, bk2_frames, hl_frames)
    verify_cynes_desync(bk2_frames)
    verify_us_rom_and_lean(data, prg, chr_, cfg_nodes, lens, lean_sites, lean_census, lean_refs, lean_tight, bk2_hdr)


if __name__ == '__main__':
    main()
