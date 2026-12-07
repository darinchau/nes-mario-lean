// Whole-run pc audit for SMB (`tools/cynes_trace/pc_audit.cpp`).
//
// Boots exactly like tools/replay.py::boot() / trace.cpp (power on, force cynes' uninitialised
// PPU::_frame_ready false, one boot frame ticked instruction by instruction, reset), then feeds
// one pad byte per frame and ticks *one instruction at a time*, checking the pc of every executed
// instruction. That is what makes the weaker no-ACE invariant observable at run level:
//
//     W  : every executed pc is in $8000-$FFFF        (pc never enters RAM)
//     S  : every executed pc is a known instruction start (narrow "no wild control flow")
// `W` is the cheap variant of "the game never executes memory"; an ACE needs `pc` in $0000-$07FF
// at some point (RAM cannot spell its own address, so RAM-resident code can only be reached
// through an indirect transfer). `S` is the stronger run-level probe: a wild `jmp ($0006)` target
// such as $2020 is a ROM address but not an instruction start.
//
// The legal-start set is optional (0x10000 bytes, 1 = instruction start), produced by
// `python tools/pc_map.py`. Without it only `W` is checked.
//
// Usage: pc_audit <rom> <pads> <frames> [starts.bin] [resets.bin]
//   pads:      one byte per frame (cynes controller bitmask, 0 = no input)
//   resets:    one byte per frame, non-zero = `nes.reset()` before that frame (BK2 movies reset
//              mid-run; ignoring it replays a different route)
//   env AUDIT_MAXHITS: violation lines printed per kind (default 20)
//   env AUDIT_QUIET:   1 = only the final AUDIT line
//   env AUDIT_POKE:    comma-separated `frame:addr:val` RAM writes, applied before that frame
//                      (positive controls; hex or decimal, e.g. 30:0x073C:0x0F)
//
// Violation kinds: `ram` = pc < $2000 (RAM + mirrors), `io` = $2000-$7FFF (PPU/APU/cartridge
// space: not executable ROM), `offmap` = ROM address that is not an instruction start.
//
// Output:
//   VIOL kind=ram|io|offmap f=<frame> k=<instr-in-frame> pc=<hex> sp=<hex> prev=<pc1,pc2,...>
//   AUDIT frames=<n> instr=<n> min_pc=<hex> max_pc=<hex> ram=<n> io=<n> offmap=<n> frozen_f=<n|-1>
#include <cstdint>
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <map>
#include <set>
#include <string>
#include <vector>

#include "nes.hpp"

using cynes::NES;

static std::vector<uint8_t> read_file(const char* path) {
    std::ifstream file{std::filesystem::path{path}, std::ios::binary};

    if (!file) {
        std::fprintf(stderr, "pc_audit: cannot open %s\n", path);
        std::exit(1);
    }

    return std::vector<uint8_t>{std::istreambuf_iterator<char>(file),
                                std::istreambuf_iterator<char>()};
}

static const uint8_t* g_starts = nullptr;   // 0x10000 entries, 1 = instruction start
static size_t g_ram = 0, g_io = 0, g_offmap = 0;
static size_t g_printed[3] = {0, 0, 0};
static size_t g_max_hits = 20;
static unsigned g_min_pc = 0xFFFF, g_max_pc = 0;

struct Poke {
    unsigned frame;
    uint16_t addr;
    uint8_t value;
};

static std::vector<Poke> g_pokes;

static void parse_pokes(const char* spec) {
    std::string s{spec};
    size_t i = 0;

    while (i < s.size()) {
        size_t j = s.find(',', i);
        std::string item = s.substr(i, j == std::string::npos ? std::string::npos : j - i);
        i = j == std::string::npos ? s.size() : j + 1;

        if (item.empty()) continue;

        char* p = item.data();
        unsigned long frame = std::strtoul(p, &p, 0);

        if (*p != ':') {
            std::fprintf(stderr, "pc_audit: bad AUDIT_POKE item '%s'\n", item.c_str());
            std::exit(1);
        }

        unsigned long addr = std::strtoul(p + 1, &p, 0);

        if (*p != ':') {
            std::fprintf(stderr, "pc_audit: bad AUDIT_POKE item '%s'\n", item.c_str());
            std::exit(1);
        }

        g_pokes.push_back(Poke{static_cast<unsigned>(frame), static_cast<uint16_t>(addr),
                               static_cast<uint8_t>(std::strtoul(p + 1, nullptr, 0))});
    }
}

/// Ring of the last few executed pcs, for the context line of a violation.
static constexpr size_t RING = 8;
static uint16_t g_ring[RING];
static size_t g_ring_n = 0;

static void push_pc(uint16_t pc) {
    g_ring[g_ring_n % RING] = pc;
    g_ring_n++;
}

static void print_ring() {
    size_t n = g_ring_n < RING ? g_ring_n : RING;
    std::printf(" prev=");

    for (size_t i = 0; i < n; i++) {
        uint16_t pc = g_ring[(g_ring_n - n + i) % RING];
        std::printf("%s%04X", i ? "," : "", pc);
    }
}

// Optional dispatch-index histogram (`AUDIT_HIST=sites.txt`, one hex site per line): counts the
// accumulator value seen at each `jsr JumpEngine`, which is the dispatch value `A` whose table
// read picks the successor.  `python tools/dispatch_hist.py` drives it.
static std::vector<uint16_t> g_sites;
static std::map<uint16_t, std::array<uint32_t, 256>> g_hist;

// Per-address coverage bitmap (`AUDIT_COVER=path`): one byte per ROM address, 1 = executed.
static std::vector<unsigned char> g_cover(0x10000, 0);

// Transition recording (`AUDIT_NEXT=path`, 0x20000 bytes: uint16 next-instruction address
// per address; `AUDIT_XFERS=path` dumps sorted uint32 records `from << 16 | to`).  A record is
// written only when `to != next[from]`, i.e. for real control transfers, not fall-through.
static std::vector<uint16_t> g_nxt;
static std::set<uint32_t> g_xfers;
static uint32_t g_last_pc = 0xFFFF;

static void xfer_note(uint16_t pc) {
    if (g_nxt.empty() || g_last_pc == 0xFFFF) {
        g_last_pc = pc;
        return;
    }
    if (g_nxt[g_last_pc] != pc) g_xfers.insert((g_last_pc << 16) | pc);
    g_last_pc = pc;
}

static void hist_note(uint16_t pc, uint8_t a) {
    if (g_sites.empty()) return;
    if (!std::binary_search(g_sites.begin(), g_sites.end(), pc)) return;
    g_hist[pc][a]++;
}

// Optional route-byte watch (`AUDIT_WATCH=1`): records every instruction pc whose execution
// *changes* one of WorldNumber/LevelNumber/AreaNumber/NumberOfPlayers.  Same-value writes are
// not visible, and do not matter for the route key.
static constexpr uint16_t WATCH_ADDR[4] = {0x075C, 0x075F, 0x0760, 0x077A};
static bool g_watch = false;
static uint8_t g_watch_pre[4];
struct WatchHit {
    uint64_t n = 0;
    unsigned first_f = 0;
};
static std::map<uint32_t, WatchHit> g_watch_hits;   // key = addr << 16 | pc

static void watch_pre(NES& nes) {
    if (!g_watch) return;
    for (int i = 0; i < 4; i++) g_watch_pre[i] = nes.read_cpu(WATCH_ADDR[i]);
}

static void watch_post(NES& nes, uint16_t pc, unsigned frame) {
    if (!g_watch) return;
    for (int i = 0; i < 4; i++) {
        if (nes.read_cpu(WATCH_ADDR[i]) != g_watch_pre[i]) {
            auto& h = g_watch_hits[(static_cast<uint32_t>(WATCH_ADDR[i]) << 16) | pc];
            if (h.n == 0) h.first_f = frame;
            h.n++;
        }
    }
}

static void audit(uint16_t pc, unsigned frame, uint64_t k, uint8_t sp) {
    if (pc < g_min_pc) g_min_pc = pc;
    if (pc > g_max_pc) g_max_pc = pc;

    // $0000-$1FFF is RAM (2 KiB + mirrors), $2000-$7FFF is PPU/APU/expansion/cartridge space
    // (the NROM board has no WRAM), $8000+ is PRG in ROM.
    bool ram = pc < 0x2000;
    bool io = !ram && pc < 0x8000;
    bool offmap = pc >= 0x8000 && g_starts != nullptr && g_starts[pc] == 0;

    if (ram) g_ram++;
    if (io) g_io++;
    if (offmap) g_offmap++;

    size_t kind = ram ? 0 : io ? 1 : 2;

    if ((ram || io || offmap) && !std::getenv("AUDIT_QUIET") && g_printed[kind] < g_max_hits) {
        g_printed[kind]++;
        std::printf("VIOL kind=%s f=%u k=%llu pc=%04X sp=%02X",
                    ram ? "ram" : io ? "io" : "offmap", frame,
                    static_cast<unsigned long long>(k), pc, sp);
        print_ring();
        std::printf("\n");
        std::fflush(stdout);
    }

    push_pc(pc);
}

int main(int argc, char** argv) {
    if (argc < 4) {
        std::fprintf(stderr, "usage: %s <rom> <pads> <frames> [starts.bin] [resets.bin]\n",
                     argv[0]);
        return 1;
    }

    std::vector<uint8_t> starts;

    if (argc > 4) {
        starts = read_file(argv[4]);

        if (starts.size() != 0x10000) {
            std::fprintf(stderr, "pc_audit: %s: expected 0x10000 start-map bytes, got %zu\n",
                         argv[4], starts.size());
            return 1;
        }

        g_starts = starts.data();
    }

    if (const char* np = std::getenv("AUDIT_NEXT")) {
        std::vector<unsigned char> raw = read_file(np);
        if (raw.size() != 0x20000) {
            std::fprintf(stderr, "pc_audit: %s: expected 0x20000 next-map bytes, got %zu", np,
                         raw.size());
            std::putchar(10);
            return 1;
        }
        g_nxt.resize(0x10000);
        std::memcpy(g_nxt.data(), raw.data(), raw.size());
    }

    if (const char* hp = std::getenv("AUDIT_HIST")) {
        std::string txt(reinterpret_cast<const char*>(read_file(hp).data()));
        size_t i = 0;

        while (i < txt.size()) {
            while (i < txt.size() && !std::isxdigit(static_cast<unsigned char>(txt[i]))) i++;
            size_t j = i;
            while (j < txt.size() && std::isxdigit(static_cast<unsigned char>(txt[j]))) j++;
            if (j > i) g_sites.push_back(static_cast<uint16_t>(std::stoul(txt.substr(i, j - i), nullptr, 16)));
            i = j;
        }

        std::sort(g_sites.begin(), g_sites.end());
    }

    if (const char* s = std::getenv("AUDIT_MAXHITS")) g_max_hits = std::strtoul(s, nullptr, 10);
    if (const char* s = std::getenv("AUDIT_POKE")) parse_pokes(s);
    g_watch = std::getenv("AUDIT_WATCH") != nullptr;

    auto pads = read_file(argv[2]);
    std::vector<uint8_t> resets;

    if (argc > 5) resets = read_file(argv[5]);

    unsigned int frames = static_cast<unsigned int>(std::strtoul(argv[3], nullptr, 10));

    NES nes{std::filesystem::path{argv[1]}};

    // Same mapper fill as trace.cpp (cynes randomises $6000-$7FFF / nametables at construction).
    if (const char* fill_path = std::getenv("CYNES_FILL")) {
        auto fill = read_file(fill_path);

        if (fill.size() != 0x2800) {
            std::fprintf(stderr, "pc_audit: %s: expected 0x2800 fill bytes, got %zu\n", fill_path,
                         fill.size());
            return 1;
        }

        nes.trace_set_fill(std::vector<uint8_t>{fill.begin(), fill.begin() + 0x2000},
                           std::vector<uint8_t>{fill.begin() + 0x2000, fill.end()});
    }

    nes.ppu.trace_clear_frame_ready();

    uint64_t instr = 0;
    long frozen_frame = -1;

    // boot frame (audited, labelled 0), then the mandatory reset
    {
        nes.trace_set_controllers(0x0000);
        uint64_t k = 0;

        while (!nes.ppu.is_frame_ready()) {
            auto cpu = nes.cpu.trace_state();
            hist_note(cpu.pc, cpu.a);
            g_cover[cpu.pc] = 1;
            xfer_note(cpu.pc);
            audit(cpu.pc, 0, k, cpu.sp);
            watch_pre(nes);
            nes.cpu.tick();
            watch_post(nes, cpu.pc, 0);
            instr++;
            k++;
        }
    }

    nes.reset();

    for (unsigned int frame = 0; frame < frames && frozen_frame < 0; frame++) {
        if (frame < resets.size() && resets[frame] != 0) nes.reset();

        for (const auto& p : g_pokes) {
            if (p.frame == frame) nes.write_cpu(p.addr, p.value);
        }

        uint16_t pad = frame < pads.size() ? pads[frame] : 0;
        nes.trace_set_controllers(pad);
        uint64_t k = 0;

        while (!nes.ppu.is_frame_ready()) {
            auto cpu = nes.cpu.trace_state();
            hist_note(cpu.pc, cpu.a);
            g_cover[cpu.pc] = 1;
            xfer_note(cpu.pc);
            audit(cpu.pc, frame + 1, k, cpu.sp);
            watch_pre(nes);
            nes.cpu.tick();
            watch_post(nes, cpu.pc, frame + 1);
            instr++;

            if (nes.cpu.is_frozen()) {
                frozen_frame = static_cast<long>(frame);
                break;
            }

            k++;
        }
    }

    std::printf("AUDIT frames=%u instr=%llu min_pc=%04X max_pc=%04X ram=%zu io=%zu offmap=%zu "
                "frozen_f=%ld\n",
                frames, static_cast<unsigned long long>(instr), g_min_pc, g_max_pc, g_ram, g_io,
                g_offmap, frozen_frame);
    for (const auto& [site, counts] : g_hist) {
        std::vector<unsigned> as;

        for (unsigned a = 0; a < 256; a++) {
            if (counts[a]) as.push_back(a);
        }

        std::printf("HIST site=%04X distinct=%zu obs=[", site, as.size());
        for (size_t i = 0; i < as.size(); i++) std::printf("%s%u", i ? "," : "", as[i]);
        std::printf("]%c", '\n');
    }

    for (const auto& [key, h] : g_watch_hits) {
        std::printf("WATCH addr=%04X pc=%04X n=%llu first_f=%u\n", key >> 16, key & 0xFFFF,
                    static_cast<unsigned long long>(h.n), h.first_f);
    }

    if (const char* cp = std::getenv("AUDIT_COVER")) {
        std::FILE* f = std::fopen(cp, "wb");
        size_t marked = 0;

        for (unsigned i = 0; i < g_cover.size(); i++) marked += g_cover[i] != 0;
        if (f) {
            std::fwrite(g_cover.data(), 1, g_cover.size(), f);
            std::fclose(f);
        }
        std::printf("COVER marks=%zu path=%s\n", marked, cp);
    }

    if (const char* xp = std::getenv("AUDIT_XFERS")) {
        std::FILE* f = std::fopen(xp, "wb");
        size_t n = 0;

        for (uint32_t rec : g_xfers) {
            unsigned char b4[4] = {static_cast<unsigned char>(rec),
                                   static_cast<unsigned char>(rec >> 8),
                                   static_cast<unsigned char>(rec >> 16),
                                   static_cast<unsigned char>(rec >> 24)};
            if (f) std::fwrite(b4, 1, 4, f);
            n++;
        }
        if (f) std::fclose(f);
        std::printf("XFERS n=%zu path=%s", n, xp);
        std::putchar(10);
    }

    return 0;
}
