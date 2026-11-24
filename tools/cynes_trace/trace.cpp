// cynes per-instruction trace driver (tools/cynes_trace).
//
// Boots exactly like tools/replay.py::boot() (power on, force cynes' uninitialised
// PPU::_frame_ready to false, step one frame with no input, reset), then feeds one pad byte per
// frame exactly as NES::step does, but calls CPU::tick() (== exactly one instruction, see
// src/cpu.cpp::CPU::tick) itself, so it can print the machine state before every instruction.
// The output format is byte-identical to `lake env lean --run tools/ace_trace.lean`, so the two
// traces can be diffed directly.
//
// The state accessors (`CPU::trace_state`, `PPU::trace_state`, `NES::trace_cycles`,
// `NES::trace_ram_hash`) come from `cynes-trace.patch`; cynes is otherwise unmodified and is not
// vendored in this repository.
//
// Usage: cynes_trace <rom> <pads> <frames> <from-frame> <max-instr> [ram-out] [state-out]
//   pads:      one byte per frame (lower byte of the controller word; 0 = no input)
//   from:      only trace frames >= this (999999 = print nothing but the END lines)
//   max-instr: only print the first N instructions of each traced frame
//   ram-out:   optional file, 0x800 bytes of RAM appended after every frame
//   state-out: optional file, final `nes.save()` image (what the Python binding returns)
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <string>
#include <vector>

#include "nes.hpp"

using cynes::NES;

static std::vector<uint8_t> read_file(const char* path) {
    std::ifstream file{std::filesystem::path{path}, std::ios::binary};

    if (!file) {
        std::fprintf(stderr, "cynes_trace: cannot open %s\n", path);
        std::exit(1);
    }

    return std::vector<uint8_t>{std::istreambuf_iterator<char>(file),
                                std::istreambuf_iterator<char>()};
}

/// One line per instruction, printed *before* the instruction executes. Field-by-field the same
/// as `tools/ace_trace.lean`; `c` is the CPU bus-access count (`NesMario.Nes.cyc`), `v/b/r/st` are
/// PPU internals ($2007 investigation).
static bool g_hash = false;

/// `TRACE_STOP_AT=k` / `TRACE_STOP_RAM=path`: dump the 2 KiB CPU RAM after the `k`-th instruction
/// executed since power-on (counting the boot frame) and stop. Lets a single instruction's memory
/// effect be inspected on both machines.
static uint64_t g_instr = 0;
static uint64_t g_stop_at = 0;
static const char* g_stop_ram = nullptr;

static bool stop_here(NES& nes) {
    if (g_stop_ram == nullptr || g_instr != g_stop_at) {
        return false;
    }

    FILE* file = std::fopen(g_stop_ram, "wb");

    if (file == nullptr) {
        std::fprintf(stderr, "cynes_trace: cannot open stop-ram file");
        return true;
    }

    std::fwrite(nes.trace_ram(), 1, 0x800, file);
    std::fclose(file);
    std::printf("STOP k=%llu", static_cast<unsigned long long>(g_instr));
    std::printf("\n");
    return true;
}

static void dump_state(NES& nes, unsigned int frame, uint64_t k) {
    auto cpu = nes.cpu.trace_state();
    auto ppu = nes.ppu.trace_state();
    uint8_t op = nes.read_cpu(cpu.pc);

    std::printf("%u %llu pc=%X op=%X s=%X sp=%X a=%X x=%X y=%X d=%u,%u nmi=%d c=%llu "
                "v=%X b=%X r=%u st=%X",
                frame, static_cast<unsigned long long>(k), cpu.pc, op, cpu.status, cpu.sp,
                cpu.a, cpu.x, cpu.y, ppu.dot, ppu.scanline, cpu.should_issue_nmi ? 1 : 0,
                static_cast<unsigned long long>(nes.trace_cycles()), ppu.v, ppu.buf,
                ppu.rd_delay, ppu.status_flags);

    if (g_hash) {
        std::printf(" rh=%016llX", static_cast<unsigned long long>(nes.trace_ram_hash()));
    }

    std::printf("\n");
}

int main(int argc, char** argv) {
    if (argc < 6) {
        std::fprintf(stderr,
                     "usage: %s <rom> <pads> <frames> <from-frame> <max-instr> [ram-out]\n",
                     argv[0]);
        return 1;
    }

    const char* rom_path = argv[1];
    auto pads = read_file(argv[2]);
    unsigned int frames = static_cast<unsigned int>(std::strtoul(argv[3], nullptr, 10));
    unsigned int from = static_cast<unsigned int>(std::strtoul(argv[4], nullptr, 10));
    uint64_t max_instr = std::strtoull(argv[5], nullptr, 10);
    FILE* ram_out = nullptr;

    const char* state_out = argc > 7 ? argv[7] : nullptr;

    if (argc > 6) {
        ram_out = std::fopen(argv[6], "wb");

        if (ram_out == nullptr) {
            std::fprintf(stderr, "cynes_trace: cannot open %s\n", argv[6]);
            return 1;
        }
    }

    NES nes{std::filesystem::path{rom_path}};

    // cynes fills mapper memory (8 KiB PRG RAM at $6000-$7FFF, then the 2 KiB nametables) with
    // random bytes at construction (src/mapper.cpp:69-95), so the same ROM boots with different
    // memory contents in different builds. `tools/cynes_trace/dump_fill.py` captures the reference
    // wheel's fill; inject it here so this build reproduces the wheel bit for bit.
    if (const char* fill_path = std::getenv("CYNES_FILL")) {
        auto fill = read_file(fill_path);

        if (fill.size() != 0x2800) {
            std::fprintf(stderr, "cynes_trace: %s: expected 0x2800 fill bytes, got %zu\n",
                         fill_path, fill.size());
            return 1;
        }

        nes.trace_set_fill(
            std::vector<uint8_t>{fill.begin(), fill.begin() + 0x2000},
            std::vector<uint8_t>{fill.begin() + 0x2000, fill.end()}
        );
    }

    // tools/replay.py::boot(): cynes leaves PPU::_frame_ready uninitialised; force it to false,
    // then run the mandatory boot frame and reset.
    //
    // `boot` mode (7th argument) traces that boot frame instruction by instruction instead, with
    // the boot frame labelled 0 and the post-reset frames labelled 1, 2, ...; that is where the
    // divergences of the `chaos`/`wild` corpus members first show up.
    bool boot_mode = argc > 7 && std::string{argv[7]} == "boot";

    if (const char* hash_flag = std::getenv("TRACE_RAM_HASH")) {
        g_hash = std::string{hash_flag} != "0";
    }

    if (const char* stop_flag = std::getenv("TRACE_STOP_AT")) {
        g_stop_at = std::strtoull(stop_flag, nullptr, 10);
        g_stop_ram = std::getenv("TRACE_STOP_RAM");
    }
    unsigned int label_shift = 0;

    nes.ppu.trace_clear_frame_ready();

    if (boot_mode) {
        uint64_t k = 0;

        nes.trace_set_controllers(0x0000);

        while (!nes.ppu.is_frame_ready()) {
            dump_state(nes, 0, k);
            nes.cpu.tick();
            g_instr++;

            if (stop_here(nes) || nes.cpu.is_frozen()) {
                break;
            }

            k++;
        }

        {
            auto cpu = nes.cpu.trace_state();
            auto ppu = nes.ppu.trace_state();

            std::printf("BOOT-END frozen=%d pc=%X sp=%X s=%X a=%X x=%X y=%X d=%u,%u c=%llu\n",
                        cpu.frozen ? 1 : 0, cpu.pc, cpu.sp, cpu.status, cpu.a, cpu.x, cpu.y,
                        ppu.dot, ppu.scanline,
                        static_cast<unsigned long long>(nes.trace_cycles()));
            std::fflush(stdout);
        }

        label_shift = 1;
    } else {
        nes.step(0x0000, 1);
    }

    nes.reset();

    for (unsigned int frame = 0; frame < frames; frame++) {
        uint16_t pad = frame < pads.size() ? pads[frame] : 0;
        bool traced = frame >= from;
        uint64_t k = 0;

        nes.trace_set_controllers(pad);

        while (!nes.ppu.is_frame_ready()) {
            if (traced && k < max_instr) {
                dump_state(nes, frame + label_shift, k);
            }

            nes.cpu.tick();
            g_instr++;

            if (stop_here(nes) || nes.cpu.is_frozen()) {
                break;
            }

            k++;
        }

        if (ram_out != nullptr) {
            std::fwrite(nes.trace_ram(), 1, 0x800, ram_out);
        }

        {
            auto cpu = nes.cpu.trace_state();
            auto ppu = nes.ppu.trace_state();

            std::printf("END f=%u frozen=%d pc=%X sp=%X s=%X a=%X x=%X y=%X d=%u,%u c=%llu "
                        "rh=%016llX\n",
                        frame + label_shift, cpu.frozen ? 1 : 0, cpu.pc, cpu.sp, cpu.status,
                        cpu.a, cpu.x, cpu.y, ppu.dot, ppu.scanline,
                        static_cast<unsigned long long>(nes.trace_cycles()),
                        static_cast<unsigned long long>(nes.trace_ram_hash()));
            std::fflush(stdout);
        }

        if (nes.cpu.is_frozen()) {
            break;
        }
    }

    if (ram_out != nullptr) {
        std::fclose(ram_out);
    }

    if (state_out != nullptr) {
        auto state = nes.trace_save_state();
        FILE* file = std::fopen(state_out, "wb");

        if (file == nullptr) {
            std::fprintf(stderr, "cynes_trace: cannot open %s\n", state_out);
            return 1;
        }

        std::fwrite(state.data(), 1, state.size(), file);
        std::fclose(file);
    }

    return 0;
}
