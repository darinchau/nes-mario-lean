// Stack-discipline and indirect-store audit for SMB (`tools/cynes_trace/stack_audit.cpp`).
//
// Companion to `pc_audit.cpp` (which checks the *pc* classes). This tool replays a movie on a
// byte-accurate shadow copy of the 6502 stack page and checks the two page-1 claims of
// `notes/61-stack-page.md` plus the pointer claim of `notes/62-indirect-stores.md`:
//
//   1. `sp` is a pure counter: every executed instruction changes `sp` exactly as the 6502
//      encoding says (jsr -2, pha -1, pla +1, rts +2, rti +3, interrupt -3, nothing else), and
//      the shadow stack byte-for-byte equals `$0100-$01FD`.
//   2. Every `rts` pulls a *jsr-pushed* pair: the top two stack bytes are tagged with where they
//      came from (jsr-high/jsr-low/pha/interrupt), so a target built from `A` bytes is detected
//      and counted (`rts_odd`).
//   3. Every `sta (zp),y` / `sta (zp,x)` uses a pointer in the metatile-buffer band
//      (`$0200-$07FF`), so the store cannot land in page 0 (variables) or page 1 (the stack).
//
// Usage: stack_audit <rom> <pads> <frames> [<unused>] [resets.bin]
//   pads:    one byte per frame (cynes controller bitmask)
//   resets:  one byte per frame, non-zero = `nes.reset()` before that frame
//   env CYNES_FILL / AUDIT_QUIET as in pc_audit.cpp
//
// Output:
//   VIOL kind=sp|shadow|rts|ptr f=<frame> k=<instr> pc=<hex> sp=<hex> detail=<hex,...>
//   PTRSITE site=<hex> n=<n> ptr=<hex>[,<hex>...]        (distinct pointers, up to 6)
//   STACK frames=.. instr=.. jsr=.. rts=.. rts_ret=.. rts_odd=.. pha=.. pla=.. rti=.. brk=..
//         interrupts=.. sp_bad=.. shadow_bad=.. min_sp=.. max_sp=..
//   PTR total=.. bad=.. min_ptr=.. max_top=..
#include <cstdint>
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

namespace {

constexpr uint8_t STACK_TOP = 0xFD;   // sp with an empty stack (reset value)

// Byte tags: what pushed this byte.
enum Tag : uint8_t { T_RET_LOW = 0, T_RET_HIGH = 1, T_ACC = 2, T_UNKNOWN = 3 };

struct Ent {
    Tag tag;
    uint8_t val;
};

std::vector<Ent> g_sh;        // shadow bytes, index i lives at $0100 + ((g_base_sp - i) & 0xFF)
unsigned g_model_sp = STACK_TOP;   // sp the shadow predicts for the next instruction
unsigned g_base_sp = STACK_TOP;    // sp anchor re-learned at `txs` (the ROM does `ldx #$ff/txs`)

uint64_t g_instr = 0, g_jsr = 0, g_rts = 0, g_rti = 0, g_pha = 0, g_pla = 0;
uint64_t g_rts_ret = 0, g_rts_odd = 0, g_brk = 0, g_interrupts = 0;
uint64_t g_rts_target_ok = 0, g_rts_target_bad = 0;
uint64_t g_sp_bad = 0, g_shadow_bad = 0;
unsigned g_min_sp = 0xFF, g_max_sp = 0;
unsigned g_hits = 0;
constexpr unsigned MAX_HITS = 12;

uint64_t g_ptr_total = 0, g_ptr_bad = 0, g_ptr_init = 0, g_ptr_init_bad = 0;
unsigned g_ptr_min = 0xFFFF, g_ptr_max_top = 0;
std::map<uint16_t, std::set<uint16_t>> g_ptr_sites;   // store pc -> distinct pointer values

std::vector<uint8_t> read_file(const char* path) {
    std::ifstream file{std::filesystem::path{path}, std::ios::binary};

    if (!file) {
        std::fprintf(stderr, "stack_audit: cannot open %s\n", path);
        std::exit(1);
    }

    return std::vector<uint8_t>{std::istreambuf_iterator<char>(file),
                                std::istreambuf_iterator<char>()};
}

const char* tag_name(Tag t) {
    switch (t) {
        case T_RET_LOW: return "ret_lo";
        case T_RET_HIGH: return "ret_hi";
        case T_ACC: return "acc";
        default: return "unk";
    }
}

void sync_sp() {
    g_model_sp = static_cast<unsigned>((g_base_sp - g_sh.size()) & 0xFF);
}

void push(Tag t, uint8_t v) {
    g_sh.push_back(Ent{t, v});
    sync_sp();
}

uint8_t stack_addr(unsigned i) {
    return static_cast<uint8_t>((g_base_sp - i) & 0xFF);
}

}  // namespace

int main(int argc, char** argv) {
    if (argc < 4) {
        std::fprintf(stderr, "usage: %s <rom> <pads> <frames> [unused] [resets.bin]\n", argv[0]);
        return 1;
    }

    auto pads = read_file(argv[2]);
    std::vector<uint8_t> resets;

    if (argc > 5) resets = read_file(argv[5]);

    unsigned int frames = static_cast<unsigned int>(std::strtoul(argv[3], nullptr, 10));
    bool quiet = std::getenv("AUDIT_QUIET") != nullptr;

    NES nes{std::filesystem::path{argv[1]}};

    if (const char* fill_path = std::getenv("CYNES_FILL")) {
        auto fill = read_file(fill_path);

        if (fill.size() != 0x2800) {
            std::fprintf(stderr, "stack_audit: %s: expected 0x2800 fill bytes, got %zu\n",
                         fill_path, fill.size());
            return 1;
        }

        nes.trace_set_fill(std::vector<uint8_t>{fill.begin(), fill.begin() + 0x2000},
                           std::vector<uint8_t>{fill.begin() + 0x2000, fill.end()});
    }

    nes.ppu.trace_clear_frame_ready();

    bool first = true;
    bool resynced = false;   // shadow invalidated by an unexpected sp change

    auto run_one = [&](unsigned frame, uint64_t k) {
        auto st = nes.cpu.trace_state();
        uint8_t op = nes.read_cpu(st.pc);

        if (first) {
            // Trust the emulator's sp for the model origin (reset may already have pushed a frame).
            g_base_sp = st.sp;
            g_model_sp = st.sp;
            g_sh.clear();
            first = false;
        }

        unsigned sp = st.sp;
        if (sp < g_min_sp) g_min_sp = sp;
        if (sp > g_max_sp) g_max_sp = sp;

        bool is_jsr = op == 0x20, is_pha = op == 0x48, is_pla = op == 0x68;
        bool is_rts = op == 0x60, is_rti = op == 0x40, is_brk = op == 0x00;
        bool is_txs = op == 0x9A;   // `txs`: the only instruction that moves the anchor
        bool stackless_change = false;   // set when an interrupt frame is detected below
        long expect_rts_pc = -1;         // for `rts`: the pc the hardware must land on

        if (!is_jsr && !is_pha && !is_pla && !is_rts && !is_rti && !is_brk && !is_txs &&
            sp != g_model_sp) {
            // Not one of our handled stack opcodes: either an NMI/IRQ frame (3 pushes) or a desync.
            stackless_change = true;
        }

        // --- verification at instruction entry (before the opcode executes) ---
        if (is_pla || is_rts || is_rti) {
            unsigned need = is_rti ? 3 : (is_rts ? 2 : 1);

            if (g_sh.size() < need) {
                g_shadow_bad++;
                if (!quiet && g_hits++ < MAX_HITS) {
                    std::printf("VIOL kind=shadow f=%u k=%llu pc=%04X sp=%02X detail=underflow\n",
                                frame, static_cast<unsigned long long>(k), st.pc, sp);
                }
            } else {
                if (is_rts) {
                    const Ent& low = g_sh[g_sh.size() - 1];
                    const Ent& high = g_sh[g_sh.size() - 2];
                    bool ret_pair = low.tag == T_RET_LOW && high.tag == T_RET_HIGH;

                    if (ret_pair) {
                        g_rts_ret++;
                        expect_rts_pc = static_cast<long>(
                            (static_cast<unsigned>(low.val) |
                             (static_cast<unsigned>(high.val) << 8)) + 1);
                    } else {
                        g_rts_odd++;
                        unsigned word = static_cast<unsigned>(low.val) |
                                        (static_cast<unsigned>(high.val) << 8);
                        if (!quiet && g_hits++ < MAX_HITS) {
                            std::printf("VIOL kind=rts f=%u k=%llu pc=%04X sp=%02X "
                                        "detail=word=%04X,lo=%s,hi=%s\n",
                                        frame, static_cast<unsigned long long>(k), st.pc, sp,
                                        word, tag_name(low.tag), tag_name(high.tag));
                        }
                    }
                }

                for (unsigned j = 0; j < need; j++) {
                    const Ent& e = g_sh[g_sh.size() - 1 - j];

                    if (e.tag == T_UNKNOWN) continue;   // interrupt frame: value unknown

                    uint8_t real = nes.read_cpu(0x100 + stack_addr(g_sh.size() - 1 - j));

                    if (real != e.val) {
                        g_shadow_bad++;
                        if (!quiet && g_hits++ < MAX_HITS) {
                            std::printf("VIOL kind=shadow f=%u k=%llu pc=%04X sp=%02X "
                                        "detail=off=%u,shadow=%02X,real=%02X\n",
                                        frame, static_cast<unsigned long long>(k), st.pc, sp, j,
                                        e.val, real);
                        }
                        break;
                    }
                }
            }
        }

        // --- indirect store pointers (item 1: dominance, measured) ---
        if (op == 0x91 || op == 0x81) {
            uint8_t zp = nes.read_cpu(static_cast<uint16_t>(st.pc + 1));

            if (op == 0x81) zp = static_cast<uint8_t>(zp + st.x);
            uint16_t ptr = static_cast<uint16_t>(nes.read_cpu(zp) |
                                                (nes.read_cpu(static_cast<uint8_t>(zp + 1)) << 8));
            unsigned addr = ptr + st.y;
            g_ptr_total++;

            if (ptr < g_ptr_min) g_ptr_min = ptr;
            if (addr > g_ptr_max_top) g_ptr_max_top = addr;
            g_ptr_sites[st.pc].insert(ptr);

            // `InitializeMemory` ($90CC-$90E6) clears pages $07 down to $00 through this very
            // pointer pair ($06/$07), skipping only $0160-$01FF; those stores are the cold clear.
            bool init_clear = st.pc == 0x90DC;

            if (init_clear) {
                g_ptr_init++;

                // The skip logic must keep the reserved $0160-$01FF out of the clear.
                if (ptr > 0x0700 || addr > 0x07FF || (ptr == 0x0100 && st.y >= 0x60)) {
                    g_ptr_init_bad++;
                    if (!quiet && g_hits++ < MAX_HITS) {
                        std::printf("VIOL kind=init f=%u k=%llu pc=%04X sp=%02X "
                                    "detail=ptr=%04X,y=%02X,addr=%04X\n",
                                    frame, static_cast<unsigned long long>(k), st.pc, sp, ptr,
                                    st.y, addr);
                    }
                }
            } else if (ptr < 0x200 || addr > 0x7FF) {
                g_ptr_bad++;
                if (!quiet && g_hits++ < MAX_HITS) {
                    std::printf("VIOL kind=ptr f=%u k=%llu pc=%04X sp=%02X "
                                "detail=ptr=%04X,y=%02X,addr=%04X\n",
                                frame, static_cast<unsigned long long>(k), st.pc, sp, ptr, st.y,
                                addr);
                }
            }
        }

        // --- predict the stack effect, then execute ---
        if (is_jsr) {
            g_jsr++;
            unsigned ret = st.pc + 2;   // the 6502 pushes pc+2; `rts` adds 1 to land on pc+3
            push(T_RET_HIGH, static_cast<uint8_t>(ret >> 8));
            push(T_RET_LOW, static_cast<uint8_t>(ret & 0xFF));
        } else if (is_pha) {
            g_pha++;
            push(T_ACC, st.a);
        } else if (is_pla) {
            g_pla++;
            if (!g_sh.empty()) g_sh.pop_back();
            sync_sp();
        } else if (is_rts) {
            g_rts++;
            for (int j = 0; j < 2 && !g_sh.empty(); j++) g_sh.pop_back();
            sync_sp();
        } else if (is_rti) {
            g_rti++;
            for (int j = 0; j < 3 && !g_sh.empty(); j++) g_sh.pop_back();
            sync_sp();
        } else if (is_brk) {
            g_brk++;
            push(T_UNKNOWN, 0);
            push(T_UNKNOWN, 0);
            push(T_UNKNOWN, 0);
        }

        nes.cpu.tick();
        g_instr++;

        auto ns = nes.cpu.trace_state();

        if (expect_rts_pc >= 0) {
            if (ns.pc == static_cast<unsigned>(expect_rts_pc)) {
                g_rts_target_ok++;
            } else {
                g_rts_target_bad++;
                if (!quiet && g_hits++ < MAX_HITS) {
                    std::printf("VIOL kind=rtstarget f=%u k=%llu pc=%04X sp=%02X "
                                "detail=want=%04lX,got=%04X\n",
                                frame, static_cast<unsigned long long>(k), st.pc, sp,
                                expect_rts_pc, ns.pc);
                }
            }
        }

        if (is_txs) {
            // `txs` at $8009 sets sp := X ($FF); whatever lay above is no longer reachable, so
            // re-anchor the shadow instead of reporting the jump as a desync.
            g_base_sp = ns.sp;
            g_sh.clear();
            sync_sp();
            return;
        }

        unsigned expected = g_model_sp;

        if (ns.sp != expected) {
            if (ns.sp == static_cast<uint8_t>((expected - 3) & 0xFF)) {
                // An interrupt frame we did not predict (NMI): 3 pushes of unknown bytes.
                g_interrupts++;
                push(T_UNKNOWN, 0);
                push(T_UNKNOWN, 0);
                push(T_UNKNOWN, 0);
            } else {
                g_sp_bad++;
                if (!quiet && g_hits++ < MAX_HITS) {
                    std::printf("VIOL kind=sp f=%u k=%llu pc=%04X sp=%02X "
                                "detail=expected=%02X,got=%02X\n",
                                frame, static_cast<unsigned long long>(k), st.pc, sp, expected,
                                ns.sp);
                }
                // Hard resync: trust the hardware, assume the three most recent bytes are a frame
                // we cannot account for.
                g_sh.assign(static_cast<size_t>(3), Ent{T_UNKNOWN, 0});
                g_model_sp = ns.sp;
                resynced = true;
            }
        }

        (void)stackless_change;
    };

    // boot frame (labelled 0), then reset, then the movie
    nes.trace_set_controllers(0x0000);
    {
        uint64_t k = 0;

        while (!nes.ppu.is_frame_ready() && !nes.cpu.is_frozen()) {
            run_one(0, k++);
        }
    }

    nes.reset();
    first = true;

    long frozen_frame = -1;

    for (unsigned int frame = 0; frame < frames && frozen_frame < 0; frame++) {
        if (frame < resets.size() && resets[frame] != 0) {
            nes.reset();
            first = true;
            g_sh.clear();
            resynced = false;
        }

        uint16_t pad = frame < pads.size() ? pads[frame] : 0;
        nes.trace_set_controllers(pad);
        uint64_t k = 0;

        while (!nes.ppu.is_frame_ready()) {
            run_one(frame + 1, k++);

            if (nes.cpu.is_frozen()) {
                frozen_frame = static_cast<long>(frame);
                break;
            }
        }
    }

    std::printf("STACK frames=%u instr=%llu jsr=%llu rts=%llu rts_ret=%llu rts_odd=%llu "
                "rts_ok=%llu rts_target_bad=%llu "
                "rti=%llu pha=%llu pla=%llu brk=%llu interrupts=%llu sp_bad=%llu shadow_bad=%llu "
                "min_sp=%02X max_sp=%02X frozen_f=%ld\n",
                frames, static_cast<unsigned long long>(g_instr),
                static_cast<unsigned long long>(g_jsr), static_cast<unsigned long long>(g_rts),
                static_cast<unsigned long long>(g_rts_ret),
                static_cast<unsigned long long>(g_rts_odd),
                static_cast<unsigned long long>(g_rts_target_ok),
                static_cast<unsigned long long>(g_rts_target_bad),
                static_cast<unsigned long long>(g_rti), static_cast<unsigned long long>(g_pha),
                static_cast<unsigned long long>(g_pla), static_cast<unsigned long long>(g_brk),
                static_cast<unsigned long long>(g_interrupts),
                static_cast<unsigned long long>(g_sp_bad),
                static_cast<unsigned long long>(g_shadow_bad), g_min_sp, g_max_sp, frozen_frame);
    std::printf("PTR total=%llu bad=%llu init=%llu init_bad=%llu min_ptr=%04X max_top=%04X "
                "resynced=%d\n",
                static_cast<unsigned long long>(g_ptr_total),
                static_cast<unsigned long long>(g_ptr_bad),
                static_cast<unsigned long long>(g_ptr_init),
                static_cast<unsigned long long>(g_ptr_init_bad), g_ptr_min, g_ptr_max_top,
                resynced ? 1 : 0);

    for (const auto& [pc, ptrs] : g_ptr_sites) {
        std::printf("PTRSITE site=%04X n=%zu ptr=", pc, ptrs.size());
        size_t i = 0;

        for (uint16_t p : ptrs) {
            std::printf("%s%04X", i++ ? "," : "", p);
            if (i > 5) {
                std::printf(",..");
                break;
            }
        }

        std::printf("\n");
    }

    return 0;
}
