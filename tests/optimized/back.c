// Takes the C that wasm2c wrote of the program back to WebAssembly, for `scripts/check optimized`.
// The memory lies at address 0 and is as large as it can be, so clang sees plain loads and the engine does the bounds checks, as before.
#include "program.c"

static const w2c_watertight whole = {.w2c_memory = {.data = 0, .size = 1ull << 32}};

__attribute__((export_name("sealed"))) u32 sealed(u32 len) {
  return w2c_watertight_sealed((w2c_watertight *)&whole, len);
}

void wasm_rt_trap(wasm_rt_trap_t code) { __builtin_trap(); }
