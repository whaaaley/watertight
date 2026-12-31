// The program in text as a native program, through wasm2c and clang. It does what tests/speed.wat and tests/batch.wat do.
// native <small|large> <rounds>, or native <answers|edge> < inputs
#include "program.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static w2c_watertight program;

static void grow(unsigned pages) {
  if (wasm_rt_grow_memory(&program.w2c_memory, pages) == (unsigned)-1) abort();
}

static int untouched(unsigned long at, unsigned long end) {
  while (at < end && program.w2c_memory.data[at] == 0xa5) at++;
  return at == end;
}

// Stops at an answer that is none of the three, and when any byte of the memory isn't as it was. Those that aren't input hold 0xa5.
static int answers(void) {
  static unsigned char input[40 << 20];
  unsigned len;
  grow(1024);
  memset(program.w2c_memory.data, 0xa5, program.w2c_memory.size);
  while (fread(&len, sizeof len, 1, stdin) == 1) {
    if (len > sizeof input || fread(input, 1, len, stdin) != len) return 1;
    memcpy(program.w2c_memory.data, input, len);
    unsigned verdict = w2c_watertight_sealed(&program, len);
    // The next input may lie over what was changed close behind this one. What lies further is looked at in the end.
    if (verdict > 2 || memcmp(program.w2c_memory.data, input, len) || !untouched(len, len + 1024ul)) return 1;
    memset(program.w2c_memory.data, 0xa5, len);
    putchar('0' + (int)verdict);
  }
  return !untouched(0, program.w2c_memory.size);
}

// Each input fills the memory to its end, so reading one byte too many stops the program.
static int edge(void) {
  static unsigned char input[65536];
  unsigned len;
  while (fread(&len, sizeof len, 1, stdin) == 1) {
    if (len != sizeof input || len != program.w2c_memory.size || fread(input, 1, len, stdin) != len) return 1;
    memcpy(program.w2c_memory.data, input, len);
    unsigned verdict = w2c_watertight_sealed(&program, len);
    if (verdict > 2 || memcmp(program.w2c_memory.data, input, len)) return 1;
    putchar('0' + (int)verdict);
  }
  return 0;
}

static int speed(const unsigned char *section, unsigned size, unsigned rounds) {
  unsigned count = (32u << 20) / size, len = 8 + count * size;
  grow(1024);
  memcpy(program.w2c_memory.data, "\0asm\1\0\0\0", 8);
  for (unsigned at = 8; at < len; at += size) memcpy(program.w2c_memory.data + at, section, size);
  while (rounds--) {
    if (w2c_watertight_sealed(&program, len) != 2) return 1;
  }
  return 0;
}

int main(int count, char **arguments) {
  static const unsigned char small[7] = {0, 0x81, 0x80, 0x80, 0x80, 0, 0};
  static const unsigned char large[4099] = {0, 0x80, 0x20};
  wasm_rt_init();
  wasm2c_watertight_instantiate(&program);
  if (count == 2 && !strcmp(arguments[1], "answers")) return answers();
  if (count == 2 && !strcmp(arguments[1], "edge")) return edge();
  if (count == 3 && !strcmp(arguments[1], "small")) return speed(small, sizeof small, atoi(arguments[2]));
  if (count == 3 && !strcmp(arguments[1], "large")) return speed(large, sizeof large, atoi(arguments[2]));
  return 2;
}
