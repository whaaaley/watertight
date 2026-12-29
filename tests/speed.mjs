// Has one of the two programs read a large module many times, for hyperfine: node tests/speed.mjs <text|rust|none> <small|large>
import { readFileSync } from 'node:fs'

const [program, sections] = process.argv.slice(2)
// A custom section whose size takes five bytes, or one of 4 KiB, over and over in 32 MiB.
const section = { small: [0, 0x81, 0x80, 0x80, 0x80, 0x00, 0], large: [0, 0x80, 0x20, ...new Array(4096).fill(0)] }[sections]
const count = Math.floor((32 << 20) / section.length)
const length = 8 + count * section.length
const path = program === 'rust' ? 'build/rust.wasm' : 'build/watertight.wasm'
const { instance } = await WebAssembly.instantiate(readFileSync(path), {})
const { memory, sealed, __heap_base } = instance.exports
memory.grow(1024)
const start = __heap_base?.value ?? 0
const bytes = new Uint8Array(memory.buffer, start, length)
bytes.set([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00])
bytes.fill(0, 8)
for (let at = 8; at < length; at += section.length) bytes.set(section.slice(0, 7), at)

const rounds = program === 'none' ? 0 : { small: 40, large: 40000 }[sections]
for (let round = 0; round < rounds; round++) {
  const answer = program === 'rust' ? sealed(start, length) : sealed(length)
  if (answer !== 2) throw new Error(`speed: ${program} says ${answer}`)
}
