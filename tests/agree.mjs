// Runs the program in WebAssembly text and the one in Rust over the same inputs, and stops at the first difference.
import { readFileSync } from 'node:fs'

async function load(path) {
  const { instance } = await WebAssembly.instantiate(readFileSync(path), {})
  return instance.exports
}

const text = await load('build/watertight.wasm')
const rust = await load('build/rust.wasm')
const start = rust.__heap_base.value
rust.memory.grow(1)
const textBytes = new Uint8Array(text.memory.buffer)
const rustBytes = new Uint8Array(rust.memory.buffer, start)
const answers = [0, 0, 0]

function compare(bytes) {
  textBytes.set(bytes)
  rustBytes.set(bytes)
  const wanted = text.sealed(bytes.length)
  const found = rust.sealed(start, bytes.length)
  if (wanted !== found) throw new Error(`agree: text says ${wanted} and Rust ${found} on ${Buffer.from(bytes).toString('hex')}`)
  answers[wanted] += 1
}

const header = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]
const telling = [0x00, 0x01, 0x02, 0x03, 0x0f, 0x10, 0x7f, 0x80, 0xff]

// Every string of up to six of the telling bytes after a header, so numbers of five bytes and the byte after them too.
function grow(bytes, left) {
  compare(bytes)
  if (left > 0) for (const byte of telling) grow([...bytes, byte], left - 1)
}
grow(header, 6)

// The program's own bytes, cut short at each place and with each byte set to each value.
const own = [...readFileSync('build/watertight.wasm')]
for (let cut = 0; cut <= own.length; cut++) compare(own.slice(0, cut))
for (let place = 0; place < own.length; place++) {
  const changed = [...own]
  for (let byte = 0; byte < 256; byte++) {
    changed[place] = byte
    compare(changed)
  }
}

if (answers.includes(0)) throw new Error(`agree: an answer never came up: ${answers}`)
console.log(`agree: the same answer on ${answers[0] + answers[1] + answers[2]} inputs: ${answers[0]} not a module, ${answers[1]} with an import section, ${answers[2]} sealed`)
