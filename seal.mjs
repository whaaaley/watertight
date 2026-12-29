// Asks watertight.wasm whether a WebAssembly file is sealed: node seal.mjs <file.wasm>
import { readFileSync } from 'node:fs'

const [file] = process.argv.slice(2)
if (!file) {
  console.error('usage: node seal.mjs <file.wasm>')
  process.exit(3)
}

// Node would end with 1, which means an import section here.
process.on('uncaughtException', (error) => {
  console.error(error.message)
  process.exit(3)
})

const program = readFileSync(new URL('build/watertight.wasm', import.meta.url))
const { instance } = await WebAssembly.instantiate(program, {})
const { memory, sealed } = instance.exports

const bytes = readFileSync(file)
const missing = bytes.length - memory.buffer.byteLength
if (missing > 0) memory.grow(Math.ceil(missing / 65536))
new Uint8Array(memory.buffer).set(bytes)

const answer = sealed(bytes.length)
console.log(['not a module', 'has an import section', 'sealed'][answer])
process.exit(2 - answer)
