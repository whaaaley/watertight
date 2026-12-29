<h1 align="center">watertight</h1>

**Says whether a WebAssembly module is sealed: made of whole sections, none of them an import section.**

A module without an import section can compute and nothing else: it reads no file, opens no connection and calls no host function.
Watertight is itself such a module, written by hand in WebAssembly text.

It is an experiment on a question: is WebAssembly, like assembly, easier to verify formally than a programming language?

**The program is proven correct in Lean.** For every input that fits into memory, both functions end, never trap, change nothing and give the right answer.
The proof is about the program's text, on [Talos](https://github.com/cajal-technologies/talos)'s model of WebAssembly. [docs/trust.md](docs/trust.md) names what it takes for granted, such as the engine and the step from text to bytes.

## Quick start

It needs Linux on x86-64, Node and Java.

```sh
scripts/setup
scripts/check build
node seal.mjs build/watertight.wasm
# sealed
```

## Background

Projects that verify machine code say that a processor is simpler to model than a programming language, and that no compiler has to be trusted.
WebAssembly has a formal specification, structured control flow and a sandbox, and runs in more places than one processor's code.
[docs/research.md](docs/research.md) names the sources.

## Usage

`node seal.mjs <file.wasm>` prints one of three answers:

| Output | Exit code | Meaning |
| --- | --- | --- |
| `sealed` | 0 | whole sections, and none is an import section |
| `has an import section` | 1 | whole sections, and at least one is an import section |
| `not a module` | 2 | no header of version 1, or a section that is cut short |

Without a file it prints its usage and exits 3.

## What it does

The program, `wasm/watertight.wat`, exports its memory and two functions:

- `sealed(len)` reads the module in the first `len` bytes of memory and gives 2 for sealed, 1 for an import section and 0 for neither.
- `u32(pos, end)` reads one unsigned LEB128 number of at most 32 bits, and gives the number and the position after it, or 0 and 0.

It doesn't check that a module is valid, which an engine does before it runs one. An empty import section still counts as an import section.

## Project structure

```
wasm/watertight.wat   the program
seal.mjs              runs the program in Node on a file
spec/                 the design in TLA+, and a naive one that TLC must refuse
proofs/               the specification and the proofs in Lean; start with Watertight/Theorems.lean
tests/                examples in the official .wast form
docs/research.md      where the idea comes from and how others verify
docs/trust.md         what no proof here covers
scripts/setup         fetches the pinned tools into .tools/
scripts/check         runs the checks
.canon/               the project's rules, checked by canon
.canon-shared/        the rules shared with the sibling projects
.parity/              the files held identical with motto, a sibling project
.hooks/               the Git hooks
AGENTS.md             a link to this file, for coding agents
countersign.toml      the files only the maintainer may approve changes to
```

## Testing instructions

- `scripts/check lint` builds the program and checks the syntax of the scripts.
- `scripts/check design` has TLC try the design, and expects it to refuse the naive one.
- `scripts/check engines` runs the tests in wasmtime and Node.
- `scripts/check proofs` has Lean check the proofs, and refuses any axiom but Lean's own three. A change of the program breaks them.
- `scripts/check test` runs the three above.
- `scripts/check cov` finds an exported function that no test calls.
- `scripts/check decisions` runs [canon](https://github.com/whaaaley/canon) on the rules in `.canon/`.

## License

Watertight is released under the [MIT license](LICENSE), copyright 2026 Dustin Dowell.
[Talos](https://github.com/cajal-technologies/talos), the model the proofs use, is under the AGPL-3.0. Nothing of it is in the program.
