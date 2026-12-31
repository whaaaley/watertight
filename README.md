<h1 align="center">watertight</h1>

**Says whether a WebAssembly module is sealed: whole sections, none for imports.**

A module without an import section can compute and nothing else: it reads no file, opens no connection and calls no host function.
Watertight is itself such a module, written directly as WebAssembly text, with no compiler in between.

It is an experiment: is WebAssembly, like assembly, easier to verify formally than a programming language?

**The program is proven correct in Lean.** For every input that lies inside the memory and whose end is a 32-bit number, so just under 4 GiB at most, both functions end, never trap, change nothing and give the right answer.
The proof is about the program's text, on [Talos](https://github.com/cajal-technologies/talos)'s model of WebAssembly. [docs/trust.md](docs/trust.md) names what it takes for granted, such as the engine and the step from text to bytes.

## Quick start

It needs Linux on x86-64, Java and rustup, with the target `wasm32-unknown-unknown`.

```sh
scripts/setup
scripts/check build
scripts/seal build/watertight.wasm
# sealed
```

## Background

Projects that verify machine code say that a processor is simpler to model than a programming language, and that no compiler has to be trusted.
WebAssembly has a formal specification, structured control flow and a sandbox, and runs in more places than one processor's code.
[docs/research.md](docs/research.md) names the sources.
[docs/result.md](docs/result.md) says what came out of the experiment, with the same program in Rust measured beside it.

## Usage

`scripts/seal <file.wasm>` prints one of three answers:

```
Output                 Exit  Meaning
sealed                 0     whole sections, and none is an import section
has an import section  1     whole sections, and at least one is an import section
not a module           2     no header of version 1, a section cut short, or a wrong size
```

A wrong size is a section size that is no right 32-bit number.
Without a file it prints its usage, and for one it can't read the reason. Both exit 3, so neither is taken for an answer.

## What it does

The program, `wasm/watertight.wat`, exports its memory and two functions:

- `sealed(len)` reads the module in the first `len` bytes of memory and gives 2 if it is sealed, 1 if it has an import section and 0 if it is not a module.
- `u32(pos, end)` reads one unsigned LEB128 number of at most 32 bits, and gives the number and the position after it, or 0 and 0 where there is no such number.

It doesn't check that a module is valid, which an engine does before it runs one. An empty import section still counts as an import section.

## Performance

The proven program is about as fast as Rust compiled to a native program, and faster than Rust as WebAssembly.
It got there by one change, made by hand and proven again: `u32` reads its five bytes in five written-out steps instead of a loop. In the charts, `Text` is the program now and `Loop` is the one before. Both are blue, and Rust is gray.

Neither wasm-opt nor LLVM made the loop faster on tiny sections. They do take 11 to 20 percent off the program as it is now, but no proof covers what they write, so it isn't shipped.
The Rust version still has its loop. [docs/result.md](docs/result.md#optimized) has every version and what the runs can't show.

### Time

<img src="assets/results-time.svg" width="100%" alt="Time of each version for 20 passes over 32 MiB of tiny sections">

Each version reads 32 MiB of 7-byte sections 20 times. Time is a whole command with its start, the median of 20 runs. The two groups have scales of their own.

### Memory

<img src="assets/results-memory.svg" width="100%" alt="Peak memory of each version with 32 MiB of input">

32 MiB of each bar is the input itself, and Wasmtime takes most of the rest. Native Rust shows more because its timing program copies the input once while it builds it.

### Size

<img src="assets/results-size.svg" width="100%" alt="Size of each version's WebAssembly module in bytes">

Sizes are without names and without the export of `u32`, which only the proofs and tests need. The native programs hold their timing code and libraries too, so they are left out.

## Project structure

```
wasm/watertight.wat   the program
host/cli.wat          reads a file and prints the answer, outside the sealed program
spec/                 the design in TLA+, and a naive one that TLC must refuse
proofs/               the specification and the proofs in Lean
rust/                 the same program in Rust, proven with Verus, and wasm/'s as a model
tests/                examples in the official .wast form, and comparisons of the versions
results.json          time, memory and size of every version, measured
charts.json           what the charts show of it, drawn by stave
assets/               the three charts
docs/research.md      where the idea comes from and how others verify
docs/trust.md         what no proof here covers
docs/result.md        what came out of the experiment
scripts/setup         fetches the pinned tools into .tools/
scripts/seal          runs the program in Wasmtime on a file
scripts/check         runs the checks
.github/workflows/    the checks on GitHub, and the release they lead to
.canon/               the project's rules, checked by canon
.canon-shared/        the rules shared with the sibling projects
.parity/              the files held identical with motto, a sibling project
.hooks/               the Git hooks
AGENTS.md             a link to this file, for coding agents
CLAUDE.md             the same link, for Claude Code
countersign.toml      the files only the maintainer may approve changes to
```

To read what is proven, start with [proofs/Watertight/Theorems.lean](proofs/Watertight/Theorems.lean).

## Testing instructions

Run each check from the repository's root:

```sh
scripts/check lint        # builds the program, checks the scripts' syntax and the file names
scripts/check design      # tries the design in TLA+, and a naive one that must fail
scripts/check engines     # runs the tests in Wasmtime
scripts/check proofs      # has Lean check the proofs
scripts/check rust        # tests the Rust version and compares its answers
scripts/check verus       # has Verus check the proofs of the Rust version
scripts/check model       # has Verus check the program on a small model of WebAssembly
scripts/check test        # runs the six above
scripts/check optimized   # holds what wasm-opt and LLVM make of the program to its answers
scripts/check speed       # times every version, with hyperfine, into results.json
scripts/check charts      # puts results.json into the charts and draws them, with stave
scripts/check cov         # finds an exported function that no test holds to a result
scripts/check decisions   # runs canon on the rules in .canon/
```

`optimized` and `speed` need `scripts/setup optimizers` first, which fetches wasm-opt, wasm2c and clang.

`proofs` also holds each theorem to what `proofs/Expected` says it has to say, refuses any axiom but Lean's own three, and expects Lean to refuse two wrong copies of the program.
It takes a few minutes and about 4 GB of memory.
[Dogtag](https://github.com/whaaaley/dogtag) has to be installed for `lint`, and [canon](https://github.com/whaaaley/canon) for `decisions`.

## Code style

The program is written directly as WebAssembly text, indented by two spaces, with a comment only where the instructions don't say why.
The proofs are written in Lean 4 with Mathlib.
A commit message is one [Conventional Commits](https://www.conventionalcommits.org/) line, which the hook in `.hooks/` checks.

## License

Watertight is released under the [MIT license](LICENSE), copyright 2026 Dustin Dowell.
[Talos](https://github.com/cajal-technologies/talos), the model the proofs use, is under the AGPL-3.0. Nothing of it is in the program.
