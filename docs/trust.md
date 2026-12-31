# What has to be trusted

A proof is about what it is stated about. This page names everything between the theorems and a real run that no proof covers.

## What the theorems say

They are `u32_correct` and `sealed_correct` in [proofs/Watertight/Theorems.lean](../proofs/Watertight/Theorems.lean). Both are about the text of [wasm/watertight.wat](../wasm/watertight.wat), and both ask that the bytes to read lie inside the memory. Their end is a 32-bit number, so a full memory of exactly 4 GiB is not covered. For every such memory a call ends, never traps, leaves the store as it was and gives the answer that [Spec.lean](../proofs/Watertight/Spec.lean) describes.

## What they rest on

- **The specification.** Spec.lean is short so that a person can compare it with the official binary format. It also says, in `take`, which bytes of the memory are meant. A mistake there would be proven faithfully, since the statements in proofs/Expected use the same definitions.
- **Talos's machine.** [Talos](https://github.com/cajal-technologies/talos) describes in Lean what each instruction does. Its authors run it against the official test suite. That is testing and not proof.
- **Talos's decoder.** It turns the program's text into the instructions the proof is about.
- **wasm-tools.** It turns the same text into the bytes that run. No proof links those bytes to the text.
- **Lean.** Its kernel checks each proof, with its own three axioms: `propext`, `Classical.choice` and `Quot.sound`. `scripts/check proofs` refuses any other.
- **Mathlib's prebuilt files.** `scripts/setup` downloads Mathlib already compiled, for the version the project pins, instead of compiling it here. Lean loads those files without checking their proofs again, so their source and the way to this computer are trusted. The downloaded tools, Lean among them, come from their projects' own releases. For all but Lean itself, which elan fetches, and Rust, which rustup fetches, `scripts/setup` checks the SHA-256.
- **The engine and the computer.** Wasmtime and the processor under it have to do what the specification says. The tests run in this one engine only.
- **The caller.** [host/cli.wat](../host/cli.wat) reads the file into memory through WASI, passes its length and prints the answer, and [scripts/seal](../scripts/seal) starts it. Both are tested and not proven. The program itself imports nothing.

## What sealed does not say

- It does not say that the module is valid. An engine checks that before it runs one.
- It does not say what the module does with its own memory, or whether it ends.
- A module whose import section is empty imports nothing and is still not called sealed.

## The Rust version

Its proof is about the source in [rust/src/lib.rs](../rust/src/lib.rs), and rests on other things than the one above.

- **Its specification**, [rust/src/spec.rs](../rust/src/spec.rs), written to match Spec.lean. No proof links the two.
- **Verus, its library and Z3.** Verus turns the source and the proof into questions for the solver Z3. Unlike Lean, no small kernel checks the answers again. `--no-cheating` refuses a step that is only assumed.
- **The Rust compiler and LLVM.** They turn the proven source into the bytes that run. No proof links those two. This is the Rust that the computer has, here 1.100.1, and the project doesn't pin it.
- **The Rust that Verus runs on.** It is a second one, 1.100.1 in `.tools/`. It comes through rustup, which checks it against Rust's own list. `scripts/setup` checks the SHA-256 of Verus's archive, but not of this.
- **The export.** One `unsafe` line turns the place and the count that the host passes into a slice, and Verus never sees it. The host has to pass a place other than 0 and a count under 2 GiB. The whole range has to lie inside the memory without wrapping around, in one piece set aside for it, with every byte written and none changed during the call.
- **The lines the compiler skips.** Verus reads the lines under `verus_keep_ghost` and the compiler doesn't, so they must hold proof only and nothing that changes the program.

## The optimized versions

[tests/optimized](../tests/optimized) and `scripts/check optimized` put the program through wasm-opt and LLVM, to measure what they bring. No proof covers what comes out. Each version only gives the same answers as the proven program on 746,932 small inputs, three of 32 MiB and 836 of one page, and leaves the input and the memory behind it as they were. Those of one page end where the memory of the WebAssembly versions and of the C program ends, so reading too far would stop them. Native Rust gets the same bytes as a slice from a larger buffer, where only Rust's own checks of each index keep it inside. That is testing and not proof, so a version could still be wrong on an input nobody tried. Nothing of it is shipped, and whoever runs one trusts these besides all of the above:

- **Binaryen's wasm-opt**, which rewrites the instructions.
- **The translator wasm2c**, from WABT, which turns the program into C, with the memory and the functions its C calls.
- **LLVM with clang**, which turns that C into WebAssembly again or into a native program.
- **Our own files around it.** [back.c](../tests/optimized/back.c) lays the C over the program's memory again, without a check of the bounds beyond the engine's. That only holds as long as clang needs no stack, because the stack would lie where the input does. [native.c](../tests/optimized/native.c) gives the native program its input.

The program as it is needs none of them. Its `u32` was written out in five steps by hand, and both proofs are about that text.

## The program proven in Verus

[rust/model](../rust/model) proves the program in WebAssembly text a second time, to compare the two provers. Nothing rests on it, since the proof in Lean covers the same. It trusts more than that one:

- **The model.** [machine.rs](../rust/model/machine.rs) says what each of the 17 instructions does that the program uses. It is ours, and no official test suite runs on it. `scripts/check model` runs it on 746,932 inputs and wants the answers that Wasmtime gives.
- **The translation.** [translate.rs](../rust/examples/translate.rs) turns each instruction into one call on the model, and a loop, an `if` and a branch into Rust's own. It knows only loops that start and go on with an empty stack, which the proof has to show. In Lean the machine runs the instructions themselves. The check holds the lines that are proven to what the translation makes of the file.
- **Verus, its library and Z3**, as for the Rust version.
