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
- **Mathlib's prebuilt files.** `scripts/setup` downloads Mathlib already compiled, for the version the project pins, instead of compiling it here. Lean loads those files without checking their proofs again, so their source and the way to this computer are trusted. The downloaded tools, Lean among them, come from their projects' own releases. For all but Lean itself, which elan fetches, `scripts/setup` checks the SHA-256.
- **The engine and the computer.** Wasmtime, Node and the processor under them have to do what the specification says.
- **The caller.** [seal.mjs](../seal.mjs) puts the file into memory, passes its length and prints the answer. It is tested and not proven.

## What sealed does not say

- It does not say that the module is valid. An engine checks that before it runs one.
- It does not say what the module does with its own memory, or whether it ends.
- A module whose import section is empty imports nothing and is still not called sealed.
