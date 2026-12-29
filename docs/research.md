# Research

Read on December 29, 2026. This page says where the idea comes from, what others use, and what this project takes from it.

## The claim

The idea is that machine code is easier to verify than a programming language. The source that says so most directly is Amazon's [Trusting the bytes](https://www.amazon.science/blog/trusting-the-bytes-automated-formal-verification-at-the-machine-code-level) of December 16, 2026: "a model of the processor is in some ways simpler than a model of a full programming language", and "Binary-level reasoning takes the compiler out of the picture".

The same article limits the claim. Low-level details make the reasoning less accessible, each build needs its own proof, and it is "not yet clear how far it generalizes". When nobody reads a source language any more, "verification becomes the *sole* source of trust".

So the claim has two halves. The model is smaller and no compiler has to be trusted. The proof itself is not shorter: what changed is that language models now write it.

## Who does it, and with what

| Project | What it verifies | Prover |
| --- | --- | --- |
| [Trusting the bytes](https://www.amazon.science/blog/trusting-the-bytes-automated-formal-verification-at-the-machine-code-level), Amazon | ML-KEM and ML-DSA, compiled or written in assembly by a language model, on Arm and x86-64 | HOL Light with s2n-bignum |
| [Kraken](https://github.com/AeneasVerif/kraken), Lean FRO, Google and INRIA | x86-64 and AArch64 assembly | Lean |
| [FizzBuzz at the Frontier](https://kirancodes.me/posts/log-fizzbuzz-frontier.html) | a FizzBuzz of 1,053 lines of x86-64 written by agents | Lean, on Kraken |
| [NoCompiler](https://nocompiler.dev/) | agents' edits of RISC-V and Arm binaries | Lean |
| [Turtle](https://github.com/jspenger/turtle) and its [demo](https://github.com/jspenger/turtle-demo-1) | a write-ahead log in RISC-V assembly, written by a language model against a specification written by a person | Coq, with TLA inside it |

Turtle is the closest to the idea this project began with, and the first search missed it. A person writes the specification in TLA, a language model writes the assembly and the proof, and Coq checks the proof.
It uses TLA, the logic under TLA+, written inside Coq. It doesn't use the TLA+ language or its checker TLC. Its pages don't say that machine code is easier to verify: that claim is Amazon's. Its author says the hard part is a specification that is plainly right.

The other four pages don't mention TLA+.

## TLA+

TLA+ describes a design as a machine with states. Its checker, TLC, tries every state of a small version. It finds mistakes in a design fast and shows the steps that lead to them. It knows nothing of real instructions, and it proves nothing about sizes it didn't try.

## WebAssembly

- Its [specification](https://webassembly.github.io/spec/core/) is a formal one, written as reduction rules. A processor's manual isn't.
- Control flow is structured. A branch only goes to the end of a block or the start of a loop around it, so each loop has one place for its invariant.
- The stack and the locals are typed and lie outside memory. A write to memory can't change them, or a return address.
- Undefined behavior doesn't exist: a bad read is a trap.
- A module can only reach what it imports. One without imports can only compute.
- An engine still turns it into machine code, so the engine has to be trusted. Assembly doesn't have that gap.

## Ways to prove WebAssembly

| Way | For | Against |
| --- | --- | --- |
| [Talos](https://github.com/cajal-technologies/talos), Lean | the same definitions run a module and are reasoned about; it passes most of the official test suite; rules for loops and calls | the model is young and under the AGPL |
| [spectec-wp](https://github.com/sgraf812/spectec-wp), Lean | the model is generated from the official specification | the link to Talos covers straight-line code only |
| [Iris-Wasm](https://iris-project.org/pdfs/2023-pldi-iris-wasm.pdf), Rocq | modules linked with unknown code | long proofs: about 3,800 lines of Rocq for one example module |
| [Horn clauses](https://arxiv.org/pdf/2607.17220) | no annotations | a subset, with preliminary experiments |

## What this project does

1. TLA+ checks the design on small numbers, wraparound included.
2. The program is written directly as WebAssembly text, with no compiler in between.
3. Lean proves, on Talos's model, that each function gives the right answer for every input, always ends and never traps.
4. The same bytes run in two engines, against tests that also hold for the model.
