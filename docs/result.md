# The result

Written on December 29, 2026, about one program with two functions.

## The answer

The question was whether WebAssembly, like assembly, is easier to verify formally than a programming language.

**The machine is easier to describe. The program is easier to prove in Rust.** WebAssembly has a formal specification, a few hundred plain instructions and no jumps to arbitrary places, so a model of it can be tested against the official tests. A proof about its text needs no trust in a compiler. What is left to prove is the program itself, and there every index, wrap and bit has to be argued one by one.

The same program in Rust took less than half as many lines of proof, and its check takes 2 seconds in place of about 80. The price is trust: the proof in Rust ends at the source, while the one in Lean goes on to the instructions. The compiler that turns the Rust source into WebAssembly is believed. [Compared with Rust](#compared-with-rust) has the numbers.

Two things went better than expected:

- **A proven function is a building block.** The proof about `sealed` uses only the statement about `u32`, and nothing of its proof.
- **The specification stays small.** It says what a number and a section are in two definitions, close to the official grammar, and knows nothing of the program.

One thing makes it practical at all: a language model wrote the program, the specification and the proofs. Lean checks the proofs, so it doesn't matter who wrote them. A person still has to read the specification and the theorems.

## The numbers

Lines are counted without blank ones.

| What | Lines |
| --- | --- |
| The program, 398 bytes when built | 51 |
| The design in TLA+ | 74 |
| The specification in Lean | 38 |
| The statements of what is proven, with their last steps | 92 |
| The rest of the proofs | 662 |
| The same statements written a second time, for the check | 39 |

Without that second copy, it is about 15 lines of Lean for each line of the program. About 150 of them, in Reader.lean, are about numbers and sections alone and hold for any program that reads them.

- **TLC** tries all 200,618 states of the design in about 6 seconds. It refuses the naive overflow check, with a section whose size wraps around to a place inside the module.
- **Lean** takes 72 to 123 seconds and 3.9 GB to check our own files, with Mathlib and Talos already built, on a 12-core computer that also did other work. About two thirds of it go into proving that the program's text decodes to the instructions.
- **What TLA+ found:** nothing wrong with the design, and the one planted mistake.
- **What Lean found:** no mistake in the program. The first versions of the proofs failed three times, each time over the proof and never over the program. It refuses two copies of the program in which one comparison was changed.

## Compared with Rust

[rust/src/lib.rs](../rust/src/lib.rs) is the same program in Rust, proven with [Verus](https://github.com/verus-lang/verus) against the same specification, definition for definition. Both proofs say that both functions give the right answer and end, for every input. They are not about the same thing:

- **Lean** proves calls of the WebAssembly functions on Talos's machine: they never trap and leave the whole store as it was.
- **Verus** proves the Rust functions on a slice: every index is in bounds, no number overflows and nothing panics. That they write nothing follows from Rust's types and not from the proof.
- **The Rust export**, which turns the host's place and count into a slice, is proven by neither. [trust.md](trust.md) says what it asks of the host.

| | WebAssembly text and Lean | Rust and Verus |
| --- | --- | --- |
| Lines of program | 51 | 77 |
| Lines of specification | 38 | 52 |
| Lines of proof, with the statements | 754 | 297 |
| Specification and proof for each line of program | about 16 | about 5 |
| Checking our own proof files | 72 s and 87 s, 3.9 GB | 2 s, 0.4 GB |
| Of that, tying the text to the instructions | 58 s of the 87 | not done |
| Size when built, without names | 287 bytes | 492 bytes |
| 40 passes over 32 MiB of tiny sections | 2.17 s ± 0.39 | 2.18 s ± 0.34 |
| Longest input | just under 4 GiB | just under 2 GiB |
| Trusted between the proof and the bytes | wasm-tools | the Rust compiler with LLVM |

- **Lines** are counted without blank ones. Those of the Rust program include its export for WebAssembly, and those of its proof include what stands between the lines of the program.
- **Checking** is `lake build` with our own files not built yet, and one run of Verus. Mathlib, Talos and Verus's own library were built before. Even without the step that Verus has no match for, Lean takes about 29 seconds.
- **Speed** is the same within the noise, over 30 runs each with hyperfine. About 0.38 seconds of both is Node starting and laying out the input.
- **Size** is 492 bytes at the compiler's highest level for speed and 478 at the one for size. Without its second export, `u32`, the program in text has 281.
- **What the types save.** A shared slice can't be written to and carries its length, so the proof says nothing of memory that stays as it was. That each index lies inside still had to be proven, with what holds in each round of both loops.
- **What the compiler left out.** The built program has no panic in it. That is the compiler's own finding, apart from the proof.
- **What the proof cost the program.** Two short forms had to be written out, 12 lines more, since what Verus knows of Rust's library didn't carry the proof through them: `bytes.get(pos)?` and the header compared with `starts_with`. The second alone took the built program from 333 to 492 bytes.
- **Same answers.** `scripts/check rust` runs both over 700,158 inputs. `scripts/check verus` refuses the same two wrong copies as Lean does, and holds the proofs to statements written apart from them.
- **An unfair advantage.** The Rust version came second, when the design and the shape of the proof were already known.

## What this can't show

- **How much of the difference is the language.** The two sides differ in the prover too: Verus hands most steps to a solver, and Lean wants them written out. Nothing here tells the two apart.
- **How it grows.** The program has two loops, reads memory and never writes it. Programs that write have to prove what they leave alone, and nothing here says what that costs.
- **Whether a person would find it easy.** A language model did the work.
- **Whether it is fast** next to other programs. It was timed against its own Rust version only.
- **Anything about the engine** or the other parts named in [trust.md](trust.md).
