# The result

Written on December 29, 2026, about one program with two functions, proven three ways.

## The answer

The question was whether WebAssembly, like assembly, is easier to verify formally than a programming language.

**WebAssembly is easier to describe than a programming language, and hardly harder to prove.** It has a formal specification, a few hundred plain instructions and no jumps to arbitrary places, so a model of it can be tested against the official tests. A proof about its text needs no trust in a compiler. What is left to prove is the program itself, and there every index, wrap and bit has to be argued one by one.

The same program was proven three times: in WebAssembly text with Lean, in WebAssembly text with Verus, and in Rust with Verus. With the same prover, WebAssembly took 349 lines of proof and Rust 297, so the language makes a small difference. Lean first took 626 lines and, once rewritten for length, 296. So the effort spent on a proof counts for more lines than the language does, and Lean's lines hold about twice as much text. [Compared with Rust](#compared-with-rust) has the numbers.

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
| The statements of what is proven, with their last steps | 57 |
| The rest of the proofs, with the program's instructions written out | 366 |
| The same statements written a second time, for the check | 39 |

Without that second copy, it is about 9 lines of Lean for each line of the program. 67 of them, in Reader.lean, are about numbers and sections alone and hold for any program that reads them.

- **TLC** tries all 200,618 states of the design in about 6 seconds. It refuses the naive overflow check, with a section whose size wraps around to a place inside the module.
- **Lean** takes 72 seconds and 3.9 GB to check our own files, with Mathlib and Talos already built, on a 12-core computer that also did other work. More than half of it goes into proving that the program's text decodes to the instructions.
- **What TLA+ found:** nothing wrong with the design, and the one planted mistake.
- **What Lean found:** no mistake in the program. The first versions of the proofs failed three times, each time over the proof and never over the program. It refuses two copies of the program in which one comparison was changed.

## Compared with Rust

[rust/src/lib.rs](../rust/src/lib.rs) is the same program in Rust, proven with [Verus](https://github.com/verus-lang/verus). [rust/model](../rust/model) is the program in WebAssembly text, proven with Verus too. All three proofs use the same specification, definition for definition, and say that both functions give the right answer and end, for every input. They are not about the same thing:

- **Lean** proves calls of the WebAssembly functions on Talos's machine, which runs the instructions: they never trap and leave the whole store as it was.
- **Verus on WebAssembly** proves the same instructions as calls on a small machine of our own, with loops and branches turned into Rust's.
- **Verus on Rust** proves the Rust functions on a slice: every index is in bounds, no number overflows and nothing panics. That they write nothing follows from Rust's types and not from the proof. The export, which turns the host's place and count into a slice, is proven by neither. [trust.md](trust.md) says what it asks of the host.

### The proofs

| | WebAssembly, Lean | WebAssembly, Verus | Rust, Verus |
| --- | --- | --- | --- |
| Lines of program | 51 | 51 | 77 |
| Lines of specification | 38 | 52 | 52 |
| Lines of proof about this program | 296 | 349 | 297 |
| The same in thousands of characters | 17.5 | 11.0 | 9.3 |
| Lines any program could use | 76 | 271 | 0 |
| The program written out again | 51 | 151, by a translator | 0 |
| Checking our own proof files | 72 s, 3.9 GB | 9 s, 0.4 GB | 2 s, 0.4 GB |
| Trusted between the proof and the bytes | wasm-tools | our model and translator, and wasm-tools | the Rust compiler with LLVM |

- **The language** accounts for 52 lines, WebAssembly against Rust with the same prover.
- **The prover** shows in the amount of text more than in the lines. Verus hands most steps to a solver, and Lean wants more of them written out: 17.5 thousand characters against 11.0 for the same program.
- **The effort** matters as much. Lean's proof was 626 lines and 28.0 thousand characters before it was rewritten to be short, with a tactic that steps through the program by itself and with `grind` for the facts about numbers and sections. The statements, the axioms and the program stayed as they were. Its longest line didn't grow, but the average one did, from 45 characters to 59. Seventeen lines on what a run is moved to those any program could use. Neither proof in Verus was rewritten that way.
- **The cost of that** is trust. Lean's small kernel checks every step, and Verus's solver is believed.
- **Lines** are counted without blank ones. Those of the Rust program include its export for WebAssembly, and those of the proofs include the statements and what stands between the lines of the program. The 271 lines are the model of WebAssembly. Lean has its model from Talos, whose lines aren't counted, and needs 76 to work with it.
- **Checking** is `lake build` with our own files not built yet, or one run of Verus. Mathlib, Talos and Verus's own library were built before. Of Lean's 72 seconds, 39 go into proving that the program's text decodes to the instructions, which Verus has no match for.
- **An unfair order.** Lean came first, Rust second and the model last, each with what the ones before had taught.
- **Checked alike.** The checks refuse the same two wrong copies on each side, and hold each proof to statements written apart from it. All versions give the same answers on 700,158 inputs.

### The programs

| | WebAssembly text | Rust as WebAssembly | Rust as a native program |
| --- | --- | --- | --- |
| Size when built, without names | 287 bytes | 492 bytes | not compared |
| 40 passes over 32 MiB of 7-byte sections | 2.00 s ± 0.13 | 1.99 s ± 0.10 | 1.25 s ± 0.19 |
| 40,000 passes over 32 MiB of 4 KiB sections | 4.43 s ± 0.41 | 4.30 s ± 0.18 | 4.07 s ± 0.09 |
| Longest input | just under 4 GiB | just under 2 GiB | what the computer holds |

- **As WebAssembly** the two are equally fast, within the noise.
- **As a native program** Rust is about 1.6 times as fast on tiny sections, where the work is reading numbers. On larger ones, where it is jumping through memory, it is ahead by less than a tenth. These runs don't say why. The native program starts by itself and calls Rust on a slice, while the other two start in Wasmtime, which compiles them first and calls `sealed` from a second module.
- **Timed** with `scripts/check speed`, hyperfine over 20 runs each, whole commands: the first two in Wasmtime 52, the native one on its own. Starting and laying out the input takes 0.01 to 0.04 seconds of each.
- **Size** is 492 bytes at the Rust compiler's highest level for speed and 478 at the one for size. Without its second export, `u32`, the program in text has 281.
- **What the proof cost the Rust program.** Two short forms had to be written out, 12 lines more, since what Verus knows of Rust's library didn't carry the proof through them: `bytes.get(pos)?` and the header compared with `starts_with`. The second alone took the built program from 333 to 492 bytes.
- **What the compiler left out.** The Rust program as WebAssembly has no panic in it. That is the compiler's own finding, apart from the proof.

## What this can't show

- **Whether it holds for other programs.** One small program was proven three ways, by one author.
- **How it grows.** The program has two loops, reads memory and never writes it. Programs that write have to prove what they leave alone, and nothing here says what that costs.
- **Whether a person would find it easy.** A language model did the work.
- **Anything about the engine** or the other parts named in [trust.md](trust.md).
