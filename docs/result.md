# The result

Written on December 29, 2026, about one program with two functions, proven three ways. On December 30 optimizers were tried on it, and one change was taken over and proven again.

## The answer

The question was whether WebAssembly, like assembly, is easier to verify formally than a programming language.

**WebAssembly is easier to describe than a programming language, and hardly harder to prove.** It has a formal specification, a few hundred plain instructions and no jumps to arbitrary places, so a model of it can be tested against the official tests. A proof about its text needs no trust in a compiler. What is left to prove is the program itself, and there every index, wrap and bit has to be argued one by one.

The same program, with its first form of `u32`, was proven three times: in WebAssembly text with Lean, in WebAssembly text with Verus, and in Rust with Verus. With the same prover, WebAssembly took 349 lines of proof and Rust 297, so the language makes a small difference. Lean first took 626 lines and, once rewritten for length, 296. So the effort spent on a proof counts for more lines than the language does, and Lean's lines hold about twice as much text. [Compared with Rust](#compared-with-rust) has the numbers.

**Optimizers don't explain why Rust was faster.** Neither wasm-opt nor LLVM made the first text faster at reading numbers. Most of native Rust's lead went away once the same text became a native program through LLVM. One loop written out by hand and proven again made the text about as fast as native Rust. [Optimized](#optimized) has the numbers.

Two things went better than expected:

- **A proven function is a building block.** The proof about `sealed` uses only the statement about `u32`, and nothing of its proof.
- **The specification stays small.** It says what a number and a section are in two definitions, close to the official grammar, and knows nothing of the program.

One thing makes it practical at all: a language model wrote the program, the specification and the proofs. Lean checks the proofs, so it doesn't matter who wrote them. A person still has to read the specification and the theorems.

## The numbers

Lines are counted without blank ones.

| What | Lines |
| --- | --- |
| The program, 580 bytes when built | 85 |
| The design in TLA+ | 74 |
| The specification in Lean | 38 |
| The statements of what is proven, with their last steps | 57 |
| The rest of the proofs, with the program's instructions written out | 389 |
| The same statements written a second time, for the check | 39 |

Without that second copy, it is about 6 lines of Lean for each line of the program. 67 of them, in Reader.lean, are about numbers and sections alone and hold for any program that reads them.

- **TLC** tries all 200,618 states of the design in about 6 seconds. It refuses the naive overflow check, with a section whose size wraps around to a place inside the module.
- **Lean** takes 77 seconds to check our own files, with Mathlib and Talos already built, on a 12-core computer that also did other work. More than half of it goes into proving that the program's text decodes to the instructions.
- **What TLA+ found:** nothing wrong with the design, and the one planted mistake.
- **What Lean found:** no mistake in the program. The first versions of the proofs failed three times, each time over the proof and never over the program. It refuses two copies of the program in which one comparison was changed.

## Compared with Rust

[rust/src/lib.rs](../rust/src/lib.rs) is the same program in Rust, proven with [Verus](https://github.com/verus-lang/verus). [rust/model](../rust/model) is the program in WebAssembly text, proven with Verus too. All three proofs use the same specification, definition for definition, and say that both functions give the right answer and end, for every input. They are not about the same thing:

- **Lean** proves calls of the WebAssembly functions on Talos's machine, which runs the instructions: they never trap and leave the whole store as it was.
- **Verus on WebAssembly** proves the same instructions as calls on a small machine of our own, with loops and branches turned into Rust's.
- **Verus on Rust** proves the Rust functions on a slice: every index is in bounds, no number overflows and nothing panics. That they write nothing follows from Rust's types and not from the proof. The export, which turns the host's place and count into a slice, is proven by neither. [trust.md](trust.md) says what it asks of the host.

### The proofs

This part compares the programs as they were first proven, with `u32` as a loop in all three, at commit 16988b7. [Optimized](#optimized) says what changed since.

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
- **Checked alike.** The checks refuse the same two wrong copies on each side, and hold each proof to statements written apart from it. All versions give the same answers on 700,158 inputs, and on 746,932 since the inputs grew.

### The programs

Every number here is in [results.json](../results.json), written by `scripts/check speed`. Small is 20 passes over 32 MiB of 7-byte sections, where the work is reading numbers. Large is 10,000 passes over 32 MiB of 4 KiB sections, where it is jumping through memory. Times are the median of 20 runs, with the fastest and the slowest behind it.

| | Size | Small | Large |
| --- | --- | --- | --- |
| The text as it was, with a loop, in Wasmtime | 281 bytes | 895 ms (844 to 1,311) | 1,092 ms (969 to 1,459) |
| The text as it is now, in Wasmtime | 478 bytes | 566 ms (526 to 791) | 956 ms (902 to 1,405) |
| Rust as WebAssembly, in Wasmtime | 492 bytes | 885 ms (835 to 1,075) | 1,410 ms (1,075 to 1,541) |
| Rust as a native program | not compared | 607 ms (562 to 756) | 1,234 ms (978 to 1,492) |

- **As WebAssembly** the text with its loop and Rust are about equally fast. The text as it is now needs about two thirds of their time on small sections.
- **As a native program** Rust is about one and a half times as fast as the text was with its loop, and about as fast as the text is now.
- **On large sections** the text as it is now took 22 percent less time than native Rust and 32 percent less than Rust as WebAssembly. In the run before, these were 7 and 9 percent, and the times of single runs lie far apart here. So the text was ahead both times, and by how much isn't settled.
- **Not an equal contest any more.** The five written-out steps went into the text only. What they would bring in Rust's source wasn't tried.
- **What a time holds.** It is that of the whole command with its start, 16 to 33 ms. Wasmtime ran modules it had compiled ahead, so compiling isn't in it.
- **How steady it is.** The whole measurement was run five times, four of them on the evening of December 30 as the checks around it grew stricter, and the last on December 31. Only the last one is kept. From one to the next the medians moved by up to an eighth on small sections, and on large ones by up to a third. Smaller differences than that mean little unless every run showed them.
- **The longest input** is just under 4 GiB for the text, just under 2 GiB for Rust as WebAssembly, and what the computer holds for native Rust.
- **Memory** is 47 to 50 MiB in Wasmtime and 66 MiB for native Rust, whose timing program holds the input twice while it builds it. 32 MiB of each is the input.
- **Size** is without names and without the export `u32`, which only the proofs and the tests use.
- **What the proof cost the Rust program.** Two short forms had to be written out, 12 lines more, since what Verus knows of Rust's library didn't carry the proof through them: `bytes.get(pos)?` and the header compared with `starts_with`. The second alone took the built program from 333 to 492 bytes.
- **What the compiler left out.** The Rust program as WebAssembly has no panic in it. That is the compiler's own finding, apart from the proof.

## Optimized

Rust goes through LLVM's optimizations, and text written by hand goes through none. So the question was whether that explains the differences in speed and size. For the most part it doesn't.

These are the same programs after wasm-opt, and after LLVM, which gets them as C from wasm2c. Small sections again, in Wasmtime unless it says native:

| | The text with a loop | The text as it is now | Rust |
| --- | --- | --- | --- |
| As written | 895 ms, 281 bytes | 566 ms, 478 bytes | 885 ms, 492 bytes |
| wasm-opt -O3 | 1,001 ms, 285 bytes | 480 ms, 404 bytes | 804 ms, 428 bytes |
| wasm-opt -O4 | 929 ms, 277 bytes | 501 ms, 404 bytes | 799 ms, 428 bytes |
| wasm-opt -Oz | 1,021 ms, 285 bytes | 471 ms, 404 bytes | 797 ms, 428 bytes |
| LLVM | 997 ms, 351 bytes | 453 ms, 433 bytes | it is built by LLVM |
| LLVM, then wasm-opt | 1,223 ms, 312 bytes | 476 ms, 376 bytes | not run |
| As written, functions put together by Wasmtime | 986 ms | 521 ms | 772 ms |
| Native, through LLVM | 602 ms | 514 ms | 607 ms |

- **The size** never spoke for Rust. The text with a loop was the smallest from the start, and no optimizer took more than 4 bytes off it.
- **The speed of the loop** didn't get better with any optimizer on small sections, and with both in a row it got worse. On large ones none of them changed it beyond the noise, and both in a row made it worse there too.
- **The native lead** came mostly from the way to machine code. The same text with its loop takes 895 ms through Wasmtime's compiler, and 602 ms through wasm2c and LLVM. Native Rust takes 607 ms. Starting and filling the memory differ too, but take only 23 and 16 ms of it, as the runs without any pass show. How much of the rest is the compiler and how much the C in between, these runs don't say.
- **What helped** is writing the loop in `u32` out as five steps. None of the optimizers did that here, and the native program that LLVM made still has the loop too. It was taken over by hand, for 197 bytes more.
- **What the optimizers add after that** is 11 to 20 percent less time on small sections, and 45 to 102 bytes. Binaryen's wasm-opt puts `u32` into `sealed`, which saves a call for each section. Wasmtime can do the same itself with `-C inlining=y`, which leaves the proven text as it is and brings 8 percent. On large sections none of it helped.
- **Rust as WebAssembly** gets 9 to 10 percent faster with wasm-opt and 64 bytes smaller, though LLVM has already optimized it.
- **None of it is proven.** The proofs are about the text as it is now. What an optimizer writes gives the same answers on the inputs that `scripts/check optimized` tries, and is only measured here. [trust.md](trust.md#the-optimized-versions) says what it would ask to trust.

The change was proven again with the same statements and no new axiom:

| | With the loop | In five steps |
| --- | --- | --- |
| Lines of program | 51 | 85 |
| Lines of proof about it, Lean | 296 | 313 |
| Lines of proof about it, Verus | 349 | 390 |
| Instructions in Lean, lines | 51 | 57 |
| Instructions in Verus, lines, by a translator | 151 | 274 |

## What this can't show

- **Whether it holds for other programs.** One small program was proven three ways, by one author.
- **How it grows.** The program has one loop, reads memory and never writes it. Programs that write have to prove what they leave alone, and nothing here says what that costs.
- **Whether a person would find it easy.** A language model did the work.
- **Anything about the engine** or the other parts named in [trust.md](trust.md).
