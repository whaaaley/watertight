# The result

Written on December 29, 2026, about one program with two functions.

## The answer

The question was whether WebAssembly, like assembly, is easier to verify formally than a programming language.

**The machine is easier to describe. The proof is not shorter.** WebAssembly has a formal specification, a few hundred plain instructions and no jumps to arbitrary places, so a model of it can be tested against the official tests. A proof about its text needs no trust in a compiler. What is left to prove is the program itself, and there every index, wrap and bit has to be argued one by one, which a language with richer types would do in part on its own.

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
- **Lean** takes 123 seconds and 3.9 GB to check our own files from nothing, on a busy 12-core computer. Proving that the program's text decodes to the instructions takes 83 of those seconds.
- **What TLA+ found:** nothing wrong with the design, and the one planted mistake.
- **What Lean found:** no mistake in the program. The first versions of the proofs failed three times, each time over the proof and never over the program. It refuses two copies of the program in which one comparison was changed.

## What this can't show

- **How it compares with a programming language.** The same program was not verified in Rust or C, so there is no measured comparison. The answer above is a judgment from doing one side.
- **How it grows.** The program has two loops, reads memory and never writes it. Programs that write have to prove what they leave alone, and nothing here says what that costs.
- **Whether a person would find it easy.** A language model did the work.
- **Whether it is fast.** Nothing was timed against another program.
- **Anything about the engine** or the other parts named in [trust.md](trust.md).
