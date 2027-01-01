# Hydropus

Hydropus is a compiler for Lean 4, written in Lean. It is in part a port of [Peregrine](https://peregrine-project.github.io/), and the two work together.
It compiles a Lean program to the LLVM dialect of
[VeIR](https://github.com/opencompl/veir), a formalisation of MLIR in Lean, from which LLVM produces machine code. A theorem in Lean
covers the way from a checked Lean program to its module in VeIR: if the program passes computed checks and has a value after its
preparation, then the run of the module returns this value and frees its memory, or the model of the run fails.

```mermaid
flowchart TB
  subgraph L[Lean]
    K[terms checked by the kernel]
    C[output of Lean's compiler front end]
    K <-. same value, checked for each program .-> C
  end
  R[Rocq]
  A[Agda]
  subgraph H[Hydropus]
    HB[λ□]
    HP[λpure]
    HV[LLVM dialect of VeIR]
    HB --> HP --> HV
  end
  P[Peregrine]
  K --> HB
  C --> HB
  L --> P
  R --> P
  A --> P
  HB <-- λ□ files --> P
  P -- λpure files --> HP
  HV --> M[machine code, by LLVM]
```

* **λ□** (LambdaBox) is the untyped lambda calculus with inductive types that remains when types and proofs are erased.
* **λpure** is the language of Lean's own compiler after lambda lifting: every function is at top level, and function values are
  closures. [pure-veir](https://github.com/peregrine-project/pure-veir) compiles it to VeIR and adds the reference counting.

A program is a number, a function, or a program with input and output. The [user guide](doc/GUIDE.md) shows how to compile and run one.

## Correctness

Let `s` be a Lean program: a list of declarations and a closed term of type `Nat`.

Hydropus first prepares `s`: it unfolds the functions that Lean marks `@[macro_inline]`, replaces each panic by the default value that it has in
Lean's logic, and removes the annotations of default proofs. The result is a program `s'`.

**Theorem** ([`kernel_correct`](proof/Hydropus/EndTheorems.lean), for a number). Suppose that `s` passes the three checks below, that `s'` evaluates to `n`,
and that Hydropus writes a text for `s`. Then the term of `s` is definitionally equal to `n` and to no other number, and the text is that
of a VeIR module for which one of the following holds:

* its run returns `n`, of any size, and frees every object that it allocated but the number itself;
* the model of the run fails, at every number of steps and every call depth, as it does when the heap limit is reached, when an
  object gets its `2^32`-th reference, or when a linked kernel does not return.

The module has its own functions for numbers of `2^63` or more. With the option `--numbers small`, or if the check of the module with these functions
fails, the module calls Lean's run-time system for such numbers, and the theorem covers the runs whose numbers stay below `2^63`. `validate` says
which of the two conclusions holds for a program.

**Programs with a value.** For the programs that pass one more computed check, [`class_correct`](proof/Hydropus/EndTheorems.lean) has
the value as a conclusion in place of a premise. With the option `--guarantee` Hydropus compiles only programs for which no premise is left open.

Evaluation is call-by-value. If `s` itself evaluates to a number, that number is `n`. The theorem holds for every choice of the optional passes,
among them inlining, loops for calls of a function to itself in last position, arithmetic on machine words, and the reuse of memory.
With inlining comes specialisation: a function that is called with a known function as an argument gets a copy for that argument, in which
an application of the argument is a direct call. A function that matches first and then returns a function gets all its parameters, if the
match takes constant time on numbers of one machine word.

**Fast implementations.** Where a theorem says `@f = @g`, Hydropus compiles `g` for `f`, and generates a proof that the new program equals `s`. Then the
equation of the term of `s` and `n` has a proof in Metalean, instead of holding by definition, and `validate` lists the axioms of this proof.

**The checks.** Hydropus computes three properties of `s`:

* **Typing.** Every declaration of `s` is well typed in [Metalean](https://github.com/intgrah/metalean), a formalisation of the typing rules of
  Lean, and Lean's built-in operations on numbers have their expected types there. Every definition, compiled body of a recursive function, and
  term that the preparation changes is definitionally equal to the original.
* **Built-in operations.** Every operation that `s'` takes from the run-time system exists there.
* **Erasure.** Every term that is compiled lies in the fragment of the proof that erasure preserves the value. The fragment contains
  structural recursion, pattern matching on inductive types, functions as values, type classes, and arithmetic.

`hydropus validate` reports the result of each check for a program. `hydropus_theorem` lets the kernel of Lean evaluate the checks and
proves the theorem for the program, as in [this example](tests/usage/Theorem.lean). There is [a small program](tests/usage/Features.lean) for each part of Lean,
and the [list of theorems](doc/THEOREMS.md) has the further results.

## Input and output

A program can read and print numbers, and a function can take arguments and give a result of [first-order types](doc/GUIDE.md#arguments-and-results-of-first-order-types). The executable is
then the module with a driver, which performs the operations that the program asks for. The theorem covers the calls of the driver, for numbers below `2^63`: if `s'` performs certain operations at a list of
responses and ends with a result, then `s` does so by definition and in no other way, and the driver gets the same from the module, or the model of the run fails.

**Runs that return.** The second case is excluded by the cost of the run. By [`kit_returns`](proof/Hydropus/IO/ReturnsKit.lean) the run of a program in [the class](doc/THEOREMS.md#the-class), whose
closures each lack one argument, has a cost in references and bytes. If there are fewer than `2^32` references, room for the bytes, and kernels that meet their contracts and return, then the driver
gets the operations and the result, and no object is left.

An example is a command that reads a message and prints its SHA-256 digest. For each message for which the typed environment proves the equation of the run, as it does for `abc`, and under these
premises, [the command returns the digest](proof/Hydropus/Entry/ShaReturns.lean).

## The kernel and the compiler of Lean

Lean has two views of a program. The kernel checks terms, in which recursion is reduced to recursors. The compiler starts from the
definitions as they are written, replaces some of them by faster ones, and translates the result to its own language LCNF. Hydropus
compiles from either, and compares the two programs.

**Theorem** ([`compiler_correct`](proof/Hydropus/EndTheorems.lean)). Suppose that the comparison and the checks of the LCNF program
succeed, and that the kernel term has the value `n`. Then the text that Hydropus writes from the LCNF program is that of a module that is
correct for `n`, in the sense of the main theorem.

If Lean's compiler has replaced functions by faster ones, the comparison is with the kernel term after the same replacements, and the equation of this
term and that of `s` is checked as above. A theorem of the program is erased. Where the typed environment does not take its proof, the theorem enters by its statement, on both
fronts, and `validate` lists it.

With the option `--checked`, which refuses a program that fails the comparison, Lean's compiler front end needs no trust.

## Hydropus and Peregrine

[Peregrine](https://github.com/peregrine-project/peregrine-tool) is a compiler for programs in λ□, written in Rocq, with Lean, Rocq and Agda
as sources. Hydropus follows its design, with λ□ in the middle and one correctness proof for each pass. The two share the Lean front end
[lean-to-lambdabox](https://github.com/peregrine-project/lean-to-lambdabox) and exchange λ□ and λpure files. Files of both kinds are compiled
with the back end for Lean programs, and [`file_correct`](proof/Hydropus/EndTheorems.lean) covers them, among them programs from Rocq.

## Trusted base

The main theorem relates a Lean program to a module in the semantics of VeIR. From there to the output of an executable the following is
trusted, besides Lean itself:

* **The translation to machine code.** A printer writes the module as LLVM IR, and clang compiles the text. [A reader written in Lean](proof/Hydropus/Print/LlvmModule.lean) gives the
  module back from the text, up to the sign in which constants are written, and [the main theorem holds for this module too](proof/Hydropus/LlvmCorrect.lean); that LLVM reads the text in the same way is trusted.
* **The run-time system**, in [C](runtime/hydropus_rt.c). The theorem [assumes](proof/Middle/RouteRR/Rc0/Emit.lean) that the two allocators, for objects and for the digits of large numbers,
  return fresh memory or fail, and take memory back. A request of `2^64 - 1` bytes must fail: the compiled code makes it to stop the run when an object gets its `2^32`-th reference. The run-time system also starts the program and prints its result, and for input and output it has the driver.
* **Arithmetic on arrays of words.** The module's functions for large numbers call seven kernels: addition, subtraction, multiplication, a shift and three logical operations. The theorem
  [assumes](proof/Middle/Inline/Big/Route.lean) that they give the right result where they return. They are C functions; `--kernels FILE.o` links others in their place.
* **The compiler in the shell tool.** `hydropus` runs a copy of the compiler's compiled code, which [a program in Lean](proof/Hydropus/NativeCopy.lean) makes from the code that Lean
  stored for each module; that this translation keeps the meaning of the code is trusted.

Two steps come before the theorem:

* **Reading the program.** The program `s` of the theorem is read from Lean's environment, by [a function without a theorem](proof/Middle/Inline/Hyd/PrepSource.lean). In `s` the messages of
  panics and the tactic scripts of default proofs are axioms, as are the constants that only these mention. The body of a recursive function `f` is the right-hand side of Lean's equation `f.eq_def`.
* **Evaluation of the checks.** `validate` and `--checked` run the checks as compiled Lean code. `hydropus_theorem` evaluates them in the kernel
  instead.
