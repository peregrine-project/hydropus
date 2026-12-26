# Hydropus

Hydropus is a compiler for Lean 4, written in Lean, started as a partial port of and tightly connected to [Peregrine](https://peregrine-project.github.io/).
It compiles a Lean program to the LLVM dialect of
[VeIR](https://github.com/opencompl/veir), a formalisation of MLIR in Lean, from which LLVM produces machine code. A theorem in Lean
covers the way from a checked Lean program to its module in VeIR: if the program passes computed checks and has a value after its
preparation, and the run handles fewer than `2^32` references, then the run of the module returns this value and frees its memory, or the
model of the run fails.

```mermaid
flowchart TB
  subgraph L[Lean]
    K[terms checked by the kernel]
    C[output of Lean's compiler front end]
    K <-. same value below 2^63, checked for each program .-> C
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

The [user guide](doc/GUIDE.md) shows how to compile and run a program.

## Correctness

Let `s` be a Lean program: a list of declarations and a closed term of type `Nat`.

Hydropus first prepares `s`: it unfolds the functions that Lean marks `@[macro_inline]`, replaces each panic by the default value that it has in
Lean's logic, and removes the annotations of default proofs. The result is a program `s'`.

**Theorem** ([`compile_correct`](proof/Hydropus/Correct.lean)). Suppose that `s` passes the three checks below, that `s'` evaluates to `n`,
that Hydropus writes a text for `s`, and that the run handles fewer than `2^32` references. Then the term of `s` is
definitionally equal to `n` and to no other number, and the text is that of a VeIR module for which one of the following holds:

* its run returns `n` and frees every object that it allocated;
* the model of the run fails, at every number of steps and every call depth. This happens when the heap limit is reached, and when the
  run needs a number of `2^63` or more.

The references are counted over the whole run: each constructor, call and pattern match adds those that it handles. A run of a few seconds
can reach the bound.

Evaluation is call-by-value. If `s` itself evaluates to a number, that number is `n`. The theorem holds for every choice of the optional passes,
among them inlining, loops for calls of a function to itself in last position, arithmetic on machine words, and the reuse of memory.

**The checks.** Hydropus computes three properties of `s`:

* **Typing.** Every declaration of `s` is well typed in [Metalean](https://github.com/intgrah/metalean), a formalisation of the typing rules of
  Lean, and Lean's built-in operations on numbers have their expected types there. Every definition, compiled body of a recursive function, and
  term that the preparation changes is definitionally equal to the original.
* **Built-in operations.** Every operation that `s'` takes from the run-time system exists there.
* **Erasure.** Every term that is compiled lies in the fragment of the proof that erasure preserves the value. The fragment contains
  structural recursion, pattern matching on inductive types, functions as values, type classes, and arithmetic.

`hydropus validate` reports the result of each check for a program. `hydropus_theorem` lets the kernel of Lean evaluate the checks and
proves the theorem for the program, as in [`Theorem.lean`](tests/usage/Theorem.lean). [`Features.lean`](tests/usage/Features.lean) has a small
program for each part of Lean, and the [list of theorems](doc/THEOREMS.md) has the further results.

## The kernel and the compiler of Lean

Lean has two views of a program. The kernel checks terms, in which recursion is reduced to recursors. The compiler starts from the
definitions as they are written, replaces some of them by faster ones, and translates the result to its own language LCNF. Hydropus
compiles from either, and compares the two programs.

**Theorem** ([`compile_correct_compiler`](proof/Hydropus/Correct.lean)). Suppose that the comparison and the checks of the LCNF program
succeed, that the kernel term has the value `n`, and that the run handles fewer than `2^32` references. Then the text that Hydropus writes from the
LCNF program is that of a module that is correct for `n mod 2^63`, in the sense of the main theorem, or the program overflows 63 bits.

With the option `--checked`, which refuses a program that fails the comparison, Lean's compiler front end needs no trust.

## Hydropus and Peregrine

[Peregrine](https://github.com/peregrine-project/peregrine-tool) is a compiler for programs in λ□, written in Rocq, with Lean, Rocq and Agda
as sources. Hydropus follows its design, with λ□ in the middle and one correctness proof for each pass. The two share the Lean front end
[lean-to-lambdabox](https://github.com/peregrine-project/lean-to-lambdabox) and exchange λ□ and λpure files. The theorems about
[these files](doc/THEOREMS.md#programs-from-files) cover programs from Rocq.

## Trusted base

The main theorem relates a Lean program to a module in the semantics of VeIR. From there to the output of an executable the following is
trusted, besides Lean itself:

* **The translation to machine code.** A printer writes the module as LLVM IR, clang compiles the text, and the linker joins it with the run-time
  system. A reader written in Lean gives the module back from the text, up to the sign in which constants are written
  ([`readLlvm_llvmText`](proof/Hydropus/Print/LlvmModule.lean)); that LLVM reads the text in the same way is trusted.
* **The run-time system.** The theorem assumes that `pg_alloc` returns fresh memory or fails, and that `pg_free` takes back an object
  ([`RcRt`](proof/Middle/RouteRR/Rc0/Emit.lean)). Both are short C functions in [`hydropus_rt.c`](runtime/hydropus_rt.c), which
  also starts the program and prints its result. Numbers of `2^63` or more, and products with a factor of `2^31`
  or more, use the arithmetic of Lean's run-time system.

Two steps come before the theorem:

* **Reading the program.** The program `s` of the theorem is read from Lean's environment, by a function without a theorem
  ([`userOf`](proof/Middle/Inline/Hyd/PrepSource.lean)). In `s` the messages of panics and the tactic scripts of default proofs are axioms, as
  are the constants that only these mention. The body of a recursive function `f` is the right-hand side of Lean's equation `f.eq_def`.
* **Evaluation of the checks.** `validate` and `--checked` run the checks as compiled Lean code. `hydropus_theorem` evaluates them in the kernel
  instead.
