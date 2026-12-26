# User guide

Hydropus is used from the shell or from a Lean file. Its run-time system is for Linux, on x86-64 and AArch64.

## Building

The Lean package is `proof/Middle`. In this directory, `lake exe cache get` downloads the compiled modules of Mathlib, and
`lake build hydropus` then builds the tool and the compiler that it loads. Lake calls the tool there with `lake exe hydropus`. The tool can also be called from any directory by its path, `proof/Middle/.lake/build/bin/hydropus`. It
finds its library from its own place, so make a link to it and do not copy it.

`run`, `exe` and `llvm` write LLVM IR with the printer of Hydropus; with `--llvm-printer mlir` they call `mlir-translate`. `run` and `exe` need
clang, version 18 or later, and the Lean toolchain. The environment variables `HYDROPUS_MLIR_TRANSLATE` and `HYDROPUS_CLANG` name the two
tools, and `LEAN_SYSROOT` names the directory of the toolchain.

## A first program

This is [`tests/usage/Sort.lean`](../tests/usage/Sort.lean).

```lean
-- Sort.lean
def insert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

def sort : List Nat → List Nat
  | [] => []
  | x :: xs => insert x (sort xs)

def nth : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nth xs n

def third : Nat := nth (sort [30, 10, 40, 20]) 2
```

```
$ lake exe hydropus run Sort.lean --entry third
30
$ lake exe hydropus exe Sort.lean --entry third -o third
$ ./third
30
```

In a Lean file that begins with `import Hydropus.Command` and contains the definitions above, the same commands are

```lean
#hydropus run third
#hydropus exe third to "third"
```

The result appears as a message. `#hydropus third` is short for `#hydropus run third`.

## Commands

```
hydropus COMMAND INPUT [--entry NAME] [-o FILE] [options]
```

| Command | Result |
|---|---|
| `run` | compiles and runs the program, and prints its value |
| `exe` | an executable; without `-o` it has the last part of the name of the entry |
| `mlir` | the module in the LLVM dialect of MLIR, which the correctness theorem is about |
| `llvm` | LLVM IR |
| `erase` | the λ□ program, as a file for Peregrine, with numbers in unary |
| `eval` | the value, computed by an evaluator for λ□ |
| `ast box`, `ast pure` | the program in λ□ or in λpure |
| `validate` | computes the checks of the correctness theorem, names those that fail, and writes no code |

The input is a Lean file, the name of a module that Lake has built, such as `MyProject.Sort`, a λ□ file (`.ast`), or a λpure file of
`peregrine lean-ir` (`.sexp`).

In a Lean file each command is `#hydropus COMMAND term`. The term is a name, an application, or a term in parentheses. The commands
`mlir`, `llvm`, `exe` and `erase` take `to "file"` at the end; `exe` needs it.

**Exit codes of the tool.** 0; 1 the program is refused or not valid; 2 wrong use, or an input that cannot be read; 3 a tool, the library
of Hydropus or the toolchain of Lean is missing; 4 a tool or the compiled program fails, or its result is not a number.

## Options

| Option | Meaning |
|---|---|
| `--entry NAME` | the definition to compile; `main` when it is absent |
| `-o FILE`, `--outfile FILE` | the output file |
| `--from lean`, `--from lambdabox`, `--from lambdapure` | the kind of the input, when the extension does not tell |
| `--result value`, `--result unary`, `--result N` | for a λpure file: its value is a number (the default), a number in unary, or it is a function that is applied to the number `N` |
| `--front kernel` | starts from the terms that the kernel checks; this is the default |
| `--front compiler` | starts from the output of the first phase of Lean's compiler |
| `--checked` | computes the checks of the correctness theorem first, and refuses the program if one fails |
| `--env-fuel N` | one more fuel for the check of the typed environment, for `validate` and `--checked` |
| `-O0` | turns off the optional passes |
| `--keep-ast FILE` | also writes the λ□ program |
| `--fuel N` | the number of steps after which `eval` stops; 100000 by default |
| `--llvm-printer builtin`, `--llvm-printer mlir` | the printer of Hydropus (the default), or `mlir-translate` |
| `--config TERM` | all options as a Lean structure, for example `'{ front := .compiler }'` |
| `-q`, `-v`, `-d` | less or more output |
| `-h` | the list of the commands and options |

In a Lean file the options are given as the structure, before `to`: `#hydropus run third with { front := .compiler }`. Its fields are
in [`Hydropus.Config`](../proof/Hydropus/Config.lean).

`--front compiler` starts from the definitions that Lean compiles, such as the tail-recursive versions of library functions.
`--front kernel` starts from what the kernel has checked. Of the 39 small programs in
[`Features.lean`](../tests/usage/Features.lean) the kernel front compiles 33, and its theorem applies to 18; the compiler front compiles 34, and its
theorem applies to 4. A program that the theorem of the compiler front does not cover is compiled with a warning.

## Supported programs

The compiled definition has type `Nat` and no arguments. A program that computes a list, a tree or a Boolean is compiled through a
function to `Nat`, like `third` above. When a program is refused, the message names the step and the construct.

A program can compile although the theorem does not apply to it. `run`, `exe`, `mlir` and `llvm` give a warning if a quick check shows this, and
also if the slow check of the typed environment was not run. `validate` runs all checks.

| Part of Lean | Compiles |
|---|---|
| Inductive types | parameters, indices, structures and type classes |
| Functions | recursion, functions as arguments and results, partial application |
| Pattern matching | as Lean elaborates it, including literals and nested patterns; with the kernel front a wildcard on a recursive type takes time and stack in proportion to the value, so `\| 0` is faster than `\| _` |
| Numbers | `Nat` of any size, with the arithmetic and comparisons of the run-time system |
| Proofs | erased; decidable propositions are computed |

* **Numbers.** The theorem covers runs whose numbers stay below `2^63`.
* **Recursion.** Structural and well-founded recursion compile. `hydropus validate` says whether the theorem applies to a program.
* **Panics.** A panic, such as that of `xs[i]!` at a wrong index, gives `default` without a message, as in Lean's logic. With the option
  `panicAsDefault := false` a program that mentions a panic is refused.

## Recursion and the stack

A function whose last step is a call of itself is compiled to a loop, which needs no further stack. The correctness theorem covers this
translation. `-O0` turns it off.

Any other call in last position, to another function or to a function value, is an ordinary call in the VeIR module. A long chain of such
calls, as in continuation-passing style, may need stack in proportion to its length. When the stack is full, the operating system
stops the program. The model of the theorem has no limit on the machine stack.

## Running an executable

| Environment variable | Meaning |
|---|---|
| `HYDROPUS_HEAP_MB` | the size of the heap, by default 12288; only the used part takes memory |
| `HYDROPUS_STACK_MB` | the size of the stack, by default 8192 |
| `HYDROPUS_STATS=1` | prints the numbers of allocated and freed objects |

**Exit codes of an executable.** 0; 3 an operation that the run-time system does not support; 4 the heap is full; 5 the program cannot start;
6 the result is not a number.

## What the theorem says about a program

The correctness theorem has hypotheses that `validate` computes, and two that it lists: the program has a value after its preparation,
and the run handles fewer than `2^32` references, counted over the whole run. A run of a few seconds can reach this bound. If they hold, then the run of the module returns the value and frees its memory, or the model of the run
fails, as it does when the heap is full and when a number reaches `2^63`.

The theorem for `--front compiler` also has the case that the program overflows 63 bits.

For one program the kernel of Lean can evaluate the checks. In a file of its own, which imports the program:

```lean
import Hydropus.Theorem
import Sort

hydropus_theorem third_correct : third
```

This proves the correctness theorem at `third`. The two other hypotheses stay in its statement, and so does the one that Hydropus writes a text. It needs much more time
and memory than `validate`. [`tests/usage/Theorem.lean`](../tests/usage/Theorem.lean) is a tested example.

## Exchanging programs with Peregrine

A λ□ file must have no axioms, no coinduction, and no primitive floats, strings or arrays. For `run` and `exe` its result is a number. A Rocq
program is erased by Peregrine and compiled by Hydropus:

```
$ peregrine erase program.v -o program.ast
$ lake exe hydropus exe program.ast -o program
```

A Lean program is erased by Hydropus, and Peregrine compiles the file to one of its targets:

```
$ lake exe hydropus erase Sort.lean --entry third -o third.ast
$ peregrine wasm third.ast -o third.wasm
```

`hydropus run` refuses a file that `hydropus erase` wrote if the program defines functions of Lean's library that the route from λ□ takes for
operations of the run-time system. Compile the Lean file instead.
