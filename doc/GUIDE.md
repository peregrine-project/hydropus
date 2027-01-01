# User guide

Hydropus is used from the shell or from a Lean file. Its run-time system is for Linux, on x86-64 and AArch64.

## Building

The Lean package is `proof/Middle`. In this directory, `lake build hydropus` builds the tool and the compiler that it loads. Lake calls the tool
there with `lake exe hydropus`. The tool can also be called from any directory by its path, `proof/Middle/.lake/build/bin/hydropus`. It
finds its library from its own place, so make a link to it and do not copy it. The trusted part of the tool includes the translation that
copies the compiler's compiled code into the program ([`NativeCopy.lean`](../proof/Hydropus/NativeCopy.lean)).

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
| `lib` | an object file with functions for C, and its header ([below](#arguments-and-results-of-first-order-types)); needs `-o` |
| `mlir` | the module in the LLVM dialect of MLIR, which the correctness theorem is about |
| `llvm` | LLVM IR |
| `erase` | the λ□ program, as a file for Peregrine, with numbers in unary |
| `eval` | the value, computed by an evaluator for λ□ |
| `ast box`, `ast pure` | the program in λ□ or in λpure |
| `validate` | computes the checks of the correctness theorem, names those that fail, and writes no code |

The input is a Lean file, the name of a module that Lake has built, such as `MyProject.Sort`, a λ□ file (`.ast`), or a λpure file of
`peregrine lean-ir` (`.sexp`).

In a Lean file each command is `#hydropus COMMAND term`. The term is a name, an application, or a term in parentheses. The commands
`mlir`, `llvm`, `exe` and `erase` take `to "file"` at the end; `exe` needs it. `lib` takes a list of names and needs `to "file"` too.

**Exit codes of the tool.** 0; 1 the program is refused or not valid; 2 wrong use, or an input that cannot be read; 3 a tool, the library
of Hydropus or the toolchain of Lean is missing; 4 a tool or the compiled program fails, or the value that `eval` finds is not a number.

## Options

| Option | Meaning |
|---|---|
| `--entry NAME` | the definition to compile; `main` when it is absent |
| `-o FILE`, `--outfile FILE` | the output file |
| `--from lean`, `--from lambdabox`, `--from lambdapure` | the kind of the input, when the extension does not tell |
| `--result value`, `--result unary`, `--result bool`, `--result N` | for a λ□ or λpure file: its value is a number (the default), a number in unary, a Boolean (λ□ only; `true` is 1), or it is a function that is applied to the number `N` |
| `--front kernel` | starts from the terms that the kernel checks; this is the default |
| `--front compiler` | starts from the output of the first phase of Lean's compiler |
| `--checked` | asks `validate` first, and refuses the program with its message and exit code if it finds no theorem; for Lean programs with both fronts, and for λ□ and λpure files |
| `--time-limit N` | for `validate`, `--checked` and `--guarantee`: the seconds after which each check of the premises of a theorem stops; 300 by default. A check that has not ended counts as one that does not hold, and the command says so. In the search for the theorem without an open premise, a step that began in time gets as much time again |
| `--guarantee` | compiles a Lean program only if a theorem [without an open premise](#what-the-theorem-says-about-a-program) covers it; in a Lean file `with { guarantee := true }` |
| `--allow-sorry` | compiles a Lean program although it uses `sorry`; in a Lean file `with { allowSorry := true }` |
| `--env-fuel N` | one more fuel for the check of the typed environment, for `validate` and `--checked`; also the proofs of all theorems are checked then |
| `--unfold N` | the number of unfoldings by which the theorem computes a function that Lean's kernel does not; 1000 by default |
| `-O0` | turns off the optional passes |
| `--without NAME` | leaves out one [pass on λpure](#the-passes-on-λpure), or `instances`, `oneField` or `closedFix`; may be repeated; in a Lean file `with { without := ["sink"] }` |
| `--passes` | prints the list of these passes, with a sentence for each; needs no input |
| `--numbers any`, `--numbers small` | numbers of `2^63` or more: by functions of the module itself, which the theorem covers (the default), or by Lean's run-time system |
| `--kernels FILE.o` | an object file with the seven functions on arrays of words for these numbers, in place of those in C |
| `--keep-ast FILE` | also writes the λ□ program |
| `--io function`, `--io program` | for `exe`, `mlir`, `llvm` and `validate`: a program with [input and output](#programs-with-input-and-output) |
| `--fuel N` | the number of steps after which `eval` stops; 100000 by default |
| `--llvm-printer builtin`, `--llvm-printer mlir` | the printer of Hydropus (the default), or `mlir-translate` |
| `--config TERM` | all options as a Lean structure, for example `'{ front := .compiler }'` |
| `-q`, `-v`, `-d` | less or more output; the long forms are `--quiet`, `--verbose` and `--debug` |
| `-h`, `--help` | the list of the commands and options |

In a Lean file the options are given as the structure, before `to`: `#hydropus run third with { front := .compiler }`. Its fields are
in [`Hydropus.Config`](../proof/Hydropus/Config.lean).

With inlining, a function that is called with a known function as an argument gets a copy for that argument, in which an application of the
argument is a direct call (specialisation); `-O0` turns it off, and so does `--config '{ inline := false }'` (in a Lean file
`with { inline := false }`) together with the inliner.

Two more optional passes work on the λ□ program, before the inliner, for Lean programs and for λ□ files. `instances`: an operation of a type
class whose instance is known is called directly. `closedFix`: a recursive function that uses no variable from outside is a constant, and no
closure is made for it. If the result of such a pass is more than twice as large, or a later check refuses it, the pass is left out. `-O0` turns both
off, and `--config '{ instances := false, closedFix := false }'` only them. A third pass between them, `oneField`, represents a value of a type with one
constructor and exactly one field that is kept at run time by that field, so no object is made for it. `--without oneField` turns it off, and so does `-O0`.

`borrowLast`: where a function ends with a call of a loop that only reads a list or a tree, the call is an ordinary one, so the loop borrows its
argument and does not count its cells. `--config '{ borrowLast := false }'` turns it off.

`joinCall`: code that several branches share is not copied into them if this makes a second copy of a recursive call that comes back to the code after it.
Where the branches call a function with such code, the function becomes one block that they jump to (the pass `contify`).
The processor predicts the return of such a call badly if a deep recursion has several of them. `--config '{ joinCall := false }'` turns it off.

`--front compiler` starts from the definitions that Lean compiles, such as the tail-recursive versions of library functions.
`--front kernel` starts from what the kernel has checked. [`Features.lean`](../tests/usage/Features.lean) has a small program for each part of Lean. Both fronts compile all of them
but the one that calls an axiom. `validate` finds a theorem as follows; a program without one is compiled with a warning.

| Program uses | Kernel front | Compiler front |
|---|---|---|
| inductive types, also mutual and nested, structures, type classes, functions, mutual and well-founded recursion, matches, proofs, numbers, lists, options, monads | yes | yes |
| a match on an indexed type, or on several literals, where Lean casts data along an equation | yes | no |
| arithmetic on `UInt8`, `UInt64` | yes | only if the output of Lean's compiler has no operation on these types left, as for some constants |
| `Char`, `Array`, `ByteArray`, `Float` | yes | [a theorem that starts from the output of Lean's compiler](THEOREMS.md#programs-with-arrays) |
| strings, quotients | yes | no |
| a `partial` function | no | no |

For a match on an indexed type and for a quotient the theorem of the kernel front is `Hydropus.class_correct`, which `validate` tries where `Hydropus.kernel_correct` does not apply.

### The passes on λpure

The optimiser on λpure is a list of named passes. `hydropus --passes` prints it, also together with other options: `hydropus --passes -O0`.
`--without NAME` leaves a pass out, wherever it is in the list; a name that is not in the list is an error (exit code 2). The correctness theorems
hold for every choice. The first pass, `copyprop`, runs with `-O0` too: the code generator has no code for a copy of a variable, so without it some programs are refused. A λ□ or
λpure file that the code generator refuses after the passes is compiled once more with `copyprop` alone; if the program calls a builtin that `kernels` replaces, first with `copyprop` and `kernels`. With `-v` there is a line for each run of a pass: the size of the program, its calls, calls of closures, partial applications
and allocations before and after, and the time. These are numbers of places in the program, not of steps of a run. Programs with arrays, byte
arrays or strings have the same list; in them the passes do not change the functions of these types, nor what those functions call. The pass `unread`
is for these programs only: an argument that such a function does not read is no object.

## Fast implementations

A theorem `@f = @g` lets Hydropus compile `g` for `f`: mark it `@[csimp]`, as Lean's library does, or, if `f` has the attribute
`@[implemented_by g]`, `@[hydropus_impl]` (`import Hydropus.Impl`), which also takes the form `f x = g x`. For an `@[implemented_by g]` without
such a theorem `--front kernel` compiles the Lean definition of `f` and warns, and `--front compiler` compiles `g`, as Lean does, and warns.
The option `replace := false` turns the replacements of the kernel front off. [`Replace.lean`](../tests/usage/Replace.lean) has an example of each kind.

A `@[csimp]` theorem of which Hydropus expects no gain is not used, for instance one whose `g` works on an `Array`. `validate` lists the
replacements, and the theorems that are not used with the reason. If the correctness theorem applies only without the replacements, as it can
happen when `g` uses well-founded recursion or machine words, then `--checked` compiles the program without them, with a warning.

## Supported programs

The compiled definition has the type `Nat`, or, for `run`, `exe` and `lib`, [arguments and a result of first-order types](#arguments-and-results-of-first-order-types).
When a program is refused, the message names the step and the construct.

One function decides for `run`, `exe`, `lib`, `mlir`, `llvm` and `validate` whether the code of a program is written or run ([`Accept.lean`](../proof/Hydropus/Accept.lean)). So
if it refuses a program for `run`, then `validate` refuses the program too, with the same text. Two refusals are about the use of `run` only: `run` takes no function with arguments and no program with
input or output. `validate` accepts these, and `exe` makes an executable of them. In the same way `mlir` and `llvm` take no program of another type than `Nat`, unless `--io` is given. `run`, `exe` and `validate` also refuse a λ□ or λpure file whose result is not a number, or where the compiler
cannot tell, as in a function that returns a number in one branch and an object in another: the executable could not print the result. `mlir` and `llvm` write the module of such a
program. The option `--result` says how the result is read.

A Lean program that uses `sorry`, also in a proof that it reaches, is refused unless `--allow-sorry` is given, and a warning names the axioms
that it uses beyond `propext`, `Classical.choice` and `Quot.sound`.

A program can compile although the theorem does not apply to it. `run`, `exe`, `mlir` and `llvm` give a warning if a quick check shows this, and
also if the slow check of the typed environment was not run. `validate` runs all checks.

| Part of Lean | Compiles |
|---|---|
| Inductive types | parameters, indices, structures and type classes; mutual and nested types; any universe |
| Functions | recursion, also mutual and by a recursor `T.rec`, functions as arguments and results, partial application |
| Pattern matching | as Lean elaborates it, including literals, nested patterns and wildcards; a match is a case distinction, not a recursion |
| Numbers | `Nat` and `Int` of any size, with arithmetic and comparisons |
| `Thunk` | as its Lean definition: it is computed again at each use, since its result is not kept |
| `Task` | as its Lean definition: it runs once, when it is made, and not in parallel; its result is kept, so `Task.get` costs nothing |
| Proofs | erased; decidable propositions are computed |

* **Definitions that Lean implements in C** (`@[extern]`). Such a definition is compiled from its Lean definition if the types in its signature are
  ordinary data, as `Int` is. It is not if the run-time system has the type itself (`UInt64`), if the type wraps a list (`Array`, `String`), since the
  operations would be slower than Lean's, or if the type is opaque. The kernel front compiles some of these from their Lean definitions nevertheless.
  A refusal names the constant and the reason. An own definition with `@[extern]` follows the same rule, and its C function is not called.

* **Numbers.** The theorem covers numbers of any size. If a check of the module's functions for large numbers fails, it covers runs whose numbers stay
  below `2^63`; the command then warns, and `validate` says so. A power or a shift by `2^64` or more stops the run.
* **Recursion.** Structural and well-founded recursion compile. The theorem covers structural recursion and well-founded recursion with a measure in
  `Nat`. Lean's kernel does not reduce a call of a function by other well-founded recursion, such as a lexicographic order, or by
  `partial_fixpoint`. With `--front kernel` the theorem computes such a function by 1000 unfoldings of its equation (`--unfold`), and says nothing if the
  recursion is deeper. With `--front compiler` such a call has no value in the semantics, and `hydropus validate` says that the theorem does not apply.
* **Programs that compile without a theorem.** `validate` gives the reason. These are: a `partial` function, or an `opaque` constant with
  `@[implemented_by]`, since Lean's logic says nothing about its code; a case distinction on a type with fields in `Sort u`, where `u` can be 0, so that
  the type may be a proposition; a case distinction on a proposition such as `Acc`, whose constructor has a field that is an index of its type; and a
  function whose result type is computed by recursion on a type with indices, on mutual or nested types, or on a type with functions as recursive fields.
* **What does not compile.** `unsafe` definitions, and a call of an axiom.
* **Strings.** A string literal is read as Lean's kernel reads it, as the list of its characters, in programs, types and proofs. `validate` takes a minute or more for a program with strings.
  To compile, a literal of a hundred characters takes 14 s on AArch64, and one of a thousand 39 s.
* **Theorems enter by their statement.** A theorem that the program mentions, of the library or of the user, is erased, so the program never needs its
  proof. The typed environment of the correctness theorem checks the proof if it is small enough. If it refuses the proof, or if the proof needs more than 300 declarations
  that the program does not need (all proofs together: 400), the theorem is an axiom with Lean's statement in the program of the correctness theorem. `validate` lists these axioms; for
  some theorems `T` the axiom is called `T._stated`. Lean's kernel has checked their proofs. An inductive proposition that the typed environment refuses, such as `Acc`, enters in the same way.
* **Panics.** A panic gives `default`, as in Lean's logic, and prints no message. So an index out of bounds, as in `xs[i]!`, gives the value that Lean
  gives, `default` of the type of the elements, and the program goes on; a program compiled by Lean prints a message there. With the option
  `panicAsDefault := false` a program that mentions a panic is refused.

## Limits on sizes

`validate` prints the limits on the size of a program under `The bounds on sizes, with the numbers of the program:`, with the number that the program has. It does so for Lean
programs with both fronts, also with arrays and strings and with `--guarantee`, and for λ□ and λpure files, also where it refuses the program, if there is a λpure program at all. The first four lines of the table are about the λ□ program,
and only `--front kernel` prints them; the others are about the λpure program, before the optimiser. `TOO LARGE` at the end of a line marks a limit that the program exceeds. The code
generator checks the limits on the λpure program again after the passes, and can accept such a program if the optimiser has removed the cause. No limit is on the numbers that a program computes: with `--numbers any`, the default, the module computes with numbers of any
size, as far as the memory goes.

| What is counted | Largest number |
|---|---|
| nested binders in one definition; it counts only for a definition with 32768 nodes or more | 65535 |
| constructors of a type | 250 |
| parameters and fields of a constructor, together | 255 |
| branches of a match | 250 |
| the number of a constructor that the program builds, from 0 in the order of the type | 244 |
| parameters of a function of which the program makes a closure | 8189 |
| calls and constructors in the program | 499999999999 |
| the number of a field that the program reads, from 0 | 268435454 |
| fields of a constructor that the program builds | 255 |
| a literal of the λpure program | 9223372036854775807 |

A type with 250 constructors compiles, but a program that builds a constructor with a number above 244 does not: split the type in two. A literal of a Lean program can have any size,
since Hydropus splits it into parts of 62 bits; a λpure file has to do this itself.

The module for numbers of any size needs more than these limits: no branch of a match has the number 250, or a number of `2^63` or more. A branch with a number of `2^64` or more is in neither
module. This happens only in λpure files, and `validate` has a line for it if there is such a branch. `validate` says which module a program gets (the line that begins with `Conclusion`), and why it is
not the module for numbers of any size:

* `--numbers small` asks for the other module.
* The program calls a builtin for which the model of the theorem has no function. The pass `kernels` replaces the two that there are, `Prim.subShift` and `Prim.subMulAddShift`, by
  functions of the program. With `-O0`, `--without kernels` or `{ inline := false }` the pass does not run. Then such a program compiles if it has no arrays, byte arrays or strings, and
  its value is right, but no theorem speaks about it, and `validate` refuses it. The pass also needs the names that begin with `hyd.kern.`: if a function of a λpure file has the one that is
  needed, `validate` names the function to rename.
* A function of a λpure file has the name of a function of the module, such as `pg_num_alloc`.

In the LLVM IR the symbol of each function that comes from the program is its name with the prefix `hyd.`, so no function is taken for one of the C library or of LLVM, and a function of a λpure file
can have the name `main`, `exit`, `strstr` or `llvm.foo`. The functions of the run-time system and the entry `passB.main` keep their names, and so do the functions for large numbers of a module that has its own. In
the other module a function with such a name is one of the program, and gets the prefix. The text of `mlir` has the names without the prefix. So `mlir` refuses a program with a function whose name begins with
`llvm.`, and names the functions to rename. `run`, `exe` and `llvm` accept it, and `validate` has a line about `mlir`. The functions of a Lean program get names of their own, so this does not happen there.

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
| `HYDROPUS_STATS=1` | prints the numbers of allocated and freed objects, and of blocks for large numbers |

**Exit codes of an executable.** 0; 3 an operation that the run-time system does not support; 4 the heap is full, a number is too large, or an object got its
`2^32`-th reference; 5 the program cannot start; 6 the result is not a number of the form that was asked for; 9 the block step of SHA-256 got an element of more than 32 bits. When the machine stack is full, the system stops the program with a signal.

## What the theorem says about a program

The correctness theorem has hypotheses that `validate` computes, and one that it lists: the program has a value after its preparation.
If they hold, then the run of the module returns the value and frees its memory, or the model of the run fails. These are known causes of a failure, and not a complete list:

* the heap is full, or the run has asked for `2^64` bytes in all;
* an object gets its `2^32`-th reference;
* the exponent of a power or the width of a shift is `2^64` or more;
* a linked kernel, as the block step of SHA-256, does not meet its contract, or meets it and does not return: the contract allows this;
* with the module for numbers below `2^63` (`--numbers small`, or where the other is refused), a number is `2^63` or more.

For a run that makes and applies no closures, in the module for numbers of any size and with kernels that return, a [theorem](THEOREMS.md#numbers-of-any-size) names the causes: they are the first three, where
for the second a bound on the counts of the run takes the place of the count of one object. For a run with closures, and for a program with input and output, [another theorem](THEOREMS.md#runs-that-return) says that the run returns, if each closure lacks one argument, the run makes fewer than
`2^32` references and the heap has room for the bytes that it asks for. The theorem of `validate` assumes that the allocators and the functions on arrays of words, which are written in C, meet their contracts.

The machine stack is outside the model: a run that needs more than `HYDROPUS_STACK_MB` is stopped by the system, and the theorem does not say that this cannot happen. The theorem is about the text of
`mlir`. The LLVM IR that `run` and `exe` use is that of the same module with other names. A [theorem](THEOREMS.md#the-text-of-the-theorem-and-the-text-that-runs) says the same of this text:
in the semantics of VeIR its module returns the value, or the model fails, for all addresses that a linker may choose and all linked functions that meet their contracts. That LLVM gives the text
this meaning is not proved.

The line of `validate` that begins with `Conclusion` names which of the [two forms](THEOREMS.md#numbers-of-any-size) a program gets. A line that begins with `Not tried` can follow.

For a program with replacements the theorem says that the equation of the program and the value has a proof, from the axioms that `validate`
lists. The value is that of Lean's logic if these axioms are consistent.

With the option `--guarantee` no premise is left open: Hydropus also proves that the program has a value, by a check that accepts fewer programs, and refuses the
others with the reason. It accepts structural recursion over the types of the library and most types of the user, and well-founded recursion, for which the theorem reads
`Acc` as a definition (`validate` says so). It refuses `partial`, literals above `2^62 - 1`, and a program whose check reaches the time limit, as one with a proof by `omega`. [`Guarantee.lean`](../tests/usage/Guarantee.lean) has examples.

`validate` speaks about the program that `run` compiles with the same options. If a theorem was found only for the program that another option gives, the first line says that the theorem does not
apply to the program of `run`, the second line names the option (`guarantee` or `checked`), and the exit code is 1. The warning that `run` prints without `--checked`
speaks about the first theorem only, whose checks are cheap: `validate` can find another theorem for the same program.

`validate` names the strongest theorem that was found to apply, with what it leaves open. A theorem that says more and takes longer to check is tried where the cheaper one does
not apply (for at most 30 seconds), or if its option is set: `--guarantee` for a number, `--checked` for a program with arguments or with input and output. Otherwise a line begins with `Not tried`. If a
theorem was tried and does not apply, `validate` gives the reason.

For one program the kernel of Lean can evaluate the checks. In a file of its own, which imports the program:

```lean
import Hydropus.Theorem
import «Sort»

hydropus_theorem third_correct : third
```

This proves the correctness theorem at `third`. The two other hypotheses stay in its statement, and so does the one that Hydropus writes a text. It needs much more time
and memory than `validate`: 15 to 30 ms for each node of the terms of the program and of the definitions that it uses. The memory is that of the
largest single step, and up to 3 GB of mapped files of the library, which the table includes. On AArch64:

| program | nodes | processor time | peak memory |
|---|---|---|---|
| `double 5` | 2346 | 37 s | 3.7 GiB |
| `total (squares 5)` | 3054 | 51 s | 3.7 GiB |
| `third`, which sorts a list | 14391 | 377 s | 3.8 GiB |

A replacement by a theorem whose proof has hard conversions needs more: 8 GiB for a `@[csimp]` theorem proved by induction.
[`tests/usage/Theorem.lean`](../tests/usage/Theorem.lean) is a tested example. If the kernel refuses a step, for example because it needs more memory than the limit `-M`
of Lean, the command fails with the name of the step and adds no theorem ([`TheoremRepl.lean`](../tests/usage/TheoremRepl.lean)).

## Arguments and results of first-order types

A definition of the type `A₁ → … → Aₙ → B` compiles with `exe` and `lib`, and one without arguments also with `run`, if each type is **first order**. `Nat` is first
order. So is an inductive type, at given parameters, if each field of each constructor is a proof, a type, or of a first-order type. Functions, quotients,
types that are computed from a value, and inductive types with a type as an index are not first order. The type of an argument or of the result does not depend on an
earlier argument.

The type of an **argument** has three more conditions, since a value from outside must be checked: each proof in a constructor is of a proposition with an instance of
`Decidable`, no field is a type, and there are no indexed families.

```lean
-- Sort.lean, with the definitions above
import Hydropus.Entry.Val
```

```
$ lake exe hydropus exe Sort.lean --entry sort -o sort
$ ./sort 'cons 3 (cons 1 nil)'
List.cons 1 (List.cons 3 List.nil)
```

The text of a value is a number, or a constructor with all its fields, in parentheses where it is itself a field. A proof or a type is `_`. In an argument the
last part of the name is enough. The exit code is 7 if an argument is no value of its type, also if a proof in it does not hold.

`hydropus lib Sort.lean --entry sort,nth -o m`, or `#hydropus lib sort, nth to "m"`, writes `m.o` and `m.h`. In a Lean file a name that is also one of Lean's, as `insert` is, needs the
prefix `_root_.`. The header explains the calling convention: a value
is a sequence of words, which are the same as those between the program and its driver. A program that uses `m.o` is linked with `-lpthread`. The command needs `objcopy`.

[A theorem](../proof/Hydropus/EndTheorems.lean), `Hydropus.kernel_correct` with its part `driver`, covers the module and the calls that the driver makes. The driver itself, in C, is outside it. The
functions between a type and its trees (`Hydropus/Entry/Codec.lean`) are Lean definitions, made for each program and compiled with it. With the option `checked` the command
also proves that at the trees of `a₁ … aₙ` the program gives the tree of `f a₁ … aₙ`, for all arguments (`Hydropus/Entry/Law.lean`), and Lean's kernel checks the proof. These programs have the limits of those with input and output, below.

This theorem leaves open that the compiled program evaluates to the result. With `checked` the command and `validate` first look for the premises of
[`Hydropus.class_correct`](../proof/Hydropus/EndTheorems.lean), which asks for no evaluation: where the declarations of the program prove the result of a call, the
module returns it. It also covers functions that are replaced by equal ones. The search takes up to a minute for small programs. `--time-limit` bounds it, and the command says at
which declaration it stopped. Functions by well-founded recursion are outside this theorem.

Some first-order types are outside the theorem or do not compile:

* Values of nested inductive types (`structure Rose where kids : List Rose`), of `Char` and of `Array` compile. No theorem covers a program with arguments, or with input and output, that has a nested type:
  the command warns, and with `checked` it refuses the program. With `Char` the theorem applies.
* The command does not compile a program with an argument of type `String`: it reaches Lean's limit on heartbeats.

## Programs with input and output

[The theorem](THEOREMS.md#programs-with-input-and-output) covers the module of these executables and the calls that the driver makes. **The driver itself, in
C, is outside the theorem.**

A program has the type `Hydropus.IO.Prog Nat`. It is written in `do` notation, with `putNat` and `getNat`:

```lean
-- Echo.lean
import Hydropus.IO.Tree
open Hydropus.IO MonadNatIO

def echo : Prog Nat := do
  let x ← getNat
  putNat x
  putNat (x + 1)
  return x + x
```

```
$ lake exe hydropus exe Echo.lean --entry echo --io program -o echo
$ echo 3 | ./echo
3
4
6
```

The executable reads decimal numbers from the standard input, separated by white space, and prints each number of `putNat`, and then the
result. All numbers that pass between the program and the outside are below `2^63`. An operation is a code and an argument, and
`Prog.call code arg` performs it. The driver knows three codes, which have names in [`Prog.lean`](../proof/Hydropus/IO/Prog.lean):

| Code | Name | Operation | Response |
|---|---|---|---|
| 0 | `opPut` | prints the argument (`putNat`) | 0 |
| 1 | `opGet` | reads a number (`getNat`) | the number; at the end of the input the program stops |
| 2 | `opGetEnd` | reads a number or finds the end of the input | `n + 1` for the number `n`, 0 at the end |

With `--io function` the entry is a function `Nat → Nat`, and the executable takes the argument: `./f 7`. In a Lean file the option is
`#hydropus exe echo with { io := .program } to "echo"`. The option is for `exe`, `mlir`, `llvm` and `validate`, starts from kernel terms, and needs the module
with its own number functions. `mlir` writes the text of the theorem and `llvm` the LLVM IR, of the module that `exe` links with the driver; the driver is not in them.

The theorems need a function that is a definition with the declared type `Nat → Nat`: for `Nat.succ` or `fun x => x + 2`, name the term by a definition. They do
not cover functions that are replaced by equal ones; for `--io program` with `--checked`, `Hydropus.class_correct` does. The command warns if a program is outside, and refuses it with `--checked`, which also checks the typed
environment and compiles the program without replacements if the theorem needs that.

| Exit code | Meaning, beside those of every executable |
|---|---|
| 6 | a number of the program for the driver is `2^63` or more |
| 7 | an input or the argument is no number, or is `2^63` or more; for `opGetEnd` also if it is `2^63 - 1` |
| 8 | the program reads a number and the input has ended |
| 9 | an operation that the driver does not know; the message tells it from the 9 of every executable |
| 10 | the output cannot be written |

## Exchanging programs with Peregrine

A λ□ file must have no axioms, no coinduction, and no primitive floats, strings or arrays. A Rocq program is erased by Peregrine and
compiled by Hydropus, with the same back end and options as a Lean program:

```
$ peregrine erase program.v -o program.ast
$ lake exe hydropus exe program.ast -o program
```

For `run` and `exe` its result is a number. A result of the type `nat` is recognised. `--result unary` reads a number of another type with the
constructors of `nat`, `--result bool` prints a Boolean as 1 or 0, and `--result N` applies a function from `nat` to `nat`. With these options the
command refuses a program if it cannot tell that the result has this type, or if the file has several types `bool` or `nat`.
`validate` names the type of the result, and says whether the [theorem for λ□ files](THEOREMS.md#programs-from-files) applies. A program that the
code generator with reference counts refuses is compiled without them, with a warning; it frees no memory.

A Lean program is erased by Hydropus, and Peregrine compiles the file to one of its targets:

```
$ lake exe hydropus erase Sort.lean --entry third -o third.ast
$ peregrine wasm third.ast -o third.wasm
```

`hydropus run` refuses a file that `hydropus erase` wrote if the program defines functions of Lean's library that the route from λ□ takes for
operations of the run-time system. Compile the Lean file instead.
