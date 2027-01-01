# Theorems

Four theorems, in [`EndTheorems.lean`](../proof/Hydropus/EndTheorems.lean), say that the MLIR text which the command makes is that of a module that is correct. `validate` names
the one that applies. The program that runs comes from the LLVM IR, a text of the same module with other names. `accepted_correct` takes the conclusion of the four to this text: see
[below](#the-text-of-the-theorem-and-the-text-that-runs).

| Theorem | Programs | What is open |
| --- | --- | --- |
| `kernel_correct` | the kernel front: a number, a function, input and output, arguments of first-order types, nested types | that the prepared program has the value, or performs the operations |
| `compiler_correct` | the front `.compiler`, from the code of Lean's compiler | that the kernel term has the value |
| `file_correct` | λpure and λ□ files | that the program of the file computes the number |
| `class_correct` | [the class](#the-class), from the kernel | nothing for a number; for input and output that the typed environment proves an equation for each run |

For nested types the first two theorems leave open one more point: that a compiled body and its function have the same value in Lean's logic. See [below](#nested-types) for what is proved.

For a program with a number, `validate` tries to compute the open premise of the first two theorems. Where it says that the value *holds*, `kernel_correct_run` and
`compiler_correct_run` are the theorems, and no premise is open. A program without a value gets "does not apply", with the construct at which the run stops. See
[the value of the program](#the-value-of-the-program).

A module that is correct returns the value, or an operation of the model of its run fails ([`Output.Correct`](../proof/Hydropus/Correct.lean) for a number,
[`Output.Runs`](../proof/Hydropus/IO/Run.lean) for a driver). [`Output.CorrectArr`](../proof/Hydropus/ArrContract.lean) follows, with kernels that are linked.
Every premise on the program that is not in the last column is computed. `compiler_correct` uses the axiom `Cardinal.exists_inaccessibles`, and `class_correct` has a tower of inaccessible
cardinals as a premise; the other two assume neither. The earlier theorems of the command are lemmas of these four, and
[`EndInstances.lean`](../proof/Hydropus/EndInstances.lean) proves the statement of each of them from the four.

## The text of the theorem and the text that runs

The four theorems are about the MLIR text, which `hydropus mlir` writes: this text is the print of a module, and the module is correct in the semantics of VeIR. What `run` and `exe` give to
`clang` is another text, the LLVM IR that `hydropus llvm` writes. With the printer of Hydropus, the default, it is the print of `llvmModule` of the same module, where each function that the
program defines has the prefix `hyd.`, and each label of the module's own number functions the suffix `.b` ([`Labels.lean`](../proof/Hydropus/Print/Labels.lean)). The rest of this section
is about this printer. With `--llvm-printer mlir` the LLVM IR comes from `mlir-translate`, for the module with the prefixes alone (`tagModule`), and no theorem here is stated for it.

Computed for each program, before `mlir` writes the MLIR text: the module of the theorem is inside what the verified reader takes back (`printableB`). Computed before the LLVM IR is written or
compiled, and by `validate`: the same for the module with the new names, and that VeIR builds this module (`buildModule`; [`checkPrintable_llvm`](../proof/Hydropus/Accept.lean)). If the first
check fails where the others hold, as for a λpure function with the name `llvm.foo`, then `validate` says that `mlir` refuses the program.

Proved:

* A text that passes its check determines its module up to the sign of its constants: a verified reader gives the module back with each constant as the signed number of the same bits
  ([`readMlir_print`](../proof/Hydropus/Print/MlirProof.lean), [`readLlvm_llvmText`](../proof/Hydropus/Print/LlvmModule.lean)). The signs do not matter: VeIR builds the same module for the
  one that the reader finds (`buildModule_signed`, `llvmText_builds`).
* The renaming loses nothing: a function takes the module of the LLVM IR back to that of the theorem (`undo_llvmModule`).
* **The LLVM IR of an accepted code is correct** ([`accepted_correct`](../proof/Hydropus/LlvmCorrect.lean)). Let `acceptCode` accept the code of an output that is correct for the number `n`, as
  the four main theorems say. Then the LLVM IR reads back, and VeIR builds a module from what the reader finds (`LlvmOf`). The run of this module returns `n` and frees what it allocated, or an
  operation of the model fails. The theorem holds
  * for every start memory (`StartOK`): the objects lie below `2^64` and none of a positive size is at address 0, each function of the module has a symbol with an address of its own, and there are no other
    symbols and no live objects of stack frames that have ended. So a linker may choose the addresses. VeIR's own start is such a memory (`LlvmOf.own`).
  * for all linked functions that meet the contracts which the main theorems assume. No further property is asked of a kernel.
* **The same with named causes** ([`accepted_returns`](../proof/Hydropus/LlvmReturns.lean)), for a module with its own number functions, as `Output.Returns` states it for the MLIR text, and for
  kernels that return on all arrays below some address. The run returns `n`, or one of the [causes](#numbers-of-any-size) holds at the start memory. This statement does not mention the model.
* **For the several calls of a driver** (`accepted_runs`), for a module that is written whole: what the driver gets from the module of the MLIR text it gets from that of the LLVM IR.
  [`sha256_command_llvm`](../proof/Hydropus/Entry/ShaLlvm.lean) is the instance for the SHA-256 command. For programs with arrays there is
  [`accepted_arrays`](../proof/Hydropus/ArrayLlvm.lean).

In the second case of `accepted_correct` the model has the names of the main theorems. It runs over the same linked functions and the same memory under these names
([`backExt`, `unMem`](../proof/Hydropus/Print/RenameBack.lean)). There a linked function fails where it fails in the run of the LLVM IR (`backH_fail`), and also where it changes the symbols, or
the address or the frame of an object. No kernel does this where its contract applies.

An older theorem, [`llvmModule_alike`](../proof/Hydropus/Print/RenameBuild.lean), compares all outcomes of the two modules and not only a run that returns, for linked functions that do not
depend on the symbols.

Not proved:

* That LLVM reads the LLVM IR as the verified reader does, and that it gives these lines the meaning that VeIR gives to the module. This includes what the text leaves to LLVM: the data layout,
  with pointers of 64 bits, the alignment of `alloca`, and the attributes of functions.
* That `clang` and the linker are correct, and that the linker joins each declared name with the function that the contract is about.
* That the C code of the run-time system meets its contracts, and that the C code of a driver makes the calls of the theorem. In the model an allocator never gives an address twice; `malloc` does.
* For a program without reference counts (λ□ files that the checked code generator refuses), and for `--llvm-printer mlir`, no theorem here is about the LLVM IR.

The machine stack is outside the model: a run whose recursion is too deep for the stack of the system stops, and no theorem speaks about it.

## Forms of the main theorem

`kernel_correct` gives a structure, `KernelRight`, and `validate` names the parts that it uses: `value` for a number, `replaced` for replaced functions, `names` for
operations with new names, `uses` for a function, and `driver` for input and output.

The three checks are `prepCheckD` (typing and the preparation), `frontEndB` (built-in operations) and `frontChecksCB` (erasure).
The main theorem comes from [`prep_pure_all`](../proof/Middle/Inline/Hyd/PrepText.lean), which speaks about the
user's program and the prepared one, and gives the value of the λpure program. For the module for numbers [below `2^63`](#numbers-of-any-size) there are also `prep_value`, in the same file, and, for a
program that needs no preparation, at the default options of that route, [`leanVeirHyd_text`](../proof/Middle/Inline/Hyd/Front.lean).

* **Replacements.** For a program in which functions are replaced by equal ones, [`repl_value`](../proof/Middle/Inline/Hyd/PrepEq.lean) says that
  the equation of the user's term and the value has a proof in the typed environment. Its check is `replCheckD`. If the user's term is a number `n` by
  definition, then the equation of `n` and the value has a proof there too (`ReplOK.unique`).
* **Theorems by their statement.** A theorem of the program whose proof the typed environment refuses, or whose proof needs more than 300 further
  declarations (all proofs together: 400), is an axiom with Lean's statement in the user's program of the theorem (`UserSource.axioms`), and so is an inductive proposition that it refuses, such as
  `Acc`. Where the statement is not directly a proposition of the semantics (`¬ p`, `a < b`), the theorem `T` stays a theorem there, and its proof is the axiom `T._stated`, with the same
  statement and a name that is new; the lists name both. This is one [rule](../proof/Middle/Inline/Hyd/Statement.lean) for both fronts and for nested types. The theorem then says that the value is right in this program with
  axioms. The text that Hydropus writes is the same. `validate` names these axioms; for them only the check by Lean's kernel is left.
* **Termination.** For programs over `Nat` and `Bool` with functions, the recursors of the two types and definitions
  ([`CTyped`](../proof/Middle/Typed/Typing.lean)) the value exists and is unique. For this fragment
  [`typedVeirHyd_of_front`](../proof/Middle/Inline/Hyd/Front.lean) does not assume that the program has a value. It has two more checks, and
  the hypothesis that the term has the type `Nat` in Metalean.
* **Specialisation.** The copies of functions for known function arguments keep the number that a program returns, for every table of copies
  ([`specWith_num`](../proof/Middle/Inline/Spec/Sim.lean)). So do the versions with all parameters of functions that match first and then return
  a function, for every table of such functions ([`arWith_num`](../proof/Middle/Inline/Arity/Sim.lean)). So do the removal of parameters that are not used and the merging of
  equal functions, for every table and every target program ([`dpeWith_num`](../proof/Middle/Inline/Dpe/Sim.lean)). All three assume that each builtin takes numbers to a number (`NumPrims`), as those on `Nat` do. No theorem says that any of
  these steps keeps divergence.
* **Two programs.** For the code generator without reference counting there are theorems about a
  [sorting function](../proof/Middle/ComposeK/Iface18/EndCmp.lean) and about [red-black trees](../proof/Middle/ComposeK/Iface19/EndRB.lean), each
  at one input.

The proof goes pass by pass, on the pattern of [CompCert][compcert] and [CertiRocq][certirocq].

## The class

A check ([`accept`](../proof/Hydropus/Complete.lean)) builds a typed environment of the declarations of a program and tests that they belong to a class of programs. For a program
of the class `class_correct` proves what the other theorems leave open.

* **A number.** There is a number `n` that is the value of the term in every standard environment of its declarations, and the module is correct for `n`. `validate` tries this
  theorem where `kernel_correct` does not apply, and the option `guarantee` compiles only the programs that it covers, or programs with nested types for which the value was
  computed. The theorem is about the program without replacements. If `run` compiles another text with the same options, `validate` says that no theorem applies to this one, with exit code 1, and
  names the option `guarantee`.
* **Input and output, and functions.** For each list of responses there is one run, and the driver gets it from the module. If the typed environment proves for this list the
  equation that says which operations the program performs, then it is that run. The option `checked` asks for this theorem.

The premises on the program are computed, within the option `timeLimit`. The declarations of the theorem are those of the prepared program with these changes
([`modelView`](../proof/Hydropus/ModelView.lean)), and `validate` counts the declarations that differ from Lean's: `Acc` is a definition, which Lean proves equivalent
([`AccModel.lean`](../proof/Hydropus/AccModel.lean)), a definition that ignores a text is unfolded, and a string literal is `String.ofList` of its characters, as Lean's kernel reads
it ([`expand`](../proof/Hydropus/StrView.lean)). An equation of a function by well-founded recursion can have another proof ([`proofView`](../proof/Hydropus/WfProof.lean)). The
operations on strings are those of Lean's definitions. A program is outside the class if the proofs in these definitions are, or if their check takes too long, as for `String.length`: proofs by `omega` are accepted, in seconds to minutes each, and there are many. The theorem assumes a tower of inaccessible cardinals (`Cardinal.exists_inaccessibles`).

## The comparison of the kernel term and the LCNF program

Let the comparison `certB` accept, with some certificate, the λ□ program that erasure makes from the kernel term together with the LCNF program
that Lean's compiler front end made, and let the LCNF program pass the check `lcnfCheckT`. If the λ□ program evaluates to the number `n`, then
the LCNF program evaluates to `n` ([`runSound_certB`](../proof/Middle/LcnfCert/Sound.lean)). The certificate comes from
a [search](../proof/Middle/LcnfCert/Search.lean) that is not trusted.

The comparison is computed for each program, by `validate` and by the option `--checked`. Without the option Hydropus compiles from the
LCNF code and warns that the checks were not computed. The theorem holds for every sound comparison
([`lcnfVeirHyd_related`](../proof/Middle/Inline/Hyd/LcnfMode.lean)). Where the search finds no certificate, `validate` names the call at which it stops.

A literal above 65536 is not written in unary in the λ□ program: it is a constant whose body is made from its binary digits, and a second run of the
eraser relates this program to the source ([`LitRun.eval`](../proof/Middle/LcnfCert/Lit/Run.lean)). For such a program the declarations in the
theorem (`P.x.s.P`) contain besides those of the user a definition with each of these literals as its value.

The theorem `compiler_correct` compares with one of four sources, and `validate` names the one that it used:

* **The kernel term**: the user's term with all its declarations.
* **The kernel term with theorems as axioms**, where the typed environment refuses a proof of the program. The theorems
  that it refuses, or whose proofs are not tried, are axioms then, by the rule above, and so are propositions such as `Acc`, the scripts of default proofs and functions with `String` in their type. Only Lean's kernel
  checks these. This form covers recursion on a measure in `Nat`, `xs[i]?` and `for i in [0:n]`. `validate` lists the axioms, and says which of them stand
  in the program outside proofs: about a program that computes with one of these the theorem says nothing. Recursion on other well-founded relations has no value in
  the semantics of the theorem, and `validate` refuses it.
* **The kernel term with replacements**, where Lean's compiler has replaced functions, such as `List.map`. The second part of the theorem relates this term to the user's.
* **The kernel term with nested types.** A translation without nested types is compared with the program twice: with the kernel term, and with its λ□ program.

All four assume that the source has a value in the semantics [`SrcEval`](../proof/EraseProof/Spec.lean), and say nothing about a program without one. Two rules matter here:

* A recursive function has a value only with all its arguments ([`recConst_noValue`](../proof/Middle/Inline/Hyd/LcnfEta.lean)). Lean's instance of `+` on `Nat` is
  `⟨Nat.add⟩`, without arguments, so the kernel term of the theorem has `⟨fun a b => Nat.add a b⟩` instead ([`expandSource`](../proof/Middle/Inline/Hyd/LcnfEta.lean)). Lean's
  kernel checks that the two are equal.
* A cast along an equation (`Eq.rec`) has no value. Lean uses such casts in the matches on types with indices, in some on literals, and in proofs: the
  `for` loop over a range `[a:b]` passes one to its next step, and that over a list a proof with a match on `∃`, which has no value either. A theorem is a value. So if the test finds
  no value for the kernel term, such a proof is a theorem of its own in the program of the theorem ([`proofsOutSource`](../proof/Middle/Inline/Hyd/LcnfThms.lean)). Lean's kernel checks it, and that the new body of the function is equal to the old one; `validate` says how many there are.

The first form also says that the user's term is equal to the number `n` in the typed environment (`NumOf`), and so does the third for its program with replacements. In these forms a
function whose compiled code does not satisfy its equation, as far as Lean's kernel sees, fails the check `recClaim`.

None of the four covers a program whose LCNF code uses `Array` (see [below](#programs-with-arrays)), the operations of `UInt8` to `UInt64` or `USize`, quotients, `partial`, a large literal in a function
with universe parameters, or a nested type together with a function that Lean's compiler has replaced (`List.map` on the children of a tree).

Before the comparison, `validate` builds the typed environment of the kernel term, which writes a literal in unary. It takes no literal above
100000 ([`litMax`](../proof/LcnfProof/ProgModel/EnvBuild.lean)), and `162 % 300` already fails. The theorem of the kernel front has no such limit.

### Programs with arrays

With the front `.kernel`, a program with arrays, byte arrays or strings gets [`compile_correct_prims_replaced`](../proof/Hydropus/ArrayKernel.lean) or, with machine words, `compile_correct_prims_words_replaced`. They relate the user's kernel term to
the text, as `kernel_correct` does for a program with replacements: the functions of `Array` are replaced by others, with a proof that they are equal.

With the front `.compiler`, a program whose code calls the functions of `Array`, `ByteArray`, `Char` or `Float` that Lean implements in C gets [`compile_correct_arrays`](../proof/Hydropus/Array.lean). It starts from
the output of Lean's compiler, in which an array is then a list: if the computed checks hold and this program of LCNF returns the number `m`, then the text is that of a module that returns `m`, of any size, and leaves no
other object, or an operation of the model fails. Not proved is that this output computes the value of the kernel term. An operation on machine words that meets a number above `AsmNat.smallMax` has no result in this semantics, and then the theorem
says nothing. `validate` lists what the theorem assumes beside this.

## The value of the program

`kernel_correct` and `compiler_correct` have the premise that the source has a value in a semantics, `SrcEvalMA` or `SrcEval`. A program can run and have none. `validate` follows the
rules of the semantics on the program of the theorem ([`hasValue?`](../proof/Middle/Inline/Hyd/HasValue.lean)), for both fronts and all forms, and says one of these:

* **FAILS**, with the construct at which no rule applies. The theorem does not apply. Such constructs are a cast along an equation, a recursion that Lean's kernel does not reduce (on a
  relation that is not a measure in `Nat`, or `partial_fixpoint`), and a match on a proof whose constructor has fields, such as `∃ k, n = 2 * k`. Where the type of the proof is a structure,
  such as `0 < n ∧ n < 10`, the match takes projections, and has a value. With the front `.compiler` a cast or such a match inside a proof does no harm, for the proof is a theorem there.
* **holds**, with the value: an evaluator with a soundness theorem computed it. No premise on the value is left open (`kernel_correct_run`, `compiler_correct_run`, and for nested types
  `compile_correct_nested_run`, `compile_correct_compiler_nested_run`). The semantics unfolds a recursive function only where the call is equal by definition to the body in the typed
  environment of the theorem. The evaluator checks this for each call of the run, with one of three checkers, among them the one that made the environment ([`convOracle`](../proof/Middle/Inline/Hyd/TypedValue.lean)).
* **tested, not proved**, with the value: the test finds it, but the evaluator lacks a rule or the run is too long for it. No theorem is proved about the test, so the premise stays open.
* **not computed**, for one of these reasons, which `validate` gives. The check of a call does not accept it within its bound, or a number above 50 is in such a call
  (`convLits`). The run is longer than the limit of the test, or the test has not ended after a quarter of `timeLimit`, at most 60 s
  (`valueWithin`). The program is a function or has input and output. Where the run is longer than the limit, and for such a program, `validate`
  names the definitions with a part that has no value.

## Nested types

For a program with nested types there is no typed environment of the user's declarations. The theorems then say, on both fronts:

* The declarations of the program are those of the view of Lean's environment (`ViewAgrees`).
* Each compiled body is convertible to the right side of the equation theorem of its function (`BodiesOK`, by the check [`eqnsB`](../proof/Middle/ComposeK/NestFront/Eqns.lean)). The
  relation ([`Conv`](../proof/Middle/ComposeK/NestFront/Conv.lean)) has β, ζ, η, the values of definitions, and the exchange of proofs. It does not relate two different numbers
  (`Conv.lit_inj` for literals; `Conv.num` for numbers in unary, where `Nat.zero` and `Nat.succ` are constructors in the view, `Rigid`).
* If the program has the value `n` in the semantics, the module is correct for `n`. With the front `.compiler` the term of the translated program is also equal to `n` in the typed
  environment of the translation (`NumOf`).

Not proved: that a compiled body and its function have the same value in Lean's logic. It follows from `BodiesOK` by facts that stand outside the theorem: Lean's kernel has typed the
right side and checked the proof of the equation, which `validate` asks for and reports, and convertible terms of one type are equal.

## Memory

For Lean programs and λpure files Hydropus counts references, as Lean does. There are three theorems that the run returns the value and
frees every object that it allocated, or the model of the run fails. Each is about one code generator, with its own computed checks:

* every function [owns its arguments](../proof/Middle/RouteRR/Rc0/Front.lean);
* arguments that are only read are [borrowed](../proof/Middle/RouteRR/RcB/Front.lean);
* the memory of a dead constructor is also [used for the next one](../proof/Middle/RouteRR/RcR/Front.lean), the method of
  [Ullrich and de Moura][beans]. The command uses this code generator.

The counter of an object has 32 bits. The function that adds a reference tests for an overflow, and stops the run when an object gets its
`2^32`-th reference. The third theorem therefore has no hypothesis on the number of references: the model of the run fails in this case. The
first two assume that the run handles fewer than `2^32` references in all.

For a further code generator, with its own arithmetic on large numbers, there is a theorem for
[numbers of any size](../proof/Middle/Inline/Hyd/Runtimes.lean). It assumes that the functions on arrays of machine words compute the right
result (`KernelRuns`), and that the run handles fewer than `2^32` references in all. The command does not use this code generator.

## Numbers of any size

The conclusion of the theorems of the command is [`Output.Correct`](../proof/Hydropus/Correct.lean), and the field `big` of the output selects one of two forms.

* **Any size**, the default: [`Route.CorrectPart`](../proof/Middle/Inline/Big/Used.lean) for the part of the module that a run can reach, and
  [`Route.CorrectBig`](../proof/Middle/Inline/Big/Route.lean) for the whole module, which is written for programs with input and output. For every heap limit, and all allocators and kernels that meet
  their contracts (`NumLink`), the run returns the number and leaves only its objects, or an operation of the model fails.
  The kernels are used for some products below `2^63` too.
* **Below `2^63`** ([`Route.Correct`](../proof/Middle/Inline/Hyd/Route.lean)), with `--numbers small`, and for a program that the check of the first form refuses.  The model fails at each number of `2^63` or more, and where `lean_nat_overflow_mul` of the run-time system, about which nothing is assumed, does not give the
  product of large factors.

**Kernels on arrays of words.** A primitive of the table `PureVeir.arrCalls` (one, the block step of SHA-256) calls a kernel that is linked. The first form
holds without a premise about it: the model fails at the call of a kernel that does not meet its contract (`KernelSpec`). With the contracts of the kernels
that the text names (`ArrExt`), [`Output.CorrectArr`](../proof/Hydropus/ArrContract.lean) has the model with the linked kernels, and `Output.Correct.arr` derives it
from each theorem of the command. No theorem says that the C code in `runtime/` meets the contract. With `--numbers small` the command refuses a program that calls such
a primitive. In the first form it writes a text only if the model has each function that the program calls (`Route.bigText_answers`).

**Causes of a failure.** [`Route.returnsBig`](../proof/Middle/Inline/Big/Returns.lean) is about the first form, for kernels that return on all arrays below some address.
The run returns the number, or one of these holds: the memory is too small, the run counts `2^64` bytes, an exponent or a shift is `2^64` or more, the bound on
the counts reaches `2^32`, or the run makes or applies a closure. For a program with input and output whose closures each lack one argument, `kit_returns` [excludes every
cause](#runs-that-return) by premises on the memory and the kernels.

## Programs with input and output

An executable made with `--io` applies closures of the module. The parts `uses` and `driver` of `kernel_correct` are about such an executable. They assume the three checks of
the main theorem and one on the form of the main term (`isFunB` or `kitOf`, and `plainB`). There is no check for the calls of the driver. The names below are those of
the lemmas, in [`Open.lean`](../proof/Hydropus/IO/Open.lean).

* **A function** (`input_correct`). At every input `m` below `2^63`: if the prepared program at `m` evaluates to `n`, then the user's function at `m` is `n` by
  definition and no other number, and the driver gets `n`, of any size, from the module.
* **A program with operations** (`tree_correct`). For every list of responses: if the prepared program gives certain operations and a result, with
  numbers below `2^63`, then the user's program gives them by definition and no others, and the driver gets the same operations in the same order and the same
  result, and leaves no object.
* **A run that fails on the model** (`tree_log`). The operations that were performed before are the first ones of the source. This bounds the operations of the
  module from below only.

In all three an operation of the model can fail instead, for each heap limit; `kit_returns`, [below](#runs-that-return), has premises under which the run returns. The allocators and the
kernels are assumed to meet their contracts (`NumLink`). **The theorems speak about the calls that the driver makes (`runObs`, `drive`), and not about its C code.** Nor does a
theorem link the operations of the typed program to those of the tree in Lean: this is a premise of
[`tree_correct_env`](../proof/Hydropus/IO/AlgebraCorrect.lean).

**A law for all inputs.** If a theorem in Lean says for every input `x` which operations a driver finds (`askTrace … = (ops x, res x)`), then
[`Proved.law_correct`](../proof/Hydropus/Entry/RunLaw.lean) gives these operations from the module at each `x` at which the typed environment proves this equation. The other
premises are computed once, for the program. The instance [`sha_correct`](../proof/Hydropus/Entry/RunLaw.lean) is SHA-256 of a message that is read: the module writes the digest,
or an operation of the model fails, with the contract of the linked block step. No theorem gives the proof in the typed environment from the one that Lean's kernel has checked.
[`sha256_command_digest`](../proof/Hydropus/Entry/ShaCommand.lean) states this for the command that `--io program` compiles, for a linked side with a given block kernel, and
`digest_eq_fold` gives the digest by the block step of pure-veir, in which the contract of the kernel is written.

[`two_correct`](../proof/Hydropus/IO/Instance.lean) and [`echo_correct`](../proof/Hydropus/IO/InstanceKit.lean) are instances, with the premises about the source
evaluated by Lean's kernel.

### Runs that return

The theorems above have a second case, in which an operation of the model fails. Here it is excluded by the cost of the run: `R` references and `A` bytes, the sum of all allocations
([`DriveCost`](../proof/Hydropus/IO/DriveCost.lean)). Both are functions of the program and the responses, and `driveCostOf` computes them.

* **From the class** ([`kit_returns`](../proof/Hydropus/IO/ReturnsKit.lean)). Let a program with input and output be in [the class](#the-class), and let each of its closures lack exactly one argument
  (`oneRunB`). Both are computed. Then for every list of responses there are operations and a result, which are those of every run that a standard environment knows. If their numbers are below
  `2^63`, the run has a cost `R`, `A`, and the driver gets the operations and the result from the module, which leaves no object, whenever (`Output.DriveReturns`)
  `R` is below `2^32`; the seven kernels for numbers return, with the right results, in memories whose addresses end below some `B` (`EvalKernels`); the kernels on arrays meet their contracts (`ArrExt`) and return one
  word there (`ArrReturns`); and from the end of the globals `A` bytes are free below the heap limit, below `B` and below `2^64`. As for `class_correct`, a tower of inaccessible cardinals is assumed.
* **From a cost** ([`drive_returns`](../proof/Hydropus/IO/ReturnsDrive.lean)). The same step without the class and without the cardinals, for a module that passes the checks of the command and whose closures
  each lack one argument: under the same premises on `R`, `A` and the kernels, a run on λpure with the cost `R`, `A` and numbers below `2^63` gives a run of the model that returns the same operations and result,
  at some bounds and all larger ones.
* **The SHA-256 command** ([`sha256_model_returns`](../proof/Hydropus/Entry/ShaReturns.lean)). For the computed certificate `p` of the command in the class `oneRunB`, and each message of fewer than `2^61` bytes for
  which the typed environment proves the equation of the run (`RunProved`), the run has a cost, and under the premises of `kit_returns` on `R`, `A` and the kernels the driver gets the digest. `RunProved` was
  computed for the empty message and for `abc`. `sha256_linked_returns` has, in place of `ArrReturns`, code of a machine for the block step that meets its contract (`Meets`, `Linked`), with the code and its stack above
  `B`. [`sha256_code_returns`](../proof/Hydropus/Entry/ShaReturns.lean) is this with numbers: the code at `2^48`, the stack pointer at `2^47`, `B = 2^40`, the heap limit `2^64`, for a machine where a call writes at
  most 16 bytes below the stack pointer and no argument of the block step is on the stack. `sha256_good_returns` shows that the premises on the memory and the kernels hold together.

## Programs with first-order types

A program with arguments and a result of [first-order types](GUIDE.md#arguments-and-results-of-first-order-types) is compiled as a program with operations, which
reads the words of its arguments and writes those of its result.

* **The module** ([`entry_correct`](../proof/Hydropus/Entry/Correct.lean)). For every list of argument trees, with fewer than `2^62` words, and every result: if the
  prepared program at these arguments ends with this result, then the user's program does so by definition, and the driver gets the words of the result from the module,
  which leaves no object. The premises and the limits are those of `tree_correct`, above. `obs_correct` is the statement for any observation. From it follow
  `input_correct` and `closed_correct`, for a closed term of the type `Nat` in a module with its own number functions.
* **The program in Lean** (`law_trace`). If the program takes the trees of the arguments to the tree `v`, then in Lean its operations are those that write `v`. The
  option `checked` proves the premise for each program and all arguments, with `v` the tree of `f a₁ … aₙ` ([`Law.lean`](../proof/Hydropus/Entry/Law.lean)).

* **Without an evaluation of the source** (`class_correct`, with the option `checked`; the lemmas are [`Proved.entry_correct` and `Proved.tree_correct`](../proof/Hydropus/Entry/Proved.lean)). For a class of
  programs there is a standard typed environment of the declarations such that for every call: if it proves the equation `run F (F 0) responses = operations`
  ([`RunEq.lean`](../proof/Hydropus/IO/RunEq.lean)) for the program as it was written, then the driver gets the words of the result from the module, which leaves no object, or an
  operation of the model fails. The program may have replacements by equal functions. All premises on the program are computed (`Proved`); the theorems assume a tower
  of inaccessible cardinals. In Lean the equation follows from the law of the program, for all arguments ([`runCall`](../proof/Hydropus/Entry/TotalOne.lean)).

**What joins the two.** For `entry_correct` that the operations in Lean are those of the prepared program in the typed environment is a premise, as for `tree_correct_env`. For
`Proved.entry_correct` the step that is left is that the typed environment proves the equation which Lean's kernel has checked. The
relation between a value and the memory is by the words that the driver gets, and not by a relation on objects.

## Programs from files

λ□ is the language of [MetaRocq][metarocq]'s verified extraction. Hydropus reads and writes λ□ programs in the file format of
[Peregrine](https://github.com/peregrine-project/peregrine-tool).

* **λ□ files to Hydropus.** Hydropus compiles λ□ programs without axioms, coinduction, and primitive floats, strings or arrays. The tests
  have programs of Rocq. If the program computes `n`, then the text that Hydropus writes is that of a module that is correct for `n`, in the
  sense of the main theorem (`file_correct`). The number `n` is read from the value of the program: a
  machine integer, a number of Rocq's type `nat`, a Boolean, or the value of a function at a number. Constructors lose their type parameters,
  as for Lean programs, and the theorem covers this step. It holds with and without the optional passes `instances`, `oneField` and `closedFix`. If the
  code generator refuses a file, Hydropus tries it with the option `reuse := false`, and the theorem holds at the options that it takes
  ([`emitFile_ok`](../proof/Hydropus/Correct.lean)). This is also so for λpure files.
* **λ□ files without reference counting.** A program that this code generator refuses is compiled without reference counts. If the checked
  route accepts it and it evaluates to a value built from constructors, then the run of the module returns a representation of this value or
  runs out of memory. The theorem assumes a run-time system that meets [`RuntimeContract`](../proof/Middle/Contract/Bump.lean) and whose model is
  adequate for the module ([`lbox_veir_correct_split`](../proof/LBoxEntry/Split.lean)).
* **λpure files to Hydropus.** Hydropus reads the λpure files of `peregrine lean-ir`. If the program computes `n`, then
  the text that Hydropus writes is that of a module that is correct for `n`, in the sense of the main theorem
  (`file_correct`).
* **Hydropus to λ□ files.** `hydropus erase` writes a Lean program as a λ□ file. The reader of Hydropus gives back every printed program
  that has no free variables ([`parse_print`](../proof/LBBoundary/Parse/Program.lean)).

## From the kernel to typing

[con-leche](https://github.com/leanprover/con-leche) is a checker for the declarations of Lean, written in Lean. Let con-leche accept a base
of declarations followed by a list of definitions. Then the definitions are well typed in Metalean
([`accept_progEnvI`](../proof/ConLecheBridge/Accept/CLAccept/Ind/LeanInd.lean)). The theorem assumes the following (`LHypsI`):

* the base is well typed in Metalean and corresponds to con-leche's environment;
* some rules of con-leche hold in Metalean ([`Open`](../proof/ConLecheBridge/Accept/CLAccept/Carve/Open.lean)), among them those for recursors,
  for projections and for arithmetic on literals;
* the two translations of each definition to Metalean agree;
* the definitions are safe and not mutual.

[metarocq]: https://doi.org/10.1145/3706056
[certirocq]: https://certirocq.org
[compcert]: https://doi.org/10.1145/1538788.1538814
[beans]: https://doi.org/10.1145/3412932.3412935
