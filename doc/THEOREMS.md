# Theorems

The [README](../README.md) states the main theorem and the theorem for the output of Lean's compiler.

## Forms of the main theorem

The three checks are `prepCheckD` (typing and the preparation), `frontEndB` (built-in operations) and `frontChecksCB` (erasure); the bound on
the references that the run handles is `BudgetR`. The main theorem comes from [`prep_value`](../proof/Middle/Inline/Hyd/PrepText.lean), which speaks about the
user's program and the prepared one. For a program that needs no preparation it is also
[`leanVeirHyd_text`](../proof/Middle/Inline/Hyd/Front.lean), at the default options.

* **Termination.** For programs over `Nat` and `Bool` with functions, the recursors of the two types and definitions
  ([`CTyped`](../proof/Middle/Typed/Typing.lean)) the value exists and is unique. For this fragment
  [`typedVeirHyd_of_front`](../proof/Middle/Inline/Hyd/Front.lean) does not assume that the program has a value. It has two more checks, and
  the hypothesis that the term has the type `Nat` in Metalean. `BudgetR` stays a hypothesis.
* **Two programs.** For the code generator without reference counting there are theorems about a
  [sorting function](../proof/Middle/ComposeK/Iface18/EndCmp.lean) and about [red-black trees](../proof/Middle/ComposeK/Iface19/EndRB.lean), each
  at one input.

The proof goes pass by pass, on the pattern of [CompCert][compcert] and [CertiRocq][certirocq].

## The comparison of the kernel term and the LCNF program

Let the comparison `klSimE` accept the λ□ program that erasure makes from the kernel term together with the LCNF program that Lean's compiler
front end made, and let the LCNF program pass the check `lcnfCheckT`. If the λ□ program evaluates to the number `n`, then the LCNF program
evaluates to `n`, or it overflows 63 bits ([`klSimE_soundT`](../proof/Middle/HeadlineL/RunE.lean)). A program overflows 63 bits if it has a
value with unbounded numbers and none with 63-bit numbers.

The comparison is computed for each program, by `validate` and by the option `--checked`. Without the option Hydropus compiles from the
LCNF code and warns that the checks were not computed.

## Memory

For Lean programs and λpure files Hydropus counts references, as Lean does. There are three theorems that the run returns the value and
frees every object that it allocated, or the model of the run fails. Each is about one code generator, with its own computed checks,
and assumes that the run handles fewer than `2^32` references in all:

* every function [owns its arguments](../proof/Middle/RouteRR/Rc0/Front.lean);
* arguments that are only read are [borrowed](../proof/Middle/RouteRR/RcB/Front.lean);
* the memory of a dead constructor is also [used for the next one](../proof/Middle/RouteRR/RcR/Front.lean), the method of
  [Ullrich and de Moura][beans]. The command uses this code generator.

For a further code generator, with its own arithmetic on large numbers, there is a theorem for
[numbers of any size](../proof/Middle/Inline/Hyd/Runtimes.lean). It assumes that the functions on arrays of machine words compute the right
result (`KernelRuns`). The command does not use this code generator.

## Programs from files

λ□ is the language of [MetaRocq][metarocq]'s verified extraction. Hydropus reads and writes λ□ programs in the file format of
[Peregrine](https://github.com/peregrine-project/peregrine-tool).

* **λ□ files to Hydropus.** Hydropus compiles λ□ programs without axioms, coinduction, and primitive floats, strings or arrays. The tests
  have programs of Rocq. If the checked route accepts the program and the program evaluates to a value built from constructors, then the
  run of the module returns a representation of this value or runs out of memory. The theorem assumes a run-time system that meets
  [`RuntimeContract`](../proof/Middle/Contract/Bump.lean) and whose model is adequate for the module
  ([`lbox_veir_correct_split`](../proof/LBoxEntry/Split.lean)). These programs are compiled without reference counting.
* **λpure files to Hydropus.** Hydropus reads the λpure files of `peregrine lean-ir`. If the program computes `n` and the run handles fewer than
  `2^32` references, then the text that Hydropus writes is that of a module that is correct for `n`, in the sense of the main theorem
  ([`pure_file_correct`](../proof/Hydropus/Correct.lean)).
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
