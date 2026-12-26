import PureVeir.Proof.KnotRt

/-!
# The main simulation as one statement

Peregrine's proof of its theorem `LambdaANF_to_LLVM_correct` is organised around one statement,
Peregrine's `sim_exp_statement` (`theories/CodegenLLVM/LLVM_toplevel_link.v:955`): for every instance of
the section variables of the Rocq section `Simulation` in `LLVM_sim.v` satisfying its hypotheses, every
terminating source evaluation is simulated (`sim_stmt` there). Peregrine's `sim_exp`
(`LLVM_sim_exp.v:97`) proves it by induction on the big-step relation `bstep_e` of λANF, one case lemma
per constructor (`LLVM_sim_cases_*.v`), and its `main_correct_of_sim` (`LLVM_toplevel_link.v:1129`)
derives the theorem from the statement.

The Lean route's main simulation is pure-veir's call knot `knot2CE`
(`PureVeir/Proof/KnotRt.lean:637`). λpure's evaluation is fuel-indexed (`callDecl P n f vs`), so
"induction on the evaluation" is strong induction on the fuel `n`. This file gives

* `KnotHyp`: the section hypotheses of the knot (type map, arities, companions, the link of the
  model's functions to the program `KnotLinked2P`, the runtime entry points' names and models);
* `SimAt n` (Peregrine's `sim_stmt`, at fuel `n`): every call of a declaration at fuel `n` meets its
  specification `CallSpecT` and every call of a companion meets `CloSpecT`, for the model
  `knotCall2CE` at every fuel `k`;
* `SimKnotStatement` (Peregrine's `sim_exp_statement`): every instance of `KnotHyp` gives `SimAt n`
  for every `n`.

The cases are in `SimCaseApply.lean` (the emitted function `pg_apply_1`, which applies a closure to one
argument), `SimCaseDecl.lean` (a call of a declaration: its body compiled as a loop or as a CFG, or a
builtin), `SimCaseClo.lean` (a call of a companion, the emitted function that a closure of a declaration
points to); the induction is `SimKnot.lean`, the derivation of the back-end theorem
`TopLink.lean`.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof Lean Lean.Compiler.LCNF

namespace Middle.Contract

/-- **The section hypotheses of the knot** (those of `knot2CE`): the type map `T` of the
emitter, the arities and companion symbols of the result context `R`, the link of the model's
functions `fns` to the program `Pg`, the runtime entry points' names, and their models under the
runtime `E`. -/
structure KnotHyp (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (fns : List MFunc)
    (E : CallOracle) : Prop where
  ptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa
  int : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩
  arity : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar
  clo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo")
  ar16 : ∀ g ar, Pg.arity? g = some ar → ar < 2 ^ 16
  linked : KnotLinked2P R Pg fns
  names : RtNamesOK R Pg
  cloNames : RtCloOK R Pg
  models : RtModels R.nat E

/-- The declaration part of `SimAt`: every call of a declaration `g` whose λpure evaluation
terminates at fuel `n` meets its specification, for the model at every fuel `k`. -/
def SimDeclAt (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (fns : List MFunc) (E : CallOracle)
    (n : Nat) : Prop :=
  ∀ k g d ps rt, SigT Pg g d ps rt → CallSpecT R Pg (knotCall2CE T R Pg E fns k) g ps rt n

/-- **The simulation at fuel `n`** (Peregrine's `sim_stmt`): declarations and companions. -/
def SimAt (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (fns : List MFunc) (E : CallOracle)
    (n : Nat) : Prop :=
  SimDeclAt T R Pg fns E n ∧ ∀ k f, CloSpecT R Pg (knotCall2CE T R Pg E fns k) f n

/-- **The statement of the main simulation** (Peregrine's `sim_exp_statement`): for every instance of the
knot's section hypotheses, every terminating λpure evaluation is simulated. -/
def SimKnotStatement : Prop :=
  ∀ (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (fns : List MFunc) (E : CallOracle),
    KnotHyp T R Pg fns E → ∀ n, SimAt T R Pg fns E n

end Middle.Contract
