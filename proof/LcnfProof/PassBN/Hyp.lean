import LcnfProof.PassBN.Env

/-!
# The simulation statement of pass B and its hypotheses

`AtomRel' lenv O v σ a`: the atom `a` that results from compiling a term holds a representation of
the value `v` in the λpure environment `σ`. A constructor without arguments is a pending constructor,
also when its arity is `0` (then `materialize` allocates `ctor` of size `0`), so a pending constructor
has fewer arguments than its arity, or both are `0`.

`TermOut`: what a compiled term establishes. Two points of the statement are needed for the
induction:
* the bindings `δ` that the code adds are restricted to the variables that the compilation allocated
  (`DomIn`): after a `let`, the environment of the body must still hold the variables of `Γ`, and an
  arbitrary `δ` may rebind them;
* the statement is in continuation-passing form, universal in `δ` (a continuation that succeeds
  from every admissible `δ ++ σ`), instead of `∃ δ, … ∧ ∀ k, …`. In a `case`, the branch runs in an
  environment that holds the join point, whose value contains the continuation `k`; with an
  existential `δ`, the value of the branch, chosen before `k`, would depend on `k`.

`CodeHyp`: the program contains the global `boxName` and the constructor wrappers (`WrapSem`), and
the operations on numbers are builtins. `AppOut`: applying related values gives related values.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure AsmNat

/-- The atom of a compiled term holds a representation of `v` in `σ`: a variable bound to a related
value, or a pending constructor with related arguments `vs`, where
`vs.length < arity ∨ (vs = [] ∧ arity = 0)`. -/
def AtomRel' (lenv : GlobalDeclarations) (O : Name → Option Origin) (v : EVal) (σ : IEnv) :
    Atom → Prop
  | .var x => ∃ w, IEnv.find? σ x = some w ∧ W lenv O v w
  | .pctor ind c arity xs =>
    ∃ vs ws mib oib cb, v = .con ind c vs ∧ xs.mapM (IEnv.find? σ) = some ws ∧
      List.Forall₂ (W lenv O) vs ws ∧ lookupCtor lenv ind c = some (mib, oib, cb) ∧
      arity = mib.npars + cb.nargs ∧ (vs.length < arity ∨ (vs = [] ∧ arity = 0))

/-- The context `ctx` and the atom `a` of a compiled term simulate the value `v` from `σ`
(continuation-passing form): every continuation `k` that reaches a result satisfying `Q` from
every environment `δ ++ σ` in which `δ` binds variables numbered in `[n, n')` and the atom holds a
representation of `v`, reaches from `σ`, after `ctx`, a result satisfying `Q`. -/
def TermOut (lenv : GlobalDeclarations) (P : IProg) (O : Name → Option Origin) (v : EVal)
    (σ : IEnv) (n n' : Nat) (ctx : Ctx) (a : Atom) : Prop :=
  ∀ (k : Code .impure) (Q : IVal → Prop),
    (∀ δ, DomIn n n' δ → AtomRel' lenv O v (δ ++ σ) a →
      ∃ m R, Impure.evalCode P m (δ ++ σ) k = .ok R ∧ Q R) →
    ∃ m R, Impure.evalCode P m σ (ctx k) = .ok R ∧ Q R

/-- `TermOut` for a variable. -/
def VarOut (lenv : GlobalDeclarations) (P : IProg) (O : Name → Option Origin) (v : EVal)
    (σ : IEnv) (n n' : Nat) (ctx : Ctx) (x : FVarId) : Prop :=
  TermOut lenv P O v σ n n' ctx (.var x)

/-- The global `n` is a wrapper of the constructor `info`: its arity is the number of fields, and a
call allocates the constructor with the arguments as fields. -/
def WrapSem (P : IProg) (n : Name) (info : CtorInfo) : Prop :=
  P.arity? n = some info.size ∧
    ∀ ws : List IVal, ws.length = info.size → Impure.callDecl P 3 n ws = .ok (.ctor info ws [])

/-- The globals that the compiler emits for every program: `boxName` and the wrapper of every
constructor of positive arity. -/
structure CodeHyp (lenv : GlobalDeclarations) (P : IProg) : Prop where
  box : ∃ x y, P.decl? boxName = some (mkDecl boxName [x] (letV y (.pap boxName #[]) (.return y)))
  wrap : ∀ (ind : InductiveId) (c : Nat) mib oib cb, lookupCtor lenv ind c = some (mib, oib, cb) →
    0 < mib.npars + cb.nargs →
    WrapSem P (ctorWrapName lenv ind c) (ctorInfo ind c (mib.npars + cb.nargs))
  /-- The operations of `natOps` are builtins of `P` (`natPrimsB`), not declarations. -/
  nat : ∀ op ∈ natOps, P.decl? op.name = none ∧ P.prim? op.name = some (op.ar, gI op)

/-- The application of related values evaluates to a related value. -/
def AppOut (lenv : GlobalDeclarations) (P : IProg) (O : Name → Option Origin)
    (vf va v : EVal) : Prop :=
  ∀ wf wa, W lenv O vf wf → W lenv O va wa →
    ∃ n w, Impure.applyVal P n wf [wa] = .ok w ∧ W lenv O v w

/-- **The hypothesis per lifted global**: the global `f` with the origin `o` applies as the
closure that it was lifted from. For `Origin.lam n b`: a `pap f us` that represents
`clos ρ na b` (`|ρ| = n`), applied to a representation of `va`, evaluates to a representation of
the value of `b` in `va :: ρ`. For `Origin.fix n mfix i`, likewise with the unfolding of the
fixpoint (`ApplyV.cfix`). The main theorems (`PassB3/Correct.lean`) use it for fixpoint globals
only; the `λ` case is proved there from `LamCode` (`app_clos_code`). -/
def CalleeSim (lenv : GlobalDeclarations) (P : IProg) (O : Name → Option Origin) (f : Name) :
    Origin → Prop
  | .lam n b => ∀ (ρ : List EVal) (us : List IVal) (va v : EVal),
      ρ.length = n →
      List.Forall₂ (W lenv O) ((freeAbove ρ.length 1 b).map (envAt ρ)) us →
      EvalEnv lenv (va :: ρ) b v → ∀ wa, W lenv O va wa →
        ∃ m w, Impure.applyVal P m (.pap f us) [wa] = .ok w ∧ W lenv O v w
  | .fix n mfix i => ∀ (ρ : List EVal) (us : List IVal) (va v : EVal),
      ρ.length = n →
      List.Forall₂ (W lenv O) ((freeAboveD ρ.length mfix.length mfix).map (envAt ρ)) us →
      ApplyV lenv (.cfix ρ mfix i) va v → ∀ wa, W lenv O va wa →
        ∃ m w, Impure.applyVal P m (.pap f us) [wa] = .ok w ∧ W lenv O v w

end LcnfProof.PassB.N
