import LcnfProof.PassBN.Compile

/-!
# The value relation of pass B

This file defines the relation `W` between λ□env values (`EVal`) and λpure values (`IVal`), its
extension to environments (`EnvRel`), and the conditions of the simulation: the program contains the
declarations and origins of a compiler state (`StIn`), the free indices of a term are variables of
the environment (`ScopedIn`), and the variables that the compiler allocates next are unbound
(`FreshFrom`). It contains no theorem.

`W` is syntactic (no step index): a λpure closure names its code. A λ□env closure
`clos ρ na b` is related to `pap f us` when `f` is the global that `passB` lifted from the body `b`
in an environment of length `|ρ|` (`Origin.lam`, recorded by the compiler in `PassBOut.origins`),
and `us` are related to the values of `ρ` at the free indices of `λ b`, in increasing order
(`freeAbove |ρ| 1 b`, the leading parameters of `f`); likewise a fixpoint closure
`cfix ρ mfix idx` with `Origin.fix`. A constructor value is a `ctor` when it is saturated (with
the `CtorInfo` of `ctorInfo`: tag = the constructor index of the λ□ environment, `size` = the
number of arguments) and a `pap` of the constructor's wrapper otherwise; `□` is `pap boxName []`.
A value that encodes a number (`decV v = some n`: a `primInt`, or a closure of a limb
spine) is related to `num n` (`W.num`), and the case `clos` excludes such closures.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure

/-- The value of index `i` of `ρ` (`□` outside `ρ`; used only at free indices of a closure body,
which are below `|ρ|` in a closure that `EvalEnv` builds from a program accepted by `passB`). -/
def envAt (ρ : List EVal) (i : Nat) : EVal := ρ.getD i .box

/-- `W lenv O v w`: the λ□env value `v` is represented by the λpure value `w`; `O` gives the source
of each lifted global (`originOf`). -/
inductive W (lenv : GlobalDeclarations) (O : Name → Option Origin) : EVal → IVal → Prop
  | box : W lenv O .box (.pap boxName [])
  /-- A value that encodes a number (`primInt`, or a limb spine) is the λpure number. -/
  | num {v : EVal} {n : Nat} : decV v = some n → W lenv O v (.num n)
  | con {ind : InductiveId} {c : Nat} {vs : List EVal} {ws : List IVal}
      {mib : MutualInductiveBody} {oib : OneInductiveBody} {cb : ConstructorBody} :
      lookupCtor lenv ind c = some (mib, oib, cb) → vs.length = mib.npars + cb.nargs →
      List.Forall₂ (W lenv O) vs ws →
      W lenv O (.con ind c vs) (.ctor (ctorInfo ind c vs.length) ws [])
  | conPart {ind : InductiveId} {c : Nat} {vs : List EVal} {ws : List IVal}
      {mib : MutualInductiveBody} {oib : OneInductiveBody} {cb : ConstructorBody} :
      lookupCtor lenv ind c = some (mib, oib, cb) → vs.length < mib.npars + cb.nargs →
      List.Forall₂ (W lenv O) vs ws →
      W lenv O (.con ind c vs) (.pap (ctorWrapName lenv ind c) ws)
  | clos {ρ : List EVal} {na : BinderName} {b : LBTerm} {f : Name} {us : List IVal} :
      decV (.clos ρ na b) = none → O f = some (.lam ρ.length b) →
      List.Forall₂ (W lenv O) ((freeAbove ρ.length 1 b).map (envAt ρ)) us →
      W lenv O (.clos ρ na b) (.pap f us)
  | cfix {ρ : List EVal} {mfix : List (@FixDef LBTerm)} {idx : Nat} {f : Name}
      {us : List IVal} :
      O f = some (.fix ρ.length mfix idx) →
      List.Forall₂ (W lenv O) ((freeAboveD ρ.length mfix.length mfix).map (envAt ρ)) us →
      W lenv O (.cfix ρ mfix idx) (.pap f us)

/-- The source of a global of the output. -/
def originOf (out : PassBOut) (f : Name) : Option Origin :=
  (out.origins.find? (·.1 == f)).map (·.2)

/-- `P` and `O` are the program and the origins of the compilation by `passB` of the program
`(lenv, t₀)`. -/
def Compiled (lenv : GlobalDeclarations) (t₀ : LBTerm) (P : IProg) (O : Name → Option Origin) :
    Prop :=
  ∃ out, passBOut lenv t₀ = .ok out ∧ P = progOfDecls out.decls ∧ O = originOf out

/-- **Pass B is correct on programs** (target): if the main term evaluates in
λ□env to `v` and `passB` accepts the program, the entry of the λpure program evaluates, with
enough fuel, to a value related to `v`. -/
def PassBCorrect : Prop :=
  ∀ (lenv : GlobalDeclarations) (t : LBTerm) (v : EVal) (out : PassBOut),
    EvalEnv lenv [] t v → passBOut lenv t = .ok out →
    ∃ n w, Impure.evalDecl (progOfDecls out.decls) n mainName = .ok w ∧
      W lenv (originOf out) v w

/-! ## The statements of the induction -/

/-- The λpure environment `σ` holds, at the variable of each index of `Γ` other than `deadVar`, a
value related to the value of that index in `ρ`. -/
def EnvRel (lenv : GlobalDeclarations) (O : Name → Option Origin) (ρ : List EVal)
    (Γ : List FVarId) (σ : IEnv) : Prop :=
  Γ.length = ρ.length ∧ ∀ (i : Nat) (x : FVarId), Γ[i]? = some x → x ≠ deadVar →
    ∃ v w, ρ[i]? = some v ∧ σ.find? x = some w ∧ W lenv O v w

/-- What the atom of a compiled term holds, in the environment `σ` after its context: a variable
bound to a value related to `v`, or (a constructor not yet allocated) variables bound to values
related to the arguments of the constructor value `v`. -/
def AtomRel (lenv : GlobalDeclarations) (O : Name → Option Origin) (v : EVal) (σ : IEnv) :
    Atom → Prop
  | .var x => ∃ w, σ.find? x = some w ∧ W lenv O v w
  | .pctor ind c arity xs =>
    ∃ vs ws mib oib cb, v = .con ind c vs ∧ xs.mapM σ.find? = some ws ∧
      List.Forall₂ (W lenv O) vs ws ∧ lookupCtor lenv ind c = some (mib, oib, cb) ∧
      arity = mib.npars + cb.nargs ∧ vs.length < arity

/-- The program `P` contains the declarations and `O` the origins produced up to the state `st`. -/
def StIn (P : IProg) (O : Name → Option Origin) (st : St) : Prop :=
  (∀ d ∈ st.decls.toList, P.decl? d.name = some d) ∧ (∀ f o, (f, o) ∈ st.origins → O f = some o)

/-- The free indices of `t` are variables of `Γ` other than `deadVar` (the compiler puts
`deadVar` at the indices that a lifted body does not use). -/
def ScopedIn (Γ : List FVarId) (t : LBTerm) : Prop :=
  ∀ i, occ i t = true → ∃ x, Γ[i]? = some x ∧ x ≠ deadVar

/-- The variables numbered from `n` on are not bound in `σ` (the compiler's counter is past the
variables of the environment). -/
def FreshFrom (n : Nat) (σ : IEnv) : Prop := ∀ m, n ≤ m → σ.find? ⟨.num `_pb m⟩ = none

/-- **Terms** (the statement of the induction on `EvalEnv`, target): if `t`
evaluates in `ρ` to `v`, the free indices of `t` are live variables of `Γ`, `σ` is related to
`ρ` along `Γ`, and `compileTerm Γ t` produces the
context `ctx` and the atom `a`, then there are bindings `δ` of fresh variables such that the atom
holds a representation of `v` in `δ ++ σ`, and the context runs any continuation `k` as `k` runs
in `δ ++ σ`. `P` and `O` are the program and the origins of the compilation of a program
`(lenv, t₀)` (`Compiled`); they contain those of the final state `st'` of this term (`StIn`), and
the constants of `t` are among those compiled (`reachable lenv t₀`): `EvalEnv.const` evaluates the
body of a constant, which λpure calls by `fap`. -/
def LboxPureCorrect : Prop :=
  ∀ (lenv : GlobalDeclarations) (ρ : List EVal) (t : LBTerm) (v : EVal),
    EvalEnv lenv ρ t v →
    ∀ (t₀ : LBTerm) (P : IProg) (O : Name → Option Origin) (Γ : List FVarId) (σ : IEnv)
      (st st' : St) (ctx : Ctx) (a : Atom),
      Compiled lenv t₀ P O → (∀ kn ∈ constsOf t, kn ∈ reachable lenv t₀) →
      ScopedIn Γ t → EnvRel lenv O ρ Γ σ → FreshFrom st.nextVar σ →
      ((compileTerm Γ t).run st).run lenv = .ok ((ctx, a), st') → StIn P O st' →
      ∃ δ : IEnv, FreshFrom st'.nextVar (δ ++ σ) ∧ AtomRel lenv O v (δ ++ σ) a ∧
        ∀ (k : Code .impure) (n : Nat) (R : IVal), Impure.evalCode P n (δ ++ σ) k = .ok R →
          ∃ m, Impure.evalCode P m σ (ctx k) = .ok R

/-- **Applications** (the statement of the induction on `ApplyV`): the application of related
values evaluates to a related value. `P` and `O` are those of a whole compilation. -/
def ApplyPureCorrect : Prop :=
  ∀ (lenv : GlobalDeclarations) (vf va v : EVal), ApplyV lenv vf va v →
    ∀ (t₀ : LBTerm) (P : IProg) (O : Name → Option Origin) (wf wa : IVal),
      Compiled lenv t₀ P O → W lenv O vf wf → W lenv O va wa →
      ∃ n w, Impure.applyVal P n wf [wa] = .ok w ∧ W lenv O v w

end LcnfProof.PassB.N
