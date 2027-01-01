import LcnfProof.Sim.Typed
import LcnfProof.Sim.TargetP
import LcnfProof.Sim.Subst

/-!
# The relations of the simulation

* `TrLet Γ v t`, `TrCode Γ c t`: `t` is a translation of the let value or code (a declarative
  description of `letValueTerm` and `codeTerm` of `LeanToLambdaBox/FromLCNF.lean` under the
  default configuration). Free variables of `t` are the LCNF variables; `abstract` binds them.
* `V Γ v t`: the source value `v` and the closed λ□ value `t` agree. Constructor values against
  constructor applications, Nat values against their `natTerm`, closures against λ abstractions
  under a substitution that agrees with the closure's environment, `□` against `□`. A partial
  application `Val.fn c us` of a global declaration is related as the closure of the
  declaration's code over the parameters bound to `us` (`fnDecl`), or, for `us = []`, to the
  fixpoint `fix defs i` whose unfolding is related to that closure (`fnFix`); a partial
  application of a builtin is its axiom applied to the arguments (`fnPrim`).
* `EnvRel Γ ρ g`: every variable bound in `ρ` is mapped by `g` to a related λ□ value.

Each relation is the instance at `X = ⊥` of a relation indexed by a set `X` of constructors
(`TrLetX`, `TrCodeX`, `TrBranchX`, `TrNatX`, `VX`, `VLX`, `EnvRelX`): the
`@[extern]` constructors that the translation emits as realised axioms (`ctorTerm` under
`extern := .preferAxiom`: the axiom `toKername c` applied to the arguments, clause `TrLetX.ctorX`).
Their values are constructor values, related as every constructor value (`VX.ctor`); the
simulation asks of the realizer that it computes the constructor (`CtorXOk`, `Statement.lean`).

A source configuration `(ρ, c)` corresponds to the λ□ term `subst g t`, with `TrCode Γ c t`
and `EnvRel Γ ρ g`.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.Sim

/-- What the relations need of the translation's context: the constants, the λ□ head of each
global name (`knOf`: `.const kn`, or the free variable of a member of the fixpoint being
translated), the λ□ inductive of `Bool`, the LCNF declarations with code `D`, and the arities
`Ar` of the builtins. -/
structure Ctx where
  F : Name → Option ConstantInfo
  /-- The closed λ□ terms that a global name may be translated to: `.const kn`, or, inside the
  fixpoint of its component, `.fix defs i` (the translation of the component uses a free
  variable there, and the unfolding of the fixpoint replaces it). -/
  H : Name → LBTerm → Prop
  boolInd : InductiveId
  /-- The LCNF declarations of the program. -/
  D : Name → Option (Decl .pure)
  /-- The arities of the builtins. -/
  Ar : Name → Option Nat
  /-- The constructors whose values the simulation meets: those that the code applies, `Bool`'s
  (`cases` on `Nat`, the results of the builtins), and `Decidable.intro`. The λ□ environment
  holds their inductives (`EnvOk.ctor`). -/
  C : Name → Prop

/-- The λ□ argument of an LCNF argument (`argTerm` of `FromLCNF`). -/
def argT : Arg .pure → LBTerm
  | .fvar x => .fvar x
  | _ => .box

def argsT (args : Array (Arg .pure)) : List LBTerm := args.toList.map argT

/-- `ps` λ-bound around `t`, as `lambdas` builds it (with any binder names). -/
inductive Lams : List FVarId → LBTerm → LBTerm → Prop
  | nil : Lams [] t t
  | cons : Lams ps t u → Lams (p :: ps) t (.lambda na (toBvar p 0 u))

/-- The body of a `case` branch whose fields are `ps`: the last field is the index 0, as in
`casesTerm`. -/
def brBody (ps : List FVarId) (t : LBTerm) : LBTerm :=
  ps.reverse.zipIdx.foldl (fun b (p, i) => toBvar p i b) t

/-- `ps` bound to `□` around `t` (the alternative of a `cases` on a type that may be a
proposition). -/
def boxLets (ps : List FVarId) (t : LBTerm) : LBTerm :=
  ps.foldr (fun p b => .letIn .anon .box (toBvar p 0 b)) t

/-- The parameters of an alternative, as `FVarId`s. -/
def altPs (ps : Array (Param .pure)) : List FVarId := ps.toList.map (·.fvarId)

/-- The translation of a literal (`natLitM`): the integer, or, above `machineMaxLiteral`, the split `Nat.add (Nat.shiftLeft hi 62) lo`, whose `hi` is
the translation of a smaller literal. -/
inductive NatLitT (Γ : Ctx) : Nat → LBTerm → Prop
  | small : n ≤ Erasure.machineMaxLiteral → NatLitT Γ n (natTerm n)
  | split : Γ.H ``Nat.add hadd → Γ.H ``Nat.shiftLeft hshl → NatLitT Γ (n >>> Erasure.natLimbBits) hi →
      NatLitT Γ n (.app (.app hadd (.app (.app hshl hi) (natTerm Erasure.natLimbBits))) (natTerm (n % 2 ^ Erasure.natLimbBits)))

inductive TrLetX (Γ : Ctx) (X : Name → Prop) : LetValue .pure → LBTerm → Prop
  | natLit : NatLitT Γ n t → TrLetX Γ X (.lit (.nat n)) t
  | strLit : TrLetX Γ X (.lit (.str s)) .box
  | erased : TrLetX Γ X .erased .box
  | proj : inductOf Γ.F s = some iv → iv.ctors = [c] → ctorTab Γ.F c = some (ind, 0, np, nf) →
      (i < nf → j = i) →
      TrLetX Γ X (.proj s i x u) (.proj ⟨ind, np, j⟩ (.fvar x))
  | ctor : c ≠ ``Nat.zero → c ≠ ``Nat.succ → ctorTab Γ.F c = some (ind, cidx, np, nf) → Γ.C c →
      TrLetX Γ X (.const c us args u) (mkApps (.construct ind cidx []) (argsT args))
  /-- An `@[extern]` constructor of `X`, emitted as the axiom `toKername c` applied to the
  arguments (`ctorTerm` under `extern := .preferAxiom`; `register_inductive` adds the axiom). -/
  | ctorX : c ≠ ``Nat.zero → c ≠ ``Nat.succ → ctorTab Γ.F c = some (ind, cidx, np, nf) → Γ.C c →
      X c → TrLetX Γ X (.const c us args u) (mkApps (.const (toKername c)) (argsT args))
  | zero : TrLetX Γ X (.const ``Nat.zero us #[] u) (natTerm 0)
  | succ : Γ.H ``Nat.add hadd →
      TrLetX Γ X (.const ``Nat.succ us #[a] u) (.app (.app hadd (argT a)) (natTerm 1))
  | global : (∀ ci, Γ.F c = some (.ctorInfo ci) → False) → c ≠ ``Nat.succ → Γ.H c h →
      TrLetX Γ X (.const c us args u) (mkApps h (argsT args))
  | fvar : TrLetX Γ X (.fvar f args) (mkApps (.fvar f) (argsT args))

mutual
inductive TrCodeX (Γ : Ctx) (X : Name → Prop) : Code .pure → LBTerm → Prop
  | let_ : TrLetX Γ X d.value tv → TrCodeX Γ X k tk →
      TrCodeX Γ X (.let d k) (.letIn na tv (toBvar d.fvarId 0 tk))
  | fun_ : funParams d ≠ [] → TrCodeX Γ X d.value tb → Lams (funParams d) tb tl → TrCodeX Γ X k tk →
      TrCodeX Γ X (.fun d k h) (.letIn na tl (toBvar d.fvarId 0 tk))
  | jp : funParams d ≠ [] → TrCodeX Γ X d.value tb → Lams (funParams d) tb tl → TrCodeX Γ X k tk →
      TrCodeX Γ X (.jp d k) (.letIn na tl (toBvar d.fvarId 0 tk))
  | jp0 : funParams d = [] → TrCodeX Γ X d.value tb → TrCodeX Γ X k tk →
      TrCodeX Γ X (.jp d k) (.letIn na (.lambda na' tb) (toBvar d.fvarId 0 tk))
  | jmp0 : TrCodeX Γ X (.jmp j #[]) (.app (.fvar j) .box)
  | jmp : args.size ≠ 0 → TrCodeX Γ X (.jmp j args) (mkApps (.fvar j) (argsT args))
  | return_ : TrCodeX Γ X (.return x) (.fvar x)
  | unreach : TrCodeX Γ X (.unreach ty) .box
  /-- `cases` on an inductive other than `Nat` that is not proposition-like: one branch per
  constructor, the alternative of `altFor` (the default alternative copied). -/
  | cases : c.typeName ≠ ``Nat → propLike Γ.F c.typeName = false →
      (∀ c' ind' j np' nf, ctorInduct Γ.F c' = some c.typeName →
        ctorTab Γ.F c' = some (ind', j, np', nf) → ind' = ind ∧ np' = np) →
      (∀ c' ind' j np' nf, ctorInduct Γ.F c' = some c.typeName →
        ctorTab Γ.F c' = some (ind', j, np', nf) →
        TrBranchX Γ X nf (altFor c.alts.toList c') brs[j]?) →
      closednB 0 brs = true →
      TrCodeX Γ X (.cases c) (.case (ind, np) (.fvar c.discr) brs)
  /-- `cases` on `Nat`: a `case` on `Nat.beq d 0` (`casesTerm` under `nat := .machine`). -/
  | casesNat : c.typeName = ``Nat → Γ.H ``Nat.beq hbeq → Γ.H ``Nat.sub hsub →
      Γ.C ``Bool.false → Γ.C ``Bool.true →
      (∀ ps code, altFor c.alts.toList ``Nat.zero = some (ps, code) → ps = []) →
      TrNatX Γ X .box (altFor c.alts.toList ``Nat.zero) tz →
      TrNatX Γ X (.app (.app hsub (.fvar c.discr)) (natTerm 1)) (altFor c.alts.toList ``Nat.succ) ts →
      TrCodeX Γ X (.cases c) (.case (Γ.boolInd, 0) (.app (.app hbeq (.fvar c.discr)) (natTerm 0))
        [([], ts), ([], tz)])
  /-- `cases` on a proposition-like inductive: the only alternative, its fields bound to `□`. -/
  | casesProp : propLike Γ.F c.typeName = true → inductOf Γ.F c.typeName = some iv →
      iv.ctors = [c0] → altFor c.alts.toList c0 = some (ps, code) →
      ctorTab Γ.F c0 = some (ind, 0, np, ps.length) →
      (∀ a, onlyAlt c.alts.toList = some a → a = (ps, code)) →
      TrCodeX Γ X code tc → TrCodeX Γ X (.cases c) (boxLets ps tc)
/-- The translation of an alternative into a `case` branch with `nf` binders. -/
inductive TrBranchX (Γ : Ctx) (X : Name → Prop) : Nat → Option (List FVarId × Code .pure) →
    Option (List BinderName × LBTerm) → Prop
  | none : ns.length = nf → TrBranchX Γ X nf none (some (ns, .box))
  | empty : ns.length = nf → TrCodeX Γ X code tc → TrBranchX Γ X nf (some ([], code)) (some (ns, tc))
  | fields : ns.length = nf → ps.length = nf → ps ≠ [] → TrCodeX Γ X code tc →
      TrBranchX Γ X nf (some (ps, code)) (some (ns, brBody ps tc))
/-- The translation of an alternative of a `cases` on `Nat` (`withValue`), the field bound to
`val`. -/
inductive TrNatX (Γ : Ctx) (X : Name → Prop) : LBTerm → Option (List FVarId × Code .pure) → LBTerm → Prop
  | none : TrNatX Γ X val none .box
  | one : TrCodeX Γ X code tc → TrNatX Γ X val (some ([p], code)) (.letIn na val (toBvar p 0 tc))
  | other : TrCodeX Γ X code b → TrNatX Γ X val (some ([], code)) b
end

mutual
  inductive VX (Γ : Ctx) (X : Name → Prop) : Val → LBTerm → Prop
    | erased : VX Γ X .erased .box
    | nat : VX Γ X (.nat n) (natTerm n)
    | str : VX Γ X (.str s) .box
    | ctor : c ≠ ``Nat.zero → c ≠ ``Nat.succ → ctorTab Γ.F c = some (ind, cidx, np, nf) →
        Γ.C c → args.length = np + nf →
        VLX Γ X args ts → VX Γ X (.ctor c args) (mkApps (.construct ind cidx []) ts)
    | clo : ps ≠ [] → (∀ x w, Env.find? ρ x = some w → VX Γ X w (g x)) →
        (∀ x, closedn 0 (g x) = true ∧ NoFV (g x)) →
        TrCodeX Γ X body tb → Lams ps tb tl → VX Γ X (.clo ρ ps body) (subst g tl)
    | clo0 : (∀ x w, Env.find? ρ x = some w → VX Γ X w (g x)) →
        (∀ x, closedn 0 (g x) = true ∧ NoFV (g x)) →
        TrCodeX Γ X body tb → VX Γ X (.clo ρ [] body) (.lambda na (subst g tb))
    /-- A partial application of a declaration with code: the closure of its body over the
    parameters not yet supplied. -/
    | fnDecl : Γ.D c = some d → d.value = .code body → us.length < (declParams d).length →
        VX Γ X (.clo (bindParams [] ((declParams d).take us.length) us)
          ((declParams d).drop us.length) body) t →
        VX Γ X (.fn c us) t
    /-- A member of a recursive component, not applied: the fixpoint, whose unfolding (with
    principal argument `0`) is the closure of the declaration's body. -/
    | fnFix : Γ.D c = some d → d.value = .code body → declParams d ≠ [] →
        cunfoldFix defs i = some (0, fn) → VX Γ X (.clo [] (declParams d) body) fn →
        closedn 0 (.fix defs i) = true → NoFV (.fix defs i) →
        VX Γ X (.fn c []) (.fix defs i)
    /-- A partial application of a builtin: its axiom applied to the arguments. -/
    | fnPrim : Γ.D c = none → (∀ ci, Γ.F c = some (.ctorInfo ci) → False) → c ≠ ``Nat.succ →
        Γ.Ar c = some ar →
        us.length < ar → Γ.H c (.const kn) → VLX Γ X us ts → VX Γ X (.fn c us) (mkApps (.const kn) ts)
  inductive VLX (Γ : Ctx) (X : Name → Prop) : List Val → List LBTerm → Prop
    | nil : VLX Γ X [] []
    | cons : VX Γ X v t → VLX Γ X vs ts → VLX Γ X (v :: vs) (t :: ts)
end

/-- The substitution `g` agrees with the environment `ρ`, and its images are closed λ□ terms
without free variables. -/
structure EnvRelX (Γ : Ctx) (X : Name → Prop) (ρ : Env) (g : FVarId → LBTerm) : Prop where
  rel : ∀ x w, Env.find? ρ x = some w → VX Γ X w (g x)
  closed : ∀ x, closedn 0 (g x) = true ∧ NoFV (g x)


/-! ## The relations without extern constructors -/

/-- The empty set of extern constructors. -/
abbrev noX : Name → Prop := fun _ => False

abbrev TrLet (Γ : Ctx) := TrLetX Γ noX
abbrev TrCode (Γ : Ctx) := TrCodeX Γ noX
abbrev TrBranch (Γ : Ctx) := TrBranchX Γ noX
abbrev TrNat (Γ : Ctx) := TrNatX Γ noX
abbrev V (Γ : Ctx) := VX Γ noX
abbrev VL (Γ : Ctx) := VLX Γ noX
abbrev EnvRel (Γ : Ctx) := EnvRelX Γ noX

end LcnfProof.Sim
