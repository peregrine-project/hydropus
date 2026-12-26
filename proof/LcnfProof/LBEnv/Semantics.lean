import EraseProof.Target

/-!
# λ□env: the values of λ□ evaluated with environments and closures

The terms are those of λ□ (`LBTerm`, `LeanToLambdaBox/Basic.lean`). A term is evaluated in an
environment `ρ : List EVal` of values for its de Bruijn indices (`bvar i` is `ρ[i]`); β, ζ, ι and
the unfolding of a fixpoint extend the environment instead of substituting into the body.

Values (`EVal`): `□`, primitive values, closures `clos ρ na b` (the λ `λ na. b` in `ρ`), fixpoint
closures `cfix ρ mfix idx` (the bodies of `mfix` under `mfix.length` binders for the fixpoints,
then `ρ`), and constructor values `con ind c vs` (the constructor applied to the values `vs`,
fully or partially).

`fixEnv mfix ρ` is the environment in which the bodies of `mfix` are evaluated: the fixpoint closures
of `mfix`, followed by `ρ`. The big-step relation on these values is `LcnfProof.PassB.N.EvalEnv`
(`LcnfProof/PassBN/Semantics.lean`).
-/

open Lean EraseProof

namespace LcnfProof.LBEnv

/-- The flags of pass A: `with_prop_case`, unguarded fixpoints, constructors applied with `app`
(not as blocks). They differ from `defaultFlags` in `with_guarded_fix` only. -/
def unguardedFlags : WcbvFlags := ⟨true, false, false⟩

/-- Values of λ□env. -/
inductive EVal where
  | box : EVal
  | prim : PrimVal → EVal
  /-- `λ na. b` in the environment `ρ`. -/
  | clos : List EVal → BinderName → LBTerm → EVal
  /-- `fix mfix idx` in the environment `ρ`. -/
  | cfix : List EVal → List (@FixDef LBTerm) → Nat → EVal
  /-- The constructor `c` of `ind` applied to `vs`. -/
  | con : InductiveId → Nat → List EVal → EVal
  deriving Inhabited

/-- The environment of the bodies of `fix mfix _` in `ρ`: `[cfix ρ mfix (n-1); …; cfix ρ mfix 0]`
(the order of `fixSubst`) followed by `ρ`. -/
def fixEnv (mfix : List (@FixDef LBTerm)) (ρ : List EVal) : List EVal :=
  (List.range mfix.length).reverse.map (fun i => EVal.cfix ρ mfix i) ++ ρ

mutual
/-- Evaluation of `t` in the environment `ρ` to the value `v`. -/
inductive EvalEnv (lenv : GlobalDeclarations) : List EVal → LBTerm → EVal → Prop
  | bvar {ρ : List EVal} {i : Nat} {v : EVal} : ρ[i]? = some v → EvalEnv lenv ρ (.bvar i) v
  | box {ρ : List EVal} : EvalEnv lenv ρ .box .box
  | prim {ρ : List EVal} {p : PrimVal} : EvalEnv lenv ρ (.prim p) (.prim p)
  | lambda {ρ : List EVal} {na : BinderName} {b : LBTerm} :
      EvalEnv lenv ρ (.lambda na b) (.clos ρ na b)
  | fix {ρ : List EVal} {mfix : List (@FixDef LBTerm)} {idx : Nat} :
      EvalEnv lenv ρ (.fix mfix idx) (.cfix ρ mfix idx)
  | construct {ρ : List EVal} {ind : InductiveId} {c : Nat} :
      (lookupCtor lenv ind c).isSome = true → EvalEnv lenv ρ (.construct ind c []) (.con ind c [])
  /-- δ: the body of a constant is evaluated in the empty environment. -/
  | const {ρ : List EVal} {kn : Kername} {decl : ConstantBody} {body : LBTerm} {v : EVal} :
      lookupConst lenv kn = some decl → decl.cst_body = some body → EvalEnv lenv [] body v →
      EvalEnv lenv ρ (.const kn) v
  /-- ζ. -/
  | letIn {ρ : List EVal} {na : BinderName} {b0 b1 : LBTerm} {v0 v : EVal} :
      EvalEnv lenv ρ b0 v0 → EvalEnv lenv (v0 :: ρ) b1 v → EvalEnv lenv ρ (.letIn na b0 b1) v
  /-- Application: head, then argument, then `ApplyV`. -/
  | app {ρ : List EVal} {f a : LBTerm} {vf va v : EVal} :
      EvalEnv lenv ρ f vf → EvalEnv lenv ρ a va → ApplyV lenv vf va v →
      EvalEnv lenv ρ (.app f a) v
  /-- ι on a constructor value: the fields (the arguments after the parameters) extend the
  environment of the branch, the last field at index 0 (`iotaRed`). -/
  | caseCon {ρ : List EVal} {ind : InductiveId} {pars c : Nat} {discr : LBTerm}
      {brs : List (List BinderName × LBTerm)} {br : List BinderName × LBTerm} {vs : List EVal}
      {cdecl : ConstructorBody} {v : EVal} :
      EvalEnv lenv ρ discr (.con ind c vs) →
      ctorIsPropParsDecl lenv ind c = some (false, pars, cdecl) → brs[c]? = some br →
      vs.length = pars + cdecl.nargs → (vs.drop pars).length = br.1.length →
      EvalEnv lenv ((vs.drop pars).reverse ++ ρ) br.2 v →
      EvalEnv lenv ρ (.case (ind, pars) discr brs) v
  /-- ι on `□` (a case on a proof, one branch): the fields are `□`. -/
  | caseBox {ρ : List EVal} {ind : InductiveId} {pars : Nat} {discr : LBTerm}
      {brs : List (List BinderName × LBTerm)} {n : List BinderName} {f : LBTerm} {v : EVal} :
      EvalEnv lenv ρ discr .box → indIsPropAndPars lenv ind = some (true, pars) →
      brs = [(n, f)] → EvalEnv lenv (List.replicate n.length .box ++ ρ) f v →
      EvalEnv lenv ρ (.case (ind, pars) discr brs) v
  /-- Projection of a field of a constructor value. -/
  | projCon {ρ : List EVal} {p : ProjectionInfo} {discr : LBTerm} {vs : List EVal}
      {cdecl : ConstructorBody} {v : EVal} :
      EvalEnv lenv ρ discr (.con p.indType 0 vs) →
      ctorIsPropParsDecl lenv p.indType 0 = some (false, p.paramCount, cdecl) →
      vs.length = p.paramCount + cdecl.nargs → vs[p.paramCount + p.fieldIdx]? = some v →
      EvalEnv lenv ρ (.proj p discr) v
  /-- Projection of `□`. -/
  | projBox {ρ : List EVal} {p : ProjectionInfo} {discr : LBTerm} :
      EvalEnv lenv ρ discr .box → indIsPropAndPars lenv p.indType = some (true, p.paramCount) →
      EvalEnv lenv ρ (.proj p discr) .box

/-- Application of the value `vf` to the value `va`. -/
inductive ApplyV (lenv : GlobalDeclarations) : EVal → EVal → EVal → Prop
  /-- `□` applied to anything is `□`. -/
  | box {va : EVal} : ApplyV lenv .box va .box
  /-- β: the body in the closure's environment extended by the argument. -/
  | clos {ρ : List EVal} {na : BinderName} {b : LBTerm} {va v : EVal} :
      EvalEnv lenv (va :: ρ) b v → ApplyV lenv (.clos ρ na b) va v
  /-- Unfolding of a fixpoint (unguarded): the body of the `idx`-th definition in `fixEnv`, then
  its value applied to the argument. -/
  | cfix {ρ : List EVal} {mfix : List (@FixDef LBTerm)} {idx : Nat} {d : @FixDef LBTerm}
      {vfn va v : EVal} :
      mfix[idx]? = some d → EvalEnv lenv (fixEnv mfix ρ) d.body vfn → ApplyV lenv vfn va v →
      ApplyV lenv (.cfix ρ mfix idx) va v
  /-- A constructor applied to fewer arguments than its parameters and fields takes one more. -/
  | con {ind : InductiveId} {c : Nat} {vs : List EVal} {va : EVal}
      {mdecl : MutualInductiveBody} {idecl : OneInductiveBody} {cdecl : ConstructorBody} :
      lookupCtor lenv ind c = some (mdecl, idecl, cdecl) → vs.length < mdecl.npars + cdecl.nargs →
      ApplyV lenv (.con ind c vs) va (.con ind c (vs ++ [va]))
end

/-- Pass A on terms: the identity. A closed λ□ term is run in λ□env in the empty environment. -/
def passA (t : LBTerm) : LBTerm := t

/-- The λ□env semantics of a closed program: evaluation of `passA t` in the empty environment. -/
def EvalProg (lenv : GlobalDeclarations) (t : LBTerm) (v : EVal) : Prop :=
  EvalEnv lenv [] (passA t) v

end LcnfProof.LBEnv
