import EraseProof.TargetFacts

/-!
# Realizers of λ□ axioms

The erasure can emit the operations on `Nat` as axioms, that is constants without a body in the λ□
environment. The evaluation `EraseProof.LBEval` has no rule for an axiom; a λ□ backend implements it.
A `Realizer` gives this implementation: it maps a constant to its arity `ar` and a partial function
on lists of λ□ values. The evaluation relations with axioms, such as `LBEvalD` (`Asm/Nat/EvalD.lean`)
and `LBEvalS` (`LcnfProof/PassBN/EvalS.lean`), take a realizer as parameter.
-/

open Lean EraseProof

namespace LcnfProof.Sim

/-- A realizer of axioms: arity and meaning on λ□ values. -/
abbrev Realizer := Kername → Option (Nat × (List LBTerm → Option LBTerm))

/-- λ□ big-step evaluation (`EraseProof.LBEval`) with the axioms realized by `R`. -/
inductive LBEvalP (R : Realizer) (fl : WcbvFlags) (lenv : GlobalDeclarations) : LBTerm → LBTerm → Prop
  /-- `eval_box` (`MR E/EWcbvEval.v:121`). -/
  | box : LBEvalP R fl lenv a .box → LBEvalP R fl lenv t t' → LBEvalP R fl lenv (.app a t) .box
  /-- `eval_beta` (`:127`). -/
  | beta : LBEvalP R fl lenv f (.lambda na b) → LBEvalP R fl lenv a a' →
      LBEvalP R fl lenv (csubst a' 0 b) res → LBEvalP R fl lenv (.app f a) res
  /-- `eval_zeta` (`:134`). -/
  | zeta : LBEvalP R fl lenv b0 b0' → LBEvalP R fl lenv (csubst b0' 0 b1) res →
      LBEvalP R fl lenv (.letIn na b0 b1) res
  /-- `eval_iota` (`:140`). -/
  | iota : fl.with_constructor_as_block = false →
      LBEvalP R fl lenv discr (mkApps (.construct ind c []) args) →
      ctorIsPropParsDecl lenv ind c = some (false, pars, cdecl) →
      brs[c]? = some br → args.length = pars + cdecl.nargs →
      (args.drop pars).length = br.1.length →
      LBEvalP R fl lenv (iotaRed pars args br) res → LBEvalP R fl lenv (.case (ind, pars) discr brs) res
  /-- `eval_iota_block` (`:151`). -/
  | iotaBlock : fl.with_constructor_as_block = true →
      LBEvalP R fl lenv discr (.construct ind c args) →
      ctorIsPropParsDecl lenv ind c = some (false, pars, cdecl) →
      brs[c]? = some br → args.length = pars + cdecl.nargs →
      (args.drop pars).length = br.1.length →
      LBEvalP R fl lenv (iotaRed pars args br) res → LBEvalP R fl lenv (.case (ind, pars) discr brs) res
  /-- `eval_iota_sing` (`:162`). -/
  | iotaSing : fl.with_prop_case = true → LBEvalP R fl lenv discr .box →
      indIsPropAndPars lenv ind = some (true, pars) → brs = [(n, f)] →
      LBEvalP R fl lenv (substl (List.replicate n.length .box) f) res →
      LBEvalP R fl lenv (.case (ind, pars) discr brs) res
  /-- `eval_fix` (`:171`). -/
  | fix : fl.with_guarded_fix = true →
      LBEvalP R fl lenv f (mkApps (.fix mfix idx) argsv) → LBEvalP R fl lenv a av →
      cunfoldFix mfix idx = some (argsv.length, fn) →
      LBEvalP R fl lenv (.app (mkApps fn argsv) av) res → LBEvalP R fl lenv (.app f a) res
  /-- `eval_fix_value` (`:180`). -/
  | fixValue : fl.with_guarded_fix = true →
      LBEvalP R fl lenv f (mkApps (.fix mfix idx) argsv) → LBEvalP R fl lenv a av →
      cunfoldFix mfix idx = some (narg, fn) → argsv.length < narg →
      LBEvalP R fl lenv (.app f a) (.app (mkApps (.fix mfix idx) argsv) av)
  /-- `eval_fix'` (`:189`). -/
  | fix' : fl.with_guarded_fix = false → LBEvalP R fl lenv f (.fix mfix idx) →
      cunfoldFix mfix idx = some (narg, fn) → LBEvalP R fl lenv a av →
      LBEvalP R fl lenv (.app fn av) res → LBEvalP R fl lenv (.app f a) res
  /-- `eval_delta` (`:212`). -/
  | delta : lookupConst lenv c = some decl → decl.cst_body = some body →
      LBEvalP R fl lenv body res → LBEvalP R fl lenv (.const c) res
  /-- `eval_proj` (`:218`). -/
  | proj : fl.with_constructor_as_block = false →
      LBEvalP R fl lenv discr (mkApps (.construct p.indType 0 []) args) →
      ctorIsPropParsDecl lenv p.indType 0 = some (false, p.paramCount, cdecl) →
      args.length = p.paramCount + cdecl.nargs → args[p.paramCount + p.fieldIdx]? = some a →
      LBEvalP R fl lenv a res → LBEvalP R fl lenv (.proj p discr) res
  /-- `eval_proj_block` (`:228`). -/
  | projBlock : fl.with_constructor_as_block = true →
      LBEvalP R fl lenv discr (.construct p.indType 0 args) →
      ctorIsPropParsDecl lenv p.indType 0 = some (false, p.paramCount, cdecl) →
      args.length = p.paramCount + cdecl.nargs → args[p.paramCount + p.fieldIdx]? = some a →
      LBEvalP R fl lenv a res → LBEvalP R fl lenv (.proj p discr) res
  /-- `eval_proj_prop` (`:238`). -/
  | projProp : fl.with_prop_case = true → LBEvalP R fl lenv discr .box →
      indIsPropAndPars lenv p.indType = some (true, p.paramCount) →
      LBEvalP R fl lenv (.proj p discr) .box
  /-- `eval_construct` (`:245`). -/
  | construct : fl.with_constructor_as_block = false →
      lookupCtor lenv ind c = some (mdecl, idecl, cdecl) →
      LBEvalP R fl lenv f (mkApps (.construct ind c []) args) →
      args.length < mdecl.npars + cdecl.nargs → LBEvalP R fl lenv a a' →
      LBEvalP R fl lenv (.app f a) (.app (mkApps (.construct ind c []) args) a')
  /-- `eval_construct_block` (`:254`). -/
  | constructBlock : fl.with_constructor_as_block = true →
      lookupCtor lenv ind c = some (mdecl, idecl, cdecl) →
      args.length = mdecl.npars + cdecl.nargs → List.Forall₂ (LBEvalP R fl lenv) args args' →
      LBEvalP R fl lenv (.construct ind c args) (.construct ind c args')
  /-- `eval_app_cong` (`:262`). -/
  | appCong : LBEvalP R fl lenv f f' →
      (isLambdaT f' || (if fl.with_guarded_fix then isFixApp f' else isFixT f') || isBoxT f' ||
        isConstructApp f' || isPrimApp f') = false →
      LBEvalP R fl lenv a a' → LBEvalP R fl lenv (.app f a) (.app f' a')
  /-- `eval_prim` (`:275`), `primInt` only. -/
  | prim : LBEvalP R fl lenv (.prim p) (.prim p)
  /-- `eval_atom` (`:285`). -/
  | atom : lbAtom fl lenv t = true → LBEvalP R fl lenv t t
  /-- An axiom with a realizer is a value. Not in MetaRocq. -/
  | axConst : lookupConst lenv c = some ⟨none⟩ → R c = some (ar, g) → 0 < ar →
      LBEvalP R fl lenv (.const c) (.const c)
  /-- An axiom applied to fewer arguments than its arity is a value. Not in MetaRocq. -/
  | axPartial : LBEvalP R fl lenv f (mkApps (.const c) vs) → lookupConst lenv c = some ⟨none⟩ →
      R c = some (ar, g) → vs.length + 1 < ar → LBEvalP R fl lenv a v →
      LBEvalP R fl lenv (.app f a) (mkApps (.const c) (vs ++ [v]))
  /-- An axiom applied to as many arguments as its arity computes with its realizer. Not in
  MetaRocq. -/
  | axFull : LBEvalP R fl lenv f (mkApps (.const c) vs) → lookupConst lenv c = some ⟨none⟩ →
      R c = some (ar, g) → vs.length + 1 = ar → LBEvalP R fl lenv a v → g (vs ++ [v]) = some r →
      LBEvalP R fl lenv (.app f a) r

/-- `LBEval` is included in `LBEvalP R`. -/
theorem LBEval.toP {R : Realizer} {fl : WcbvFlags} {lenv : GlobalDeclarations} {t v : LBTerm}
    (h : LBEval fl lenv t v) : LBEvalP R fl lenv t v := by
  induction h using LBEval.ind with
  | box _ _ ih1 ih2 => exact .box ih1 ih2
  | beta _ _ _ ih1 ih2 ih3 => exact .beta ih1 ih2 ih3
  | zeta _ _ ih1 ih2 => exact .zeta ih1 ih2
  | iota a _ c d e f _ ih1 ih2 => exact .iota a ih1 c d e f ih2
  | iotaBlock a _ c d e f _ ih1 ih2 => exact .iotaBlock a ih1 c d e f ih2
  | iotaSing a _ c d _ ih1 ih2 => exact .iotaSing a ih1 c d ih2
  | fix a _ _ d _ ih1 ih2 ih3 => exact .fix a ih1 ih2 d ih3
  | fixValue a _ _ d e ih1 ih2 => exact .fixValue a ih1 ih2 d e
  | fix' a _ c _ _ ih1 ih2 ih3 => exact .fix' a ih1 c ih2 ih3
  | delta a b _ ih => exact .delta a b ih
  | proj a _ c d e _ ih1 ih2 => exact .proj a ih1 c d e ih2
  | projBlock a _ c d e _ ih1 ih2 => exact .projBlock a ih1 c d e ih2
  | projProp a _ c ih => exact .projProp a ih c
  | construct a b _ d _ ih1 ih2 => exact .construct a b ih1 d ih2
  | constructBlock a b c _ ih =>
    refine .constructBlock a b c ?_
    clear c
    rename_i h4
    clear h4
    induction ih with
    | nil => exact .nil
    | cons h _ ih' => exact .cons h.2 ih'
  | appCong _ b _ ih1 ih2 => exact .appCong ih1 b ih2
  | prim => exact .prim
  | atom a => exact .atom a

end LcnfProof.Sim
