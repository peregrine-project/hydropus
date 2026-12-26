import LcnfProof.Sim.TargetP

/-!
# Deterministic λ□ evaluation with realised axioms

`LBEvalPD R fl lenv t v`: the λ□ term `t` evaluates to `v` in the environment `lenv`, where the
realizer `R` gives an arity and a partial function on values to some axioms. An application of a
realised axiom to fewer arguments than its arity is a value (`axPartial`); with all arguments it is
the result of the function (`axFull`). The rule `appCong` does not apply to a function headed by a
realised axiom (`isRAxAppP`). There are no rules for constructors applied as blocks.

The rules are those of `AsmNat.LBEvalD` (`Asm/Nat/EvalD.lean`), restated without that file's
imports: it imports Mathlib, whose syntax changes the elaboration of the files that use this one.
`LcnfProof.Init.bridge` (`Init/Bridge.lean`) relates `LBEvalPD` to the strict evaluation `LBEvalS`.
-/

open Lean EraseProof

namespace LcnfProof.Sim

/-- `t` is headed by an axiom of `lenv` (an entry without body) that `R` realises
(`AsmNat.isRAxApp`). -/
def isRAxAppP (R : Realizer) (lenv : GlobalDeclarations) (t : LBTerm) : Bool :=
  match headOf t with
  | .const c => (lookupConst lenv c).any (fun d => d.cst_body.isNone) && (R c).isSome
  | _ => false

/-- λ□ evaluation with the axioms realised by `R`, deterministic (`AsmNat.LBEvalD`). -/
inductive LBEvalPD (R : Realizer) (fl : WcbvFlags) (lenv : GlobalDeclarations) :
    LBTerm → LBTerm → Prop
  | box : LBEvalPD R fl lenv a .box → LBEvalPD R fl lenv t t' → LBEvalPD R fl lenv (.app a t) .box
  | beta : LBEvalPD R fl lenv f (.lambda na b) → LBEvalPD R fl lenv a a' →
      LBEvalPD R fl lenv (csubst a' 0 b) res → LBEvalPD R fl lenv (.app f a) res
  | zeta : LBEvalPD R fl lenv b0 b0' → LBEvalPD R fl lenv (csubst b0' 0 b1) res →
      LBEvalPD R fl lenv (.letIn na b0 b1) res
  | iota : fl.with_constructor_as_block = false →
      LBEvalPD R fl lenv discr (mkApps (.construct ind c []) args) →
      ctorIsPropParsDecl lenv ind c = some (false, pars, cdecl) →
      brs[c]? = some br → args.length = pars + cdecl.nargs →
      (args.drop pars).length = br.1.length →
      LBEvalPD R fl lenv (iotaRed pars args br) res →
      LBEvalPD R fl lenv (.case (ind, pars) discr brs) res
  | iotaSing : fl.with_prop_case = true → LBEvalPD R fl lenv discr .box →
      indIsPropAndPars lenv ind = some (true, pars) → brs = [(n, f)] →
      LBEvalPD R fl lenv (substl (List.replicate n.length .box) f) res →
      LBEvalPD R fl lenv (.case (ind, pars) discr brs) res
  | fix : fl.with_guarded_fix = true →
      LBEvalPD R fl lenv f (mkApps (.fix mfix idx) argsv) → LBEvalPD R fl lenv a av →
      cunfoldFix mfix idx = some (argsv.length, fn) →
      LBEvalPD R fl lenv (.app (mkApps fn argsv) av) res → LBEvalPD R fl lenv (.app f a) res
  | fixValue : fl.with_guarded_fix = true →
      LBEvalPD R fl lenv f (mkApps (.fix mfix idx) argsv) → LBEvalPD R fl lenv a av →
      cunfoldFix mfix idx = some (narg, fn) → argsv.length < narg →
      LBEvalPD R fl lenv (.app f a) (.app (mkApps (.fix mfix idx) argsv) av)
  | fix' : fl.with_guarded_fix = false → LBEvalPD R fl lenv f (.fix mfix idx) →
      cunfoldFix mfix idx = some (narg, fn) → LBEvalPD R fl lenv a av →
      LBEvalPD R fl lenv (.app fn av) res → LBEvalPD R fl lenv (.app f a) res
  | delta : lookupConst lenv c = some decl → decl.cst_body = some body →
      LBEvalPD R fl lenv body res → LBEvalPD R fl lenv (.const c) res
  | proj : fl.with_constructor_as_block = false →
      LBEvalPD R fl lenv discr (mkApps (.construct p.indType 0 []) args) →
      ctorIsPropParsDecl lenv p.indType 0 = some (false, p.paramCount, cdecl) →
      args.length = p.paramCount + cdecl.nargs → args[p.paramCount + p.fieldIdx]? = some a →
      LBEvalPD R fl lenv a res → LBEvalPD R fl lenv (.proj p discr) res
  | projProp : fl.with_prop_case = true → LBEvalPD R fl lenv discr .box →
      indIsPropAndPars lenv p.indType = some (true, p.paramCount) →
      LBEvalPD R fl lenv (.proj p discr) .box
  | construct : fl.with_constructor_as_block = false →
      lookupCtor lenv ind c = some (mdecl, idecl, cdecl) →
      LBEvalPD R fl lenv f (mkApps (.construct ind c []) args) →
      args.length < mdecl.npars + cdecl.nargs → LBEvalPD R fl lenv a a' →
      LBEvalPD R fl lenv (.app f a) (.app (mkApps (.construct ind c []) args) a')
  | appCong : LBEvalPD R fl lenv f f' →
      (isLambdaT f' || (if fl.with_guarded_fix then isFixApp f' else isFixT f') || isBoxT f' ||
        isConstructApp f' || isPrimApp f' || isRAxAppP R lenv f') = false →
      LBEvalPD R fl lenv a a' → LBEvalPD R fl lenv (.app f a) (.app f' a')
  | prim : LBEvalPD R fl lenv (.prim p) (.prim p)
  | atom : lbAtom fl lenv t = true → LBEvalPD R fl lenv t t
  | axConst : lookupConst lenv c = some ⟨none⟩ → R c = some (ar, g) → 0 < ar →
      LBEvalPD R fl lenv (.const c) (.const c)
  | axPartial : LBEvalPD R fl lenv f (mkApps (.const c) vs) → lookupConst lenv c = some ⟨none⟩ →
      R c = some (ar, g) → vs.length + 1 < ar → LBEvalPD R fl lenv a v →
      LBEvalPD R fl lenv (.app f a) (mkApps (.const c) (vs ++ [v]))
  | axFull : LBEvalPD R fl lenv f (mkApps (.const c) vs) → lookupConst lenv c = some ⟨none⟩ →
      R c = some (ar, g) → vs.length + 1 = ar → LBEvalPD R fl lenv a v → g (vs ++ [v]) = some r →
      LBEvalPD R fl lenv (.app f a) r

variable {R : Realizer} {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- `LBEvalPD R` is included in `LBEvalP R`. -/
theorem LBEvalPD.toP {t v : LBTerm} (h : LBEvalPD R fl lenv t v) : LBEvalP R fl lenv t v := by
  induction h with
  | box _ _ ih1 ih2 => exact .box ih1 ih2
  | beta _ _ _ ih1 ih2 ih3 => exact .beta ih1 ih2 ih3
  | zeta _ _ ih1 ih2 => exact .zeta ih1 ih2
  | iota a _ c d e f _ ih1 ih2 => exact .iota a ih1 c d e f ih2
  | iotaSing a _ c d _ ih1 ih2 => exact .iotaSing a ih1 c d ih2
  | fix a _ _ d _ ih1 ih2 ih3 => exact .fix a ih1 ih2 d ih3
  | fixValue a _ _ d e ih1 ih2 => exact .fixValue a ih1 ih2 d e
  | fix' a _ c _ _ ih1 ih2 ih3 => exact .fix' a ih1 c ih2 ih3
  | delta a b _ ih => exact .delta a b ih
  | proj a _ c d e _ ih1 ih2 => exact .proj a ih1 c d e ih2
  | projProp a _ c ih => exact .projProp a ih c
  | construct a b _ d _ ih1 ih2 => exact .construct a b ih1 d ih2
  | appCong _ b _ ih1 ih2 =>
    refine .appCong ih1 ?_ ih2
    simp only [Bool.or_eq_false_iff] at b ⊢
    exact b.1
  | prim => exact .prim
  | atom a => exact .atom a
  | axConst a b c => exact .axConst a b c
  | axPartial _ b c d _ ih1 ih2 => exact .axPartial ih1 b c d ih2
  | axFull _ b c d _ f ih1 ih2 => exact .axFull ih1 b c d ih2 f

end LcnfProof.Sim
