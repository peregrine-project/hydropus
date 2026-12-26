import LcnfProof.PassBN.Sat

/-!
# λ□ evaluation that does not apply numbers

`LBEvalS R fl lenv`: `LBEvalD R fl lenv` whose β-rule requires that the `λ` is not an
encoding (`encLit? (.lambda na b) = none`). λ□env with `Nat` primitives does not apply an encoding
(`PassB.N.ApplyV.clos`), and pass B represents an encoding by a number, so the step from λ□ to
λ□env is stated for `LBEvalS`. `LBEvalS.toD : LBEvalS R ⊆ LBEvalD R`.
-/

open Lean EraseProof LcnfProof.Sim AsmNat

namespace LcnfProof.PassB.N

/-- `LBEvalD R` whose β-rule does not apply a `λ` that encodes a number (`encLit?`). -/
inductive LBEvalS (R : Realizer) (fl : WcbvFlags) (lenv : GlobalDeclarations) :
    LBTerm → LBTerm → Prop
  | box : LBEvalS R fl lenv a .box → LBEvalS R fl lenv t t' → LBEvalS R fl lenv (.app a t) .box
  | beta : LBEvalS R fl lenv f (.lambda na b) → encLit? (.lambda na b) = none →
      LBEvalS R fl lenv a a' →
      LBEvalS R fl lenv (csubst a' 0 b) res → LBEvalS R fl lenv (.app f a) res
  | zeta : LBEvalS R fl lenv b0 b0' → LBEvalS R fl lenv (csubst b0' 0 b1) res →
      LBEvalS R fl lenv (.letIn na b0 b1) res
  | iota : fl.with_constructor_as_block = false →
      LBEvalS R fl lenv discr (mkApps (.construct ind c []) xargs) →
      ctorIsPropParsDecl lenv ind c = some (false, pars, cdecl) →
      brs[c]? = some br → xargs.length = pars + cdecl.nargs →
      (xargs.drop pars).length = br.1.length →
      LBEvalS R fl lenv (iotaRed pars xargs br) res →
      LBEvalS R fl lenv (.case (ind, pars) discr brs) res
  | iotaSing : fl.with_prop_case = true → LBEvalS R fl lenv discr .box →
      indIsPropAndPars lenv ind = some (true, pars) → brs = [(n, f)] →
      LBEvalS R fl lenv (substl (List.replicate n.length .box) f) res →
      LBEvalS R fl lenv (.case (ind, pars) discr brs) res
  | fix : fl.with_guarded_fix = true →
      LBEvalS R fl lenv f (mkApps (.fix mfix idx) argsv) → LBEvalS R fl lenv a av →
      cunfoldFix mfix idx = some (argsv.length, fn) →
      LBEvalS R fl lenv (.app (mkApps fn argsv) av) res → LBEvalS R fl lenv (.app f a) res
  | fixValue : fl.with_guarded_fix = true →
      LBEvalS R fl lenv f (mkApps (.fix mfix idx) argsv) → LBEvalS R fl lenv a av →
      cunfoldFix mfix idx = some (narg, fn) → argsv.length < narg →
      LBEvalS R fl lenv (.app f a) (.app (mkApps (.fix mfix idx) argsv) av)
  | fix' : fl.with_guarded_fix = false → LBEvalS R fl lenv f (.fix mfix idx) →
      cunfoldFix mfix idx = some (narg, fn) → LBEvalS R fl lenv a av →
      LBEvalS R fl lenv (.app fn av) res → LBEvalS R fl lenv (.app f a) res
  | delta : lookupConst lenv c = some decl → decl.cst_body = some body →
      LBEvalS R fl lenv body res → LBEvalS R fl lenv (.const c) res
  | proj : fl.with_constructor_as_block = false →
      LBEvalS R fl lenv discr (mkApps (.construct p.indType 0 []) xargs) →
      ctorIsPropParsDecl lenv p.indType 0 = some (false, p.paramCount, cdecl) →
      xargs.length = p.paramCount + cdecl.nargs → xargs[p.paramCount + p.fieldIdx]? = some a →
      LBEvalS R fl lenv a res → LBEvalS R fl lenv (.proj p discr) res
  | projProp : fl.with_prop_case = true → LBEvalS R fl lenv discr .box →
      indIsPropAndPars lenv p.indType = some (true, p.paramCount) →
      LBEvalS R fl lenv (.proj p discr) .box
  | construct : fl.with_constructor_as_block = false →
      lookupCtor lenv ind c = some (mdecl, idecl, cdecl) →
      LBEvalS R fl lenv f (mkApps (.construct ind c []) xargs) →
      xargs.length < mdecl.npars + cdecl.nargs → LBEvalS R fl lenv a a' →
      LBEvalS R fl lenv (.app f a) (.app (mkApps (.construct ind c []) xargs) a')
  | appCong : LBEvalS R fl lenv f f' →
      (isLambdaT f' || (if fl.with_guarded_fix then isFixApp f' else isFixT f') || isBoxT f' ||
        isConstructApp f' || isPrimApp f' || isRAxApp R lenv f') = false →
      LBEvalS R fl lenv a a' → LBEvalS R fl lenv (.app f a) (.app f' a')
  | prim : LBEvalS R fl lenv (.prim p) (.prim p)
  | atom : lbAtom fl lenv t = true → LBEvalS R fl lenv t t
  | axConst : lookupConst lenv c = some ⟨none⟩ → R c = some (ar, g) → 0 < ar →
      LBEvalS R fl lenv (.const c) (.const c)
  | axPartial : LBEvalS R fl lenv f (mkApps (.const c) vs) → lookupConst lenv c = some ⟨none⟩ →
      R c = some (ar, g) → vs.length + 1 < ar → LBEvalS R fl lenv a v →
      LBEvalS R fl lenv (.app f a) (mkApps (.const c) (vs ++ [v]))
  | axFull : LBEvalS R fl lenv f (mkApps (.const c) vs) → lookupConst lenv c = some ⟨none⟩ →
      R c = some (ar, g) → vs.length + 1 = ar → LBEvalS R fl lenv a v → g (vs ++ [v]) = some r →
      LBEvalS R fl lenv (.app f a) r

variable {R : Realizer} {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- `LBEvalS R` is included in `LBEvalD R`. -/
theorem LBEvalS.toD {t v : LBTerm} (h : LBEvalS R fl lenv t v) : LBEvalD R fl lenv t v := by
  induction h with
  | box _ _ ih1 ih2 => exact .box ih1 ih2
  | beta _ _ _ _ ih1 ih2 ih3 => exact .beta ih1 ih2 ih3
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
  | appCong _ b _ ih1 ih2 => exact .appCong ih1 b ih2
  | prim => exact .prim
  | atom a => exact .atom a
  | axConst a b c => exact .axConst a b c
  | axPartial _ b c d _ ih1 ih2 => exact .axPartial ih1 b c d ih2
  | axFull _ b c d _ f ih1 ih2 => exact .axFull ih1 b c d ih2 f

/-- `LBEvalS RNatS` is included in `LBEvalD RNat`. -/
theorem LBEvalS.toRNat {t v : LBTerm} (h : LBEvalS RNatS fl lenv t v) :
    LBEvalD RNat fl lenv t v :=
  LBEvalD.ofStrict h.toD

end LcnfProof.PassB.N
