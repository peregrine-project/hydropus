import EraseProof.TargetFacts

/-!
# λ□ evaluation with a step count

`LBEvalN fl lenv t v n`: `LBEval fl lenv t v` with a derivation of size `n` (every rule adds `1`
to the sizes of its evaluation premises). The block rules (`iotaBlock`, `projBlock`,
`constructBlock`) are left out: they need `with_constructor_as_block = true`, and the theorems of
this module assume `with_constructor_as_block = false` (as `errel_sim`).

`lbevalN_of_lbeval` and `LBEvalN.toEval` relate the two. The count is the index of the
step-indexed relation of `LogRel.lean`.
-/

namespace NaturalModel.EraseSim2

open EraseProof

section
variable (fl : WcbvFlags) (lenv : GlobalDeclarations)

/-- `LBEval` with the size of the derivation. -/
inductive LBEvalN : LBTerm → LBTerm → Nat → Prop
  | box : LBEvalN a .box n₁ → LBEvalN t t' n₂ → LBEvalN (.app a t) .box (n₁ + n₂ + 1)
  | beta : LBEvalN f (.lambda na b) n₁ → LBEvalN a a' n₂ →
      LBEvalN (csubst a' 0 b) res n₃ → LBEvalN (.app f a) res (n₁ + n₂ + n₃ + 1)
  | zeta : LBEvalN b0 b0' n₁ → LBEvalN (csubst b0' 0 b1) res n₂ →
      LBEvalN (.letIn na b0 b1) res (n₁ + n₂ + 1)
  | iota : fl.with_constructor_as_block = false →
      LBEvalN discr (mkApps (.construct ind c []) args) n₁ →
      ctorIsPropParsDecl lenv ind c = some (false, pars, cdecl) →
      brs[c]? = some br → args.length = pars + cdecl.nargs →
      (args.drop pars).length = br.1.length →
      LBEvalN (iotaRed pars args br) res n₂ → LBEvalN (.case (ind, pars) discr brs) res (n₁ + n₂ + 1)
  | iotaSing : fl.with_prop_case = true → LBEvalN discr .box n₁ →
      indIsPropAndPars lenv ind = some (true, pars) → brs = [(nm, f)] →
      LBEvalN (substl (List.replicate nm.length .box) f) res n₂ →
      LBEvalN (.case (ind, pars) discr brs) res (n₁ + n₂ + 1)
  | fix : fl.with_guarded_fix = true →
      LBEvalN f (mkApps (.fix mfix idx) argsv) n₁ → LBEvalN a av n₂ →
      cunfoldFix mfix idx = some (argsv.length, fn) →
      LBEvalN (.app (mkApps fn argsv) av) res n₃ → LBEvalN (.app f a) res (n₁ + n₂ + n₃ + 1)
  | fixValue : fl.with_guarded_fix = true →
      LBEvalN f (mkApps (.fix mfix idx) argsv) n₁ → LBEvalN a av n₂ →
      cunfoldFix mfix idx = some (narg, fn) → argsv.length < narg →
      LBEvalN (.app f a) (.app (mkApps (.fix mfix idx) argsv) av) (n₁ + n₂ + 1)
  | fix' : fl.with_guarded_fix = false → LBEvalN f (.fix mfix idx) n₁ →
      cunfoldFix mfix idx = some (narg, fn) → LBEvalN a av n₂ →
      LBEvalN (.app fn av) res n₃ → LBEvalN (.app f a) res (n₁ + n₂ + n₃ + 1)
  | delta : lookupConst lenv c = some decl → decl.cst_body = some body →
      LBEvalN body res n₁ → LBEvalN (.const c) res (n₁ + 1)
  | proj : fl.with_constructor_as_block = false →
      LBEvalN discr (mkApps (.construct p.indType 0 []) args) n₁ →
      ctorIsPropParsDecl lenv p.indType 0 = some (false, p.paramCount, cdecl) →
      args.length = p.paramCount + cdecl.nargs → args[p.paramCount + p.fieldIdx]? = some a →
      LBEvalN a res n₂ → LBEvalN (.proj p discr) res (n₁ + n₂ + 1)
  | projProp : fl.with_prop_case = true → LBEvalN discr .box n₁ →
      indIsPropAndPars lenv p.indType = some (true, p.paramCount) →
      LBEvalN (.proj p discr) .box (n₁ + 1)
  | construct : fl.with_constructor_as_block = false →
      lookupCtor lenv ind c = some (mdecl, idecl, cdecl) →
      LBEvalN f (mkApps (.construct ind c []) args) n₁ →
      args.length < mdecl.npars + cdecl.nargs → LBEvalN a a' n₂ →
      LBEvalN (.app f a) (.app (mkApps (.construct ind c []) args) a') (n₁ + n₂ + 1)
  | appCong : LBEvalN f f' n₁ →
      (isLambdaT f' || (if fl.with_guarded_fix then isFixApp f' else isFixT f') || isBoxT f' ||
        isConstructApp f' || isPrimApp f') = false →
      LBEvalN a a' n₂ → LBEvalN (.app f a) (.app f' a') (n₁ + n₂ + 1)
  | prim : LBEvalN (.prim p) (.prim p) 0
  | atom : lbAtom fl lenv t = true → LBEvalN t t 0

end

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

theorem LBEvalN.toEval {t v : LBTerm} {n : Nat} (h : LBEvalN fl lenv t v n) : LBEval fl lenv t v := by
  induction h with
  | box _ _ ih₁ ih₂ => exact .box ih₁ ih₂
  | beta _ _ _ ih₁ ih₂ ih₃ => exact .beta ih₁ ih₂ ih₃
  | zeta _ _ ih₁ ih₂ => exact .zeta ih₁ ih₂
  | iota h₁ _ h₃ h₄ h₅ h₆ _ ih₁ ih₂ => exact .iota h₁ ih₁ h₃ h₄ h₅ h₆ ih₂
  | iotaSing h₁ _ h₃ h₄ _ ih₁ ih₂ => exact .iotaSing h₁ ih₁ h₃ h₄ ih₂
  | fix h₁ _ _ h₄ _ ih₁ ih₂ ih₃ => exact .fix h₁ ih₁ ih₂ h₄ ih₃
  | fixValue h₁ _ _ h₄ h₅ ih₁ ih₂ => exact .fixValue h₁ ih₁ ih₂ h₄ h₅
  | fix' h₁ _ h₃ _ _ ih₁ ih₂ ih₃ => exact .fix' h₁ ih₁ h₃ ih₂ ih₃
  | delta h₁ h₂ _ ih => exact .delta h₁ h₂ ih
  | proj h₁ _ h₃ h₄ h₅ _ ih₁ ih₂ => exact .proj h₁ ih₁ h₃ h₄ h₅ ih₂
  | projProp h₁ _ h₃ ih => exact .projProp h₁ ih h₃
  | construct h₁ h₂ _ h₄ _ ih₁ ih₂ => exact .construct h₁ h₂ ih₁ h₄ ih₂
  | appCong _ h₂ _ ih₁ ih₂ => exact .appCong ih₁ h₂ ih₂
  | prim => exact .prim
  | atom h => exact .atom h

theorem lbevalN_of_lbeval (hfl : fl.with_constructor_as_block = false) {t v : LBTerm}
    (h : LBEval fl lenv t v) : ∃ n, LBEvalN fl lenv t v n := by
  induction h using LBEval.ind with
  | box _ _ ih₁ ih₂ =>
    obtain ⟨_, h₁⟩ := ih₁; obtain ⟨_, h₂⟩ := ih₂; exact ⟨_, .box h₁ h₂⟩
  | beta _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨_, h₁⟩ := ih₁; obtain ⟨_, h₂⟩ := ih₂; obtain ⟨_, h₃⟩ := ih₃
    exact ⟨_, .beta h₁ h₂ h₃⟩
  | zeta _ _ ih₁ ih₂ =>
    obtain ⟨_, h₁⟩ := ih₁; obtain ⟨_, h₂⟩ := ih₂; exact ⟨_, .zeta h₁ h₂⟩
  | iota h₁ _ h₃ h₄ h₅ h₆ _ ih₁ ih₂ =>
    obtain ⟨_, e₁⟩ := ih₁; obtain ⟨_, e₂⟩ := ih₂; exact ⟨_, .iota h₁ e₁ h₃ h₄ h₅ h₆ e₂⟩
  | iotaBlock h₁ => rw [hfl] at h₁; cases h₁
  | iotaSing h₁ _ h₃ h₄ _ ih₁ ih₂ =>
    obtain ⟨_, e₁⟩ := ih₁; obtain ⟨_, e₂⟩ := ih₂; exact ⟨_, .iotaSing h₁ e₁ h₃ h₄ e₂⟩
  | fix h₁ _ _ h₄ _ ih₁ ih₂ ih₃ =>
    obtain ⟨_, e₁⟩ := ih₁; obtain ⟨_, e₂⟩ := ih₂; obtain ⟨_, e₃⟩ := ih₃
    exact ⟨_, .fix h₁ e₁ e₂ h₄ e₃⟩
  | fixValue h₁ _ _ h₄ h₅ ih₁ ih₂ =>
    obtain ⟨_, e₁⟩ := ih₁; obtain ⟨_, e₂⟩ := ih₂; exact ⟨_, .fixValue h₁ e₁ e₂ h₄ h₅⟩
  | fix' h₁ _ h₃ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨_, e₁⟩ := ih₁; obtain ⟨_, e₂⟩ := ih₂; obtain ⟨_, e₃⟩ := ih₃
    exact ⟨_, .fix' h₁ e₁ h₃ e₂ e₃⟩
  | delta h₁ h₂ _ ih => obtain ⟨_, e⟩ := ih; exact ⟨_, .delta h₁ h₂ e⟩
  | proj h₁ _ h₃ h₄ h₅ _ ih₁ ih₂ =>
    obtain ⟨_, e₁⟩ := ih₁; obtain ⟨_, e₂⟩ := ih₂; exact ⟨_, .proj h₁ e₁ h₃ h₄ h₅ e₂⟩
  | projBlock h₁ => rw [hfl] at h₁; cases h₁
  | projProp h₁ _ h₃ ih => obtain ⟨_, e⟩ := ih; exact ⟨_, .projProp h₁ e h₃⟩
  | construct h₁ h₂ _ h₄ _ ih₁ ih₂ =>
    obtain ⟨_, e₁⟩ := ih₁; obtain ⟨_, e₂⟩ := ih₂; exact ⟨_, .construct h₁ h₂ e₁ h₄ e₂⟩
  | constructBlock h₁ => rw [hfl] at h₁; cases h₁
  | appCong _ h₂ _ ih₁ ih₂ =>
    obtain ⟨_, e₁⟩ := ih₁; obtain ⟨_, e₂⟩ := ih₂; exact ⟨_, .appCong e₁ h₂ e₂⟩
  | prim => exact ⟨_, .prim⟩
  | atom h => exact ⟨_, .atom h⟩

end NaturalModel.EraseSim2
