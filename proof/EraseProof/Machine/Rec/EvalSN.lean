import LcnfProof.PassBN.EvalS
import EraseProof.Simulation.RecEval
import EraseProof.Simulation.Ind

/-!
# `LBEvalS` with the size of its derivation

`LBEvalSN R fl lenv t v n`: `LBEvalS R fl lenv t v` with a derivation of size `n` (every rule adds
`1` to the sizes of its evaluation premises; `prim`, `atom` and `axConst` have size `0`), as
`LBEvalN` (`NaturalModel/EraseSim2/StepEval.lean`) is for `LBEval`. `LBEvalSN.toS`
and `LBEvalS.toN` relate the two.
The size is the measure of a strong induction over evaluations whose premises are not immediate
subterms, such as the recursive calls inside an unfolded recursor fixpoint.

Counterpart: none (MetaRocq inducts on its evaluation derivations directly).
-/

open Lean EraseProof LcnfProof.Sim AsmNat
open LcnfProof.PassB.N

namespace EraseProof.Machine.Rec

/-- `LBEvalS` with the size of the derivation. -/
inductive LBEvalSN (R : Realizer) (fl : WcbvFlags) (lenv : GlobalDeclarations) :
    LBTerm → LBTerm → Nat → Prop
  | box : LBEvalSN R fl lenv a .box n1 → LBEvalSN R fl lenv t t' n2 → LBEvalSN R fl lenv (.app a t) .box (n1 + n2 + 1)
  | beta : LBEvalSN R fl lenv f (.lambda na b) n1 → encLit? (.lambda na b) = none →
      LBEvalSN R fl lenv a a' n2 →
      LBEvalSN R fl lenv (csubst a' 0 b) res n3 → LBEvalSN R fl lenv (.app f a) res (n1 + n2 + n3 + 1)
  | zeta : LBEvalSN R fl lenv b0 b0' n1 → LBEvalSN R fl lenv (csubst b0' 0 b1) res n2 →
      LBEvalSN R fl lenv (.letIn na b0 b1) res (n1 + n2 + 1)
  | iota : fl.with_constructor_as_block = false →
      LBEvalSN R fl lenv discr (mkApps (.construct ind c []) xargs) n1 →
      ctorIsPropParsDecl lenv ind c = some (false, pars, cdecl) →
      brs[c]? = some br → xargs.length = pars + cdecl.nargs →
      (xargs.drop pars).length = br.1.length →
      LBEvalSN R fl lenv (iotaRed pars xargs br) res n2 →
      LBEvalSN R fl lenv (.case (ind, pars) discr brs) res (n1 + n2 + 1)
  | iotaSing : fl.with_prop_case = true → LBEvalSN R fl lenv discr .box n1 →
      indIsPropAndPars lenv ind = some (true, pars) → brs = [(n, f)] →
      LBEvalSN R fl lenv (substl (List.replicate n.length .box) f) res n2 →
      LBEvalSN R fl lenv (.case (ind, pars) discr brs) res (n1 + n2 + 1)
  | fix : fl.with_guarded_fix = true →
      LBEvalSN R fl lenv f (mkApps (.fix mfix idx) argsv) n1 → LBEvalSN R fl lenv a av n2 →
      cunfoldFix mfix idx = some (argsv.length, fn) →
      LBEvalSN R fl lenv (.app (mkApps fn argsv) av) res n3 → LBEvalSN R fl lenv (.app f a) res (n1 + n2 + n3 + 1)
  | fixValue : fl.with_guarded_fix = true →
      LBEvalSN R fl lenv f (mkApps (.fix mfix idx) argsv) n1 → LBEvalSN R fl lenv a av n2 →
      cunfoldFix mfix idx = some (narg, fn) → argsv.length < narg →
      LBEvalSN R fl lenv (.app f a) (.app (mkApps (.fix mfix idx) argsv) av) (n1 + n2 + 1)
  | fix' : fl.with_guarded_fix = false → LBEvalSN R fl lenv f (.fix mfix idx) n1 →
      cunfoldFix mfix idx = some (narg, fn) → LBEvalSN R fl lenv a av n2 →
      LBEvalSN R fl lenv (.app fn av) res n3 → LBEvalSN R fl lenv (.app f a) res (n1 + n2 + n3 + 1)
  | delta : lookupConst lenv c = some decl → decl.cst_body = some body →
      LBEvalSN R fl lenv body res n1 → LBEvalSN R fl lenv (.const c) res (n1 + 1)
  | proj : fl.with_constructor_as_block = false →
      LBEvalSN R fl lenv discr (mkApps (.construct p.indType 0 []) xargs) n1 →
      ctorIsPropParsDecl lenv p.indType 0 = some (false, p.paramCount, cdecl) →
      xargs.length = p.paramCount + cdecl.nargs → xargs[p.paramCount + p.fieldIdx]? = some a →
      LBEvalSN R fl lenv a res n2 → LBEvalSN R fl lenv (.proj p discr) res (n1 + n2 + 1)
  | projProp : fl.with_prop_case = true → LBEvalSN R fl lenv discr .box n1 →
      indIsPropAndPars lenv p.indType = some (true, p.paramCount) →
      LBEvalSN R fl lenv (.proj p discr) .box (n1 + 1)
  | construct : fl.with_constructor_as_block = false →
      lookupCtor lenv ind c = some (mdecl, idecl, cdecl) →
      LBEvalSN R fl lenv f (mkApps (.construct ind c []) xargs) n1 →
      xargs.length < mdecl.npars + cdecl.nargs → LBEvalSN R fl lenv a a' n2 →
      LBEvalSN R fl lenv (.app f a) (.app (mkApps (.construct ind c []) xargs) a') (n1 + n2 + 1)
  | appCong : LBEvalSN R fl lenv f f' n1 →
      (isLambdaT f' || (if fl.with_guarded_fix then isFixApp f' else isFixT f') || isBoxT f' ||
        isConstructApp f' || isPrimApp f' || isRAxApp R lenv f') = false →
      LBEvalSN R fl lenv a a' n2 → LBEvalSN R fl lenv (.app f a) (.app f' a') (n1 + n2 + 1)
  | prim : LBEvalSN R fl lenv (.prim p) (.prim p) 0
  | atom : lbAtom fl lenv t = true → LBEvalSN R fl lenv t t 0
  | axConst : lookupConst lenv c = some ⟨none⟩ → R c = some (ar, g) → 0 < ar →
      LBEvalSN R fl lenv (.const c) (.const c) 0
  | axPartial : LBEvalSN R fl lenv f (mkApps (.const c) vs) n1 → lookupConst lenv c = some ⟨none⟩ →
      R c = some (ar, g) → vs.length + 1 < ar → LBEvalSN R fl lenv a v n2 →
      LBEvalSN R fl lenv (.app f a) (mkApps (.const c) (vs ++ [v])) (n1 + n2 + 1)
  | axFull : LBEvalSN R fl lenv f (mkApps (.const c) vs) n1 → lookupConst lenv c = some ⟨none⟩ →
      R c = some (ar, g) → vs.length + 1 = ar → LBEvalSN R fl lenv a v n2 → g (vs ++ [v]) = some r →
      LBEvalSN R fl lenv (.app f a) r (n1 + n2 + 1)

variable {R : Realizer} {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- A sized derivation is a derivation. -/
theorem LBEvalSN.toS {t v : LBTerm} {n : Nat} (h : LBEvalSN R fl lenv t v n) :
    LBEvalS R fl lenv t v := by
  induction h with
  | box _ _ ih1 ih2 => exact .box ih1 ih2
  | beta _ h2 _ _ ih1 ih2 ih3 => exact .beta ih1 h2 ih2 ih3
  | zeta _ _ ih1 ih2 => exact .zeta ih1 ih2
  | iota h1 _ h3 h4 h5 h6 _ ih1 ih2 => exact .iota h1 ih1 h3 h4 h5 h6 ih2
  | iotaSing h1 _ h3 h4 _ ih1 ih2 => exact .iotaSing h1 ih1 h3 h4 ih2
  | fix h1 _ _ h4 _ ih1 ih2 ih3 => exact .fix h1 ih1 ih2 h4 ih3
  | fixValue h1 _ _ h4 h5 ih1 ih2 => exact .fixValue h1 ih1 ih2 h4 h5
  | fix' h1 _ h3 _ _ ih1 ih2 ih3 => exact .fix' h1 ih1 h3 ih2 ih3
  | delta h1 h2 _ ih1 => exact .delta h1 h2 ih1
  | proj h1 _ h3 h4 h5 _ ih1 ih2 => exact .proj h1 ih1 h3 h4 h5 ih2
  | projProp h1 _ h3 ih1 => exact .projProp h1 ih1 h3
  | construct h1 h2 _ h4 _ ih1 ih2 => exact .construct h1 h2 ih1 h4 ih2
  | appCong _ h2 _ ih1 ih2 => exact .appCong ih1 h2 ih2
  | prim => exact .prim
  | atom h1 => exact .atom h1
  | axConst h1 h2 h3 => exact .axConst h1 h2 h3
  | axPartial _ h2 h3 h4 _ ih1 ih2 => exact .axPartial ih1 h2 h3 h4 ih2
  | axFull _ h2 h3 h4 _ h6 ih1 ih2 => exact .axFull ih1 h2 h3 h4 ih2 h6

/-- Every derivation has a size. -/
theorem LBEvalS.toN {t v : LBTerm} (h : LBEvalS R fl lenv t v) : ∃ n, LBEvalSN R fl lenv t v n := by
  induction h with
  | box _ _ ih1 ih2 =>
    obtain ⟨n1, g1⟩ := ih1
    obtain ⟨n2, g2⟩ := ih2
    exact ⟨_, .box g1 g2⟩
  | beta _ h2 _ _ ih1 ih2 ih3 =>
    obtain ⟨n1, g1⟩ := ih1
    obtain ⟨n2, g2⟩ := ih2
    obtain ⟨n3, g3⟩ := ih3
    exact ⟨_, .beta g1 h2 g2 g3⟩
  | zeta _ _ ih1 ih2 =>
    obtain ⟨n1, g1⟩ := ih1
    obtain ⟨n2, g2⟩ := ih2
    exact ⟨_, .zeta g1 g2⟩
  | iota h1 _ h3 h4 h5 h6 _ ih1 ih2 =>
    obtain ⟨n1, g1⟩ := ih1
    obtain ⟨n2, g2⟩ := ih2
    exact ⟨_, .iota h1 g1 h3 h4 h5 h6 g2⟩
  | iotaSing h1 _ h3 h4 _ ih1 ih2 =>
    obtain ⟨n1, g1⟩ := ih1
    obtain ⟨n2, g2⟩ := ih2
    exact ⟨_, .iotaSing h1 g1 h3 h4 g2⟩
  | fix h1 _ _ h4 _ ih1 ih2 ih3 =>
    obtain ⟨n1, g1⟩ := ih1
    obtain ⟨n2, g2⟩ := ih2
    obtain ⟨n3, g3⟩ := ih3
    exact ⟨_, .fix h1 g1 g2 h4 g3⟩
  | fixValue h1 _ _ h4 h5 ih1 ih2 =>
    obtain ⟨n1, g1⟩ := ih1
    obtain ⟨n2, g2⟩ := ih2
    exact ⟨_, .fixValue h1 g1 g2 h4 h5⟩
  | fix' h1 _ h3 _ _ ih1 ih2 ih3 =>
    obtain ⟨n1, g1⟩ := ih1
    obtain ⟨n2, g2⟩ := ih2
    obtain ⟨n3, g3⟩ := ih3
    exact ⟨_, .fix' h1 g1 h3 g2 g3⟩
  | delta h1 h2 _ ih1 =>
    obtain ⟨n1, g1⟩ := ih1
    exact ⟨_, .delta h1 h2 g1⟩
  | proj h1 _ h3 h4 h5 _ ih1 ih2 =>
    obtain ⟨n1, g1⟩ := ih1
    obtain ⟨n2, g2⟩ := ih2
    exact ⟨_, .proj h1 g1 h3 h4 h5 g2⟩
  | projProp h1 _ h3 ih1 =>
    obtain ⟨n1, g1⟩ := ih1
    exact ⟨_, .projProp h1 g1 h3⟩
  | construct h1 h2 _ h4 _ ih1 ih2 =>
    obtain ⟨n1, g1⟩ := ih1
    obtain ⟨n2, g2⟩ := ih2
    exact ⟨_, .construct h1 h2 g1 h4 g2⟩
  | appCong _ h2 _ ih1 ih2 =>
    obtain ⟨n1, g1⟩ := ih1
    obtain ⟨n2, g2⟩ := ih2
    exact ⟨_, .appCong g1 h2 g2⟩
  | prim =>
    exact ⟨_, .prim ⟩
  | atom h1 =>
    exact ⟨_, .atom h1⟩
  | axConst h1 h2 h3 =>
    exact ⟨_, .axConst h1 h2 h3⟩
  | axPartial _ h2 h3 h4 _ ih1 ih2 =>
    obtain ⟨n1, g1⟩ := ih1
    obtain ⟨n2, g2⟩ := ih2
    exact ⟨_, .axPartial g1 h2 h3 h4 g2⟩
  | axFull _ h2 h3 h4 _ h6 ih1 ih2 =>
    obtain ⟨n1, g1⟩ := ih1
    obtain ⟨n2, g2⟩ := ih2
    exact ⟨_, .axFull g1 h2 h3 h4 g2 h6⟩


/-- **The argument of an evaluated application has a smaller derivation**: every rule for an
application evaluates its argument. -/
theorem LBEvalSN.app_arg {f a r : LBTerm} {n : Nat} (h : LBEvalSN R fl lenv (.app f a) r n) :
    ∃ a' m, m < n ∧ LBEvalSN R fl lenv a a' m := by
  cases h with
  | box _ h2 => exact ⟨_, _, by omega, h2⟩
  | beta _ _ h2 _ => exact ⟨_, _, by omega, h2⟩
  | fix _ _ h2 _ _ => exact ⟨_, _, by omega, h2⟩
  | fixValue _ _ h2 _ _ => exact ⟨_, _, by omega, h2⟩
  | fix' _ _ _ h2 _ => exact ⟨_, _, by omega, h2⟩
  | construct _ _ _ _ h2 => exact ⟨_, _, by omega, h2⟩
  | appCong _ _ h2 => exact ⟨_, _, by omega, h2⟩
  | axPartial _ _ _ _ h2 => exact ⟨_, _, by omega, h2⟩
  | axFull _ _ _ _ h2 _ => exact ⟨_, _, by omega, h2⟩
  | atom h1 => simp [lbAtom] at h1

/-- **The head of an evaluated application has a smaller derivation.** -/
theorem LBEvalSN.app_fn {f a r : LBTerm} {n : Nat} (h : LBEvalSN R fl lenv (.app f a) r n) :
    ∃ f' m, m < n ∧ LBEvalSN R fl lenv f f' m := by
  cases h with
  | box h1 _ => exact ⟨_, _, by omega, h1⟩
  | beta h1 _ _ _ => exact ⟨_, _, by omega, h1⟩
  | fix _ h1 _ _ _ => exact ⟨_, _, by omega, h1⟩
  | fixValue _ h1 _ _ _ => exact ⟨_, _, by omega, h1⟩
  | fix' _ h1 _ _ _ => exact ⟨_, _, by omega, h1⟩
  | construct _ _ h1 _ _ => exact ⟨_, _, by omega, h1⟩
  | appCong h1 _ _ => exact ⟨_, _, by omega, h1⟩
  | axPartial h1 _ _ _ _ => exact ⟨_, _, by omega, h1⟩
  | axFull h1 _ _ _ _ _ => exact ⟨_, _, by omega, h1⟩
  | atom h1 => simp [lbAtom] at h1


/-- **The arguments of an evaluated spine have smaller derivations.** -/
theorem LBEvalSN.mkApps_arg {H : LBTerm} :
    ∀ {args : List LBTerm} {r : LBTerm} {n : Nat}, LBEvalSN R fl lenv (mkApps H args) r n →
      ∀ a ∈ args, ∃ a' m, m < n ∧ LBEvalSN R fl lenv a a' m := by
  intro args
  induction args using List.reverseRecOn with
  | nil => intro _ _ _ a ha; simp at ha
  | append_singleton args b ih =>
    intro r n h a ha
    rw [RecEval.mkApps_snoc] at h
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨_, m, hm, h1⟩ := h.app_fn
      obtain ⟨a', m', hm', h2⟩ := ih h1 a ha
      exact ⟨a', m', by omega, h2⟩
    · rw [List.mem_singleton.1 ha]
      exact h.app_arg


/-- **A `case` on a constructor value, with sizes**: the scrutinee evaluates to itself, so the
evaluation is the `iota` rule at that value, and the selected branch has a smaller derivation. -/
theorem LBEvalSN.case_ctor_inv {ind : InductiveId} {pars : Nat} {c : Nat} {xargs : List LBTerm}
    {brs : List (List BinderName × LBTerm)} {r : LBTerm} {n : Nat}
    (hv : LBEvalS R defaultFlags lenv (mkApps (.construct ind c []) xargs)
      (mkApps (.construct ind c []) xargs))
    (h : LBEvalSN R defaultFlags lenv (.case (ind, pars) (mkApps (.construct ind c []) xargs) brs)
      r n) :
    ∃ br m, brs[c]? = some br ∧ m < n ∧ LBEvalSN R defaultFlags lenv (iotaRed pars xargs br) r m := by
  cases h with
  | iota _ h1 _ h3 _ _ h6 =>
    have e := AsmNat.LBEvalD.deterministic h1.toS.toD hv.toD
    have hh := congrArg headOf e
    simp only [headOf_mkApps, headOf] at hh
    obtain ⟨-, rfl, -⟩ := LBTerm.construct.inj hh
    obtain rfl := SimInd.mkApps_construct_inj e
    exact ⟨_, _, h3, by omega, h6⟩
  | iotaSing _ h1 =>
    have e := AsmNat.LBEvalD.deterministic h1.toS.toD hv.toD
    exact absurd e.symm SimInd.mkApps_construct_ne_box
  | atom h1 => simp [lbAtom] at h1


/-- **A head replaced by one whose evaluations are no larger, with sizes.** -/
theorem LBEvalSN.app_head {X Y a r : LBTerm} {n : Nat}
    (hXY : ∀ f' k, LBEvalSN R fl lenv X f' k → ∃ k', k' ≤ k ∧ LBEvalSN R fl lenv Y f' k')
    (h : LBEvalSN R fl lenv (.app X a) r n) : ∃ n', n' ≤ n ∧ LBEvalSN R fl lenv (.app Y a) r n' := by
  cases h with
  | box h1 h2 => obtain ⟨k, hk, g⟩ := hXY _ _ h1; exact ⟨_, by omega, .box g h2⟩
  | beta h1 e h2 h3 => obtain ⟨k, hk, g⟩ := hXY _ _ h1; exact ⟨_, by omega, .beta g e h2 h3⟩
  | fix e h1 h2 d h3 => obtain ⟨k, hk, g⟩ := hXY _ _ h1; exact ⟨_, by omega, .fix e g h2 d h3⟩
  | fixValue e h1 h2 d l => obtain ⟨k, hk, g⟩ := hXY _ _ h1; exact ⟨_, by omega, .fixValue e g h2 d l⟩
  | fix' e h1 d h2 h3 => obtain ⟨k, hk, g⟩ := hXY _ _ h1; exact ⟨_, by omega, .fix' e g d h2 h3⟩
  | construct e c h1 l h2 =>
    obtain ⟨k, hk, g⟩ := hXY _ _ h1; exact ⟨_, by omega, .construct e c g l h2⟩
  | appCong h1 e h2 => obtain ⟨k, hk, g⟩ := hXY _ _ h1; exact ⟨_, by omega, .appCong g e h2⟩
  | axPartial h1 c d e h2 =>
    obtain ⟨k, hk, g⟩ := hXY _ _ h1; exact ⟨_, by omega, .axPartial g c d e h2⟩
  | axFull h1 c d e h2 f =>
    obtain ⟨k, hk, g⟩ := hXY _ _ h1; exact ⟨_, by omega, .axFull g c d e h2 f⟩
  | atom h1 => simp [lbAtom] at h1

/-- **A head replaced in a spine, with sizes.** -/
theorem LBEvalSN.mkApps_head {X Y : LBTerm}
    (hXY : ∀ f' k, LBEvalSN R fl lenv X f' k → ∃ k', k' ≤ k ∧ LBEvalSN R fl lenv Y f' k') :
    ∀ (args : List LBTerm) (r : LBTerm) (n : Nat), LBEvalSN R fl lenv (mkApps X args) r n →
      ∃ n', n' ≤ n ∧ LBEvalSN R fl lenv (mkApps Y args) r n' := by
  intro args
  induction args using List.reverseRecOn with
  | nil => exact fun r n h => hXY r n h
  | append_singleton args y ih =>
    intro r n h
    rw [RecEval.mkApps_snoc] at h ⊢
    exact h.app_head fun f' k hf => ih f' k hf


/-- **A β-step on `□` at the head, with sizes**: an evaluation of `(λ x. B) □` is one of
`B[□/x]`, no larger. -/
theorem LBEvalSN.beta_box_inv {x : BinderName} {B f' : LBTerm} {k : Nat}
    (h : LBEvalSN R fl lenv (.app (.lambda x B) .box) f' k) :
    ∃ k', k' ≤ k ∧ LBEvalSN R fl lenv (csubst .box 0 B) f' k' := by
  have hl : LBEvalS R fl lenv (.lambda x B) (.lambda x B) := .atom rfl
  have hb : LBEvalS R fl lenv LBTerm.box LBTerm.box := .atom rfl
  cases h with
  | beta h1 _ h2 h3 =>
    have e1 := AsmNat.LBEvalD.deterministic h1.toS.toD hl.toD
    cases e1
    have e2 := AsmNat.LBEvalD.deterministic h2.toS.toD hb.toD
    cases e2
    exact ⟨_, by omega, h3⟩
  | box h1 _ => cases AsmNat.LBEvalD.deterministic h1.toS.toD hl.toD
  | fix _ h1 =>
    have e := congrArg headOf (AsmNat.LBEvalD.deterministic h1.toS.toD hl.toD)
    simp [headOf_mkApps, headOf] at e
  | fixValue _ h1 =>
    have e := congrArg headOf (AsmNat.LBEvalD.deterministic h1.toS.toD hl.toD)
    simp [headOf_mkApps, headOf] at e
  | fix' _ h1 => cases AsmNat.LBEvalD.deterministic h1.toS.toD hl.toD
  | construct _ _ h1 =>
    have e := congrArg headOf (AsmNat.LBEvalD.deterministic h1.toS.toD hl.toD)
    simp [headOf_mkApps, headOf] at e
  | appCong h1 e _ =>
    cases AsmNat.LBEvalD.deterministic h1.toS.toD hl.toD
    simp [isLambdaT] at e
  | axPartial h1 =>
    have e := congrArg headOf (AsmNat.LBEvalD.deterministic h1.toS.toD hl.toD)
    simp [headOf_mkApps, headOf] at e
  | axFull h1 =>
    have e := congrArg headOf (AsmNat.LBEvalD.deterministic h1.toS.toD hl.toD)
    simp [headOf_mkApps, headOf] at e
  | atom h1 => simp [lbAtom] at h1

end EraseProof.Machine.Rec
