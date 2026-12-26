import Asm.Nat.Enc
import EraseProof.Test.LBEval

/-!
# Deterministic λ□ evaluation with realised axioms

A realizer `R` gives some axioms `c` of a λ□ environment an arity and a function `g` on λ□ values.
`LBEvalD R fl lenv` is call-by-value evaluation of λ□ in which such an axiom, applied to as many
values as its arity, evaluates to the result of `g`; with fewer arguments it is a value. The rule
`appCong` for a stuck application is restricted to functions that are not a spine of a realised
axiom (`isRAxApp`): otherwise `Nat.add a b` would evaluate both to the result of the realizer and to
itself. There are no rules for constructors that carry their arguments in a block, since the
pipeline's flags `defaultFlags` have `with_constructor_as_block = false`.

`LBEvalD.deterministic`: a term has at most one value.
-/

open Lean EraseProof LcnfProof.Sim

namespace AsmNat

/-- `t` is headed by an axiom of `lenv` (an entry without body) that `R` realises. -/
def isRAxApp (R : Realizer) (lenv : GlobalDeclarations) (t : LBTerm) : Bool :=
  match headOf t with
  | .const c => (lookupConst lenv c).any (fun d => d.cst_body.isNone) && (R c).isSome
  | _ => false

/-- λ□ evaluation with the axioms realised by `R`, deterministic (see the module docstring). -/
inductive LBEvalD (R : Realizer) (fl : WcbvFlags) (lenv : GlobalDeclarations) :
    LBTerm → LBTerm → Prop
  | box : LBEvalD R fl lenv a .box → LBEvalD R fl lenv t t' → LBEvalD R fl lenv (.app a t) .box
  | beta : LBEvalD R fl lenv f (.lambda na b) → LBEvalD R fl lenv a a' →
      LBEvalD R fl lenv (csubst a' 0 b) res → LBEvalD R fl lenv (.app f a) res
  | zeta : LBEvalD R fl lenv b0 b0' → LBEvalD R fl lenv (csubst b0' 0 b1) res →
      LBEvalD R fl lenv (.letIn na b0 b1) res
  | iota : fl.with_constructor_as_block = false →
      LBEvalD R fl lenv discr (mkApps (.construct ind c []) args) →
      ctorIsPropParsDecl lenv ind c = some (false, pars, cdecl) →
      brs[c]? = some br → args.length = pars + cdecl.nargs →
      (args.drop pars).length = br.1.length →
      LBEvalD R fl lenv (iotaRed pars args br) res →
      LBEvalD R fl lenv (.case (ind, pars) discr brs) res
  | iotaSing : fl.with_prop_case = true → LBEvalD R fl lenv discr .box →
      indIsPropAndPars lenv ind = some (true, pars) → brs = [(n, f)] →
      LBEvalD R fl lenv (substl (List.replicate n.length .box) f) res →
      LBEvalD R fl lenv (.case (ind, pars) discr brs) res
  | fix : fl.with_guarded_fix = true →
      LBEvalD R fl lenv f (mkApps (.fix mfix idx) argsv) → LBEvalD R fl lenv a av →
      cunfoldFix mfix idx = some (argsv.length, fn) →
      LBEvalD R fl lenv (.app (mkApps fn argsv) av) res → LBEvalD R fl lenv (.app f a) res
  | fixValue : fl.with_guarded_fix = true →
      LBEvalD R fl lenv f (mkApps (.fix mfix idx) argsv) → LBEvalD R fl lenv a av →
      cunfoldFix mfix idx = some (narg, fn) → argsv.length < narg →
      LBEvalD R fl lenv (.app f a) (.app (mkApps (.fix mfix idx) argsv) av)
  | fix' : fl.with_guarded_fix = false → LBEvalD R fl lenv f (.fix mfix idx) →
      cunfoldFix mfix idx = some (narg, fn) → LBEvalD R fl lenv a av →
      LBEvalD R fl lenv (.app fn av) res → LBEvalD R fl lenv (.app f a) res
  | delta : lookupConst lenv c = some decl → decl.cst_body = some body →
      LBEvalD R fl lenv body res → LBEvalD R fl lenv (.const c) res
  | proj : fl.with_constructor_as_block = false →
      LBEvalD R fl lenv discr (mkApps (.construct p.indType 0 []) args) →
      ctorIsPropParsDecl lenv p.indType 0 = some (false, p.paramCount, cdecl) →
      args.length = p.paramCount + cdecl.nargs → args[p.paramCount + p.fieldIdx]? = some a →
      LBEvalD R fl lenv a res → LBEvalD R fl lenv (.proj p discr) res
  | projProp : fl.with_prop_case = true → LBEvalD R fl lenv discr .box →
      indIsPropAndPars lenv p.indType = some (true, p.paramCount) →
      LBEvalD R fl lenv (.proj p discr) .box
  | construct : fl.with_constructor_as_block = false →
      lookupCtor lenv ind c = some (mdecl, idecl, cdecl) →
      LBEvalD R fl lenv f (mkApps (.construct ind c []) args) →
      args.length < mdecl.npars + cdecl.nargs → LBEvalD R fl lenv a a' →
      LBEvalD R fl lenv (.app f a) (.app (mkApps (.construct ind c []) args) a')
  | appCong : LBEvalD R fl lenv f f' →
      (isLambdaT f' || (if fl.with_guarded_fix then isFixApp f' else isFixT f') || isBoxT f' ||
        isConstructApp f' || isPrimApp f' || isRAxApp R lenv f') = false →
      LBEvalD R fl lenv a a' → LBEvalD R fl lenv (.app f a) (.app f' a')
  | prim : LBEvalD R fl lenv (.prim p) (.prim p)
  | atom : lbAtom fl lenv t = true → LBEvalD R fl lenv t t
  | axConst : lookupConst lenv c = some ⟨none⟩ → R c = some (ar, g) → 0 < ar →
      LBEvalD R fl lenv (.const c) (.const c)
  | axPartial : LBEvalD R fl lenv f (mkApps (.const c) vs) → lookupConst lenv c = some ⟨none⟩ →
      R c = some (ar, g) → vs.length + 1 < ar → LBEvalD R fl lenv a v →
      LBEvalD R fl lenv (.app f a) (mkApps (.const c) (vs ++ [v]))
  | axFull : LBEvalD R fl lenv f (mkApps (.const c) vs) → lookupConst lenv c = some ⟨none⟩ →
      R c = some (ar, g) → vs.length + 1 = ar → LBEvalD R fl lenv a v → g (vs ++ [v]) = some r →
      LBEvalD R fl lenv (.app f a) r

variable {R : Realizer} {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- `LBEvalD R` is included in `LBEvalP R`. -/
theorem LBEvalD.toP {t v : LBTerm} (h : LBEvalD R fl lenv t v) : LBEvalP R fl lenv t v := by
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

/-! ## Determinism -/

open EraseProof.Test.LBEval (mkApps_inj mkApps_fix_inj mkApps_construct_inj)

theorem mkApps_const_inj {c c' : Kername} {vs vs' : List LBTerm}
    (h : mkApps (.const c) vs = mkApps (.const c') vs') : c = c' ∧ vs = vs' := by
  obtain ⟨h1, h2⟩ := mkApps_inj rfl rfl rfl rfl h
  cases h1
  exact ⟨rfl, h2⟩

theorem isRAxApp_mkApps {c : Kername} {vs : List LBTerm} (hc : lookupConst lenv c = some ⟨none⟩)
    {ar : Nat} {g : List LBTerm → Option LBTerm} (hR : R c = some (ar, g)) :
    isRAxApp R lenv (mkApps (.const c) vs) = true := by
  simp [isRAxApp, headOf_mkApps, headOf, hc, hR]

/-- `LBEvalD R` is deterministic. -/
theorem LBEvalD.deterministic {t v₁ v₂ : LBTerm} (h₁ : LBEvalD R fl lenv t v₁)
    (h₂ : LBEvalD R fl lenv t v₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | box _ _ ihf _ =>
    cases h₂ with
    | box => rfl
    | beta hf _ _ | fix _ hf _ _ _ | fixValue _ hf _ _ _ | fix' _ hf _ _ _
    | construct _ _ hf _ _ | axPartial hf _ _ _ _ | axFull hf _ _ _ _ _ =>
      exact absurd (congrArg headOf (ihf hf)) (by simp [headOf_mkApps, headOf])
    | appCong hf hc _ => cases ihf hf; simp [isBoxT] at hc
    | atom h => simp [lbAtom] at h
  | beta _ _ _ ihf iha ihr =>
    cases h₂ with
    | beta hf ha hr => cases ihf hf; cases iha ha; exact ihr hr
    | box hf _ | fix _ hf _ _ _ | fixValue _ hf _ _ _ | fix' _ hf _ _ _
    | construct _ _ hf _ _ | axPartial hf _ _ _ _ | axFull hf _ _ _ _ _ =>
      exact absurd (congrArg headOf (ihf hf)) (by simp [headOf_mkApps, headOf])
    | appCong hf hc _ => cases ihf hf; simp [isLambdaT] at hc
    | atom h => simp [lbAtom] at h
  | zeta _ _ ih1 ih2 =>
    cases h₂ with
    | zeta h1 h2 => cases ih1 h1; exact ih2 h2
    | atom h => simp [lbAtom] at h
  | iota hb _ hc hbr _ _ _ ihd ihr =>
    cases h₂ with
    | iota _ hd hc' hbr' _ _ hr =>
      obtain ⟨-, rfl, rfl⟩ := mkApps_construct_inj (ihd hd)
      rw [hc] at hc'
      cases hc'
      rw [hbr] at hbr'
      cases hbr'
      exact ihr hr
    | iotaSing _ hd _ _ _ =>
      exact absurd (congrArg headOf (ihd hd)) (by simp [headOf_mkApps, headOf])
    | atom h => simp [lbAtom] at h
  | iotaSing _ _ _ hbrs _ ihd ihr =>
    cases h₂ with
    | iota _ hd _ _ _ _ _ =>
      exact absurd (congrArg headOf (ihd hd)) (by simp [headOf_mkApps, headOf])
    | iotaSing _ _ _ hbrs' hr =>
      rw [hbrs] at hbrs'
      cases hbrs'
      exact ihr hr
    | atom h => simp [lbAtom] at h
  | fix hg _ _ hu _ ihf iha ihr =>
    cases h₂ with
    | fix _ hf ha hu' hr =>
      obtain ⟨rfl, rfl, rfl⟩ := mkApps_fix_inj (ihf hf)
      cases iha ha
      rw [hu] at hu'
      cases hu'
      exact ihr hr
    | fixValue _ hf _ hu' hlt =>
      obtain ⟨rfl, rfl, rfl⟩ := mkApps_fix_inj (ihf hf)
      rw [hu] at hu'
      cases hu'
      exact absurd hlt (Nat.lt_irrefl _)
    | fix' hg' _ _ _ _ => rw [hg] at hg'; cases hg'
    | box hf _ | beta hf _ _ | construct _ _ hf _ _ | axPartial hf _ _ _ _
    | axFull hf _ _ _ _ _ =>
      exact absurd (congrArg headOf (ihf hf)) (by simp [headOf_mkApps, headOf])
    | appCong hf hc _ =>
      cases ihf hf
      simp [hg, isFixApp, headOf_mkApps, headOf, isFixT] at hc
    | atom h => simp [lbAtom] at h
  | fixValue hg _ _ hu hlt ihf iha =>
    cases h₂ with
    | fix _ hf _ hu' _ =>
      obtain ⟨rfl, rfl, rfl⟩ := mkApps_fix_inj (ihf hf)
      rw [hu] at hu'
      cases hu'
      exact absurd hlt (Nat.lt_irrefl _)
    | fixValue _ hf ha _ _ => rw [ihf hf, iha ha]
    | fix' hg' _ _ _ _ => rw [hg] at hg'; cases hg'
    | box hf _ | beta hf _ _ | construct _ _ hf _ _ | axPartial hf _ _ _ _
    | axFull hf _ _ _ _ _ =>
      exact absurd (congrArg headOf (ihf hf)) (by simp [headOf_mkApps, headOf])
    | appCong hf hc _ =>
      cases ihf hf
      simp [hg, isFixApp, headOf_mkApps, headOf, isFixT] at hc
    | atom h => simp [lbAtom] at h
  | fix' hg _ hu _ _ ihf iha ihr =>
    cases h₂ with
    | fix' _ hf hu' ha hr =>
      cases ihf hf
      cases iha ha
      rw [hu] at hu'
      cases hu'
      exact ihr hr
    | fix hg' _ _ _ _ | fixValue hg' _ _ _ _ => rw [hg] at hg'; cases hg'
    | box hf _ | beta hf _ _ | construct _ _ hf _ _ | axPartial hf _ _ _ _
    | axFull hf _ _ _ _ _ =>
      exact absurd (congrArg headOf (ihf hf)) (by simp [headOf_mkApps, headOf])
    | appCong hf hc _ =>
      cases ihf hf
      simp [hg, isFixT] at hc
    | atom h => simp [lbAtom] at h
  | delta hc hb _ ihr =>
    cases h₂ with
    | delta hc' hb' hr =>
      rw [hc] at hc'
      cases hc'
      rw [hb] at hb'
      cases hb'
      exact ihr hr
    | atom h => simp [lbAtom] at h
    | axConst hc' _ _ =>
      rw [hc] at hc'
      cases hc'
      cases hb
  | proj hb _ _ _ hget _ ihd ihr =>
    cases h₂ with
    | proj _ hd _ _ hget' hr =>
      obtain ⟨-, -, rfl⟩ := mkApps_construct_inj (ihd hd)
      rw [hget] at hget'
      cases hget'
      exact ihr hr
    | projProp _ hd _ =>
      exact absurd (congrArg headOf (ihd hd)) (by simp [headOf_mkApps, headOf])
    | atom h => simp [lbAtom] at h
  | projProp _ _ _ ihd =>
    cases h₂ with
    | proj _ hd _ _ _ _ =>
      exact absurd (congrArg headOf (ihd hd)) (by simp [headOf_mkApps, headOf])
    | projProp => rfl
    | atom h => simp [lbAtom] at h
  | construct _ _ _ _ _ ihf iha =>
    cases h₂ with
    | construct _ _ hf _ ha => rw [ihf hf, iha ha]
    | box hf _ | beta hf _ _ | fix _ hf _ _ _ | fixValue _ hf _ _ _ | fix' _ hf _ _ _
    | axPartial hf _ _ _ _ | axFull hf _ _ _ _ _ =>
      exact absurd (congrArg headOf (ihf hf)) (by simp [headOf_mkApps, headOf])
    | appCong hf hc _ =>
      cases ihf hf
      simp [isConstructApp, headOf_mkApps, headOf] at hc
    | atom h => simp [lbAtom] at h
  | appCong _ hc _ ihf iha =>
    cases h₂ with
    | appCong hf _ ha => rw [ihf hf, iha ha]
    | box hf _ => cases ihf hf; simp [isBoxT] at hc
    | beta hf _ _ => cases ihf hf; simp [isLambdaT] at hc
    | fix hg hf _ _ _ | fixValue hg hf _ _ _ =>
      cases ihf hf
      simp [hg, isFixApp, headOf_mkApps, headOf, isFixT] at hc
    | fix' hg hf _ _ _ =>
      cases ihf hf
      simp [hg, isFixT] at hc
    | construct _ _ hf _ _ =>
      cases ihf hf
      simp [isConstructApp, headOf_mkApps, headOf] at hc
    | axPartial hf hl hR _ _ | axFull hf hl hR _ _ _ =>
      cases ihf hf
      simp [isRAxApp_mkApps hl hR] at hc
    | atom h => simp [lbAtom] at h
  | prim =>
    cases h₂ with
    | prim => rfl
    | atom h => simp [lbAtom] at h
  | atom h =>
    cases h₂ with
    | atom => rfl
    | _ => simp [lbAtom] at h
  | axConst hc _ _ =>
    cases h₂ with
    | axConst => rfl
    | delta hc' hb' _ =>
      rw [hc] at hc'
      cases hc'
      cases hb'
    | atom h => simp [lbAtom] at h
  | axPartial _ hl hR hlt _ ihf iha =>
    cases h₂ with
    | axPartial hf _ hR' _ ha =>
      obtain ⟨rfl, rfl⟩ := mkApps_const_inj (ihf hf)
      rw [iha ha]
    | axFull hf _ hR' heq _ _ =>
      obtain ⟨rfl, rfl⟩ := mkApps_const_inj (ihf hf)
      rw [hR] at hR'
      cases hR'
      omega
    | box hf _ | beta hf _ _ | fix _ hf _ _ _ | fixValue _ hf _ _ _ | fix' _ hf _ _ _
    | construct _ _ hf _ _ =>
      exact absurd (congrArg headOf (ihf hf)) (by simp [headOf_mkApps, headOf])
    | appCong hf hc _ =>
      cases ihf hf
      simp [isRAxApp_mkApps hl hR] at hc
    | atom h => simp [lbAtom] at h
  | axFull _ hl hR heq _ hg ihf iha =>
    cases h₂ with
    | axFull hf _ hR' _ ha hg' =>
      obtain ⟨rfl, rfl⟩ := mkApps_const_inj (ihf hf)
      cases iha ha
      rw [hR] at hR'
      cases hR'
      rw [hg] at hg'
      cases hg'
      rfl
    | axPartial hf _ hR' hlt _ =>
      obtain ⟨rfl, rfl⟩ := mkApps_const_inj (ihf hf)
      rw [hR] at hR'
      cases hR'
      omega
    | box hf _ | beta hf _ _ | fix _ hf _ _ _ | fixValue _ hf _ _ _ | fix' _ hf _ _ _
    | construct _ _ hf _ _ =>
      exact absurd (congrArg headOf (ihf hf)) (by simp [headOf_mkApps, headOf])
    | appCong hf hc _ =>
      cases ihf hf
      simp [isRAxApp_mkApps hl hR] at hc
    | atom h => simp [lbAtom] at h

/-! ## Without realised axioms -/

/-- With no realised axiom and without constructor blocks, `LBEvalD` is `LBEval`. -/
theorem LBEvalD.iff_LBEval (hb : fl.with_constructor_as_block = false) {t v : LBTerm} :
    LBEvalD (fun _ => none) fl lenv t v ↔ LBEval fl lenv t v := by
  constructor
  · intro h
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
    | axConst _ b _ => cases b
    | axPartial _ _ c _ _ _ _ => cases c
    | axFull _ _ c _ _ _ _ _ => cases c
  · intro h
    induction h using LBEval.ind with
    | box _ _ ih1 ih2 => exact .box ih1 ih2
    | beta _ _ _ ih1 ih2 ih3 => exact .beta ih1 ih2 ih3
    | zeta _ _ ih1 ih2 => exact .zeta ih1 ih2
    | iota a _ c d e f _ ih1 ih2 => exact .iota a ih1 c d e f ih2
    | iotaBlock a => rw [hb] at a; cases a
    | iotaSing a _ c d _ ih1 ih2 => exact .iotaSing a ih1 c d ih2
    | fix a _ _ d _ ih1 ih2 ih3 => exact .fix a ih1 ih2 d ih3
    | fixValue a _ _ d e ih1 ih2 => exact .fixValue a ih1 ih2 d e
    | fix' a _ c _ _ ih1 ih2 ih3 => exact .fix' a ih1 c ih2 ih3
    | delta a b _ ih => exact .delta a b ih
    | proj a _ c d e _ ih1 ih2 => exact .proj a ih1 c d e ih2
    | projBlock a => rw [hb] at a; cases a
    | projProp a _ c ih => exact .projProp a ih c
    | construct a b _ d _ ih1 ih2 => exact .construct a b ih1 d ih2
    | constructBlock a => rw [hb] at a; cases a
    | appCong _ b _ ih1 ih2 =>
      refine .appCong ih1 ?_ ih2
      have hr : ∀ t, isRAxApp (fun _ => none) lenv t = false := by
        intro t
        unfold isRAxApp
        split <;> simp
      simp only [hr, Bool.or_false]
      exact b
    | prim => exact .prim
    | atom a => exact .atom a

/-! ## Values -/

/-- `enc n` evaluates to itself, and only to itself. -/
theorem enc_evalD (n : Nat) : LBEvalD R fl lenv (enc n) (enc n) := by
  unfold enc
  split
  · exact .prim
  · exact .atom (by simp [limbVal, lbAtom])

theorem enc_evalD_inv {n : Nat} {w : LBTerm} (h : LBEvalD R fl lenv (enc n) w) : w = enc n :=
  enc_eval_inv h.toP

end AsmNat
