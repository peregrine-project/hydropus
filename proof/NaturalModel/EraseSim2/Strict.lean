import NaturalModel.EraseSim2.Case

/-!
# `let` with a computing bound value at a strict occurrence

The erasure `erG` of Metalean terms inlines `let`. The step-indexed relation is indexed by right evaluation steps, so a left
`let` whose bound value computes is related to the inlined right body only if the right
evaluation of the body evaluates the inlined value (otherwise the left may diverge where the right
does not). `StrictAt e b`: `e` occurs in `b` at a position that call-by-value
evaluation of `b` always evaluates (head or argument of an application, bound value of a `let`,
discriminant of a `case` or a projection), never below a binder. `lbevalN_strictAt`: evaluation of
`b` contains an evaluation of `e` of at most the same size. `or_letS`: the `let` rule of the
relation when the right body has the inlined right value at a strict occurrence.
-/

namespace NaturalModel.EraseSim2

open EraseProof NaturalModel.EraseSim NaturalModel.SetModel.Real

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

theorem lbevalN_strictAt {e : LBTerm} :
    ∀ {b : LBTerm}, StrictAt e b → ∀ {w : LBTerm} {n : Nat}, LBEvalN fl lenv b w n →
      ∃ m w₀, m ≤ n ∧ LBEvalN fl lenv e w₀ m := by
  intro b hs
  induction hs with
  | here => intro w n h; exact ⟨n, w, Nat.le_refl _, h⟩
  | appL _ ih =>
    intro w n h
    cases h with
    | box h₁ _ => obtain ⟨m, w₀, hm, h⟩ := ih h₁; exact ⟨m, w₀, by omega, h⟩
    | beta h₁ _ _ => obtain ⟨m, w₀, hm, h⟩ := ih h₁; exact ⟨m, w₀, by omega, h⟩
    | fix _ h₁ _ _ _ => obtain ⟨m, w₀, hm, h⟩ := ih h₁; exact ⟨m, w₀, by omega, h⟩
    | fixValue _ h₁ _ _ _ => obtain ⟨m, w₀, hm, h⟩ := ih h₁; exact ⟨m, w₀, by omega, h⟩
    | fix' _ h₁ _ _ _ => obtain ⟨m, w₀, hm, h⟩ := ih h₁; exact ⟨m, w₀, by omega, h⟩
    | construct _ _ h₁ _ _ => obtain ⟨m, w₀, hm, h⟩ := ih h₁; exact ⟨m, w₀, by omega, h⟩
    | appCong h₁ _ _ => obtain ⟨m, w₀, hm, h⟩ := ih h₁; exact ⟨m, w₀, by omega, h⟩
    | atom h => simp [lbAtom] at h
  | appR _ ih =>
    intro w n h
    cases h with
    | box _ h₂ => obtain ⟨m, w₀, hm, h⟩ := ih h₂; exact ⟨m, w₀, by omega, h⟩
    | beta _ h₂ _ => obtain ⟨m, w₀, hm, h⟩ := ih h₂; exact ⟨m, w₀, by omega, h⟩
    | fix _ _ h₂ _ _ => obtain ⟨m, w₀, hm, h⟩ := ih h₂; exact ⟨m, w₀, by omega, h⟩
    | fixValue _ _ h₂ _ _ => obtain ⟨m, w₀, hm, h⟩ := ih h₂; exact ⟨m, w₀, by omega, h⟩
    | fix' _ _ _ h₂ _ => obtain ⟨m, w₀, hm, h⟩ := ih h₂; exact ⟨m, w₀, by omega, h⟩
    | construct _ _ _ _ h₂ => obtain ⟨m, w₀, hm, h⟩ := ih h₂; exact ⟨m, w₀, by omega, h⟩
    | appCong _ _ h₂ => obtain ⟨m, w₀, hm, h⟩ := ih h₂; exact ⟨m, w₀, by omega, h⟩
    | atom h => simp [lbAtom] at h
  | letV _ ih =>
    intro w n h
    cases h with
    | zeta h₁ _ => obtain ⟨m, w₀, hm, h⟩ := ih h₁; exact ⟨m, w₀, by omega, h⟩
    | atom h => simp [lbAtom] at h
  | caseD _ ih =>
    intro w n h
    cases h with
    | iota _ h₁ _ _ _ _ _ => obtain ⟨m, w₀, hm, h⟩ := ih h₁; exact ⟨m, w₀, by omega, h⟩
    | iotaSing _ h₁ _ _ _ => obtain ⟨m, w₀, hm, h⟩ := ih h₁; exact ⟨m, w₀, by omega, h⟩
    | atom h => simp [lbAtom] at h
  | projD _ ih =>
    intro w n h
    cases h with
    | proj _ h₁ _ _ _ _ => obtain ⟨m, w₀, hm, h⟩ := ih h₁; exact ⟨m, w₀, by omega, h⟩
    | projProp _ h₁ _ => obtain ⟨m, w₀, hm, h⟩ := ih h₁; exact ⟨m, w₀, by omega, h⟩
    | atom h => simp [lbAtom] at h

/-- Strict occurrences are stable under closing substitutions (no binder is crossed). -/
theorem StrictAt.substl {e b : LBTerm} (h : StrictAt e b) :
    ∀ (σ : List LBTerm), StrictAt (substl σ e) (substl σ b) := by
  induction h with
  | here => intro σ; exact .here
  | appL _ ih => intro σ; rw [substl_app]; exact .appL (ih σ)
  | appR _ ih => intro σ; rw [substl_app]; exact .appR (ih σ)
  | letV _ ih => intro σ; rw [substl_letIn]; exact .letV (ih σ)
  | caseD _ ih => intro σ; rw [substl_case]; exact .caseD (ih σ)
  | projD _ ih => intro σ; rw [substl_proj]; exact .projD (ih σ)

/-- **`let` with a computing bound value** whose right instance `e` has a strict occurrence in the
inlined right body `b`: the right evaluation of `b` evaluates `e`, the relation of the bound values
then gives the evaluation of the left bound value, and the body is related under the extended
substitution relation. -/
theorem or_letS (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {S S' : Nat → List LBTerm → List LBTerm → Prop}
    {nl nr : Nat} (hS : SubOK fl lenv S nl nr) {v e c b : LBTerm} {na : BinderName}
    (hcv : closedn nl v = true) (hstrict : StrictAt e b)
    (hext : ∀ {k σl σr va}, S k σl σr → closedn 0 va = true → LBEval fl lenv va va →
      CR fl lenv k va (substl σr e) → S' k (va :: σl) σr)
    (hv : OR fl lenv S v e) (hc : OR fl lenv S' c b) :
    OR fl lenv S (.letIn na v c) b := by
  intro k σl σr hσ i hi w hw
  rw [substl_letIn]
  obtain ⟨m, w₀, hm, h₀⟩ := lbevalN_strictAt (hstrict.substl σr) hw
  obtain ⟨va, hva, -⟩ := hv k σl σr hσ m (by omega) w₀ h₀
  have cl := hS.closedL hσ
  have hvac : closedn 0 va = true :=
    LBEval.closed hcl hfl hva (inst_closed cl (hS.left hσ).1 hcv)
  have hcr : CR fl lenv k va (substl σr e) := by
    intro i' hi' w' hw'
    obtain ⟨v', hv', hr⟩ := hv k σl σr hσ i' hi' w' hw'
    obtain rfl := Test.LBEval.deterministic hv' hva
    exact ⟨_, hva.idem, hr⟩
  obtain ⟨r, hr, hrel⟩ := hc k (va :: σl) σr (hext hσ hvac hva.idem hcr) i hi w hw
  exact ⟨r, .zeta hva (by rw [csubst_substl1 hvac σl c cl]; exact hr), hrel⟩

/-- **A left `let` against a right β-redex** (the shape of the pipeline's `recLets` against the
β-form `mkApps (recHead N k F) ms` of the recursor encoding, `AsmRecrLB.lean`): both sides
evaluate the bound value first; the bodies are related under the extension by the two values. -/
theorem or_letBeta (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {S S' : Nat → List LBTerm → List LBTerm → Prop}
    {nl nr : Nat} (hS : SubOK fl lenv S nl nr) {v e c b : LBTerm} {na na' : BinderName}
    (hcv : closedn nl v = true) (hce : closedn nr e = true)
    (hext : ∀ {k j σl σr va wa}, S k σl σr → j ≤ k → closedn 0 va = true → closedn 0 wa = true →
      LBEval fl lenv va va → LBEval fl lenv wa wa → VRel fl lenv j va wa → S' j (va :: σl) (wa :: σr))
    (hv : OR fl lenv S v e) (hc : OR fl lenv S' c b) :
    OR fl lenv S (.letIn na v c) (.app (.lambda na' b) e) := by
  intro k σl σr hσ i hi w hw
  rw [substl_letIn]
  rw [substl_app, substl_lambda] at hw
  have cl := hS.closedL hσ
  have cr := hS.closedR hσ
  have nlam : ∀ {n₁ : Nat} {w₁ : LBTerm}, LBEvalN fl lenv (.lambda na' (substl1 σr b)) w₁ n₁ →
      w₁ = .lambda na' (substl1 σr b) := fun h => (lbevalN_lambda h).1
  cases hw with
  | beta h₁ h₂ h₃ =>
    obtain ⟨he, rfl⟩ := lbevalN_lambda h₁
    cases he
    obtain ⟨va, hva, hr⟩ := hv k σl σr hσ _ (by omega) _ h₂
    have hvac : closedn 0 va = true :=
      LBEval.closed hcl hfl hva (inst_closed cl (hS.left hσ).1 hcv)
    have hwac : closedn 0 _ = true :=
      LBEval.closed hcl hfl h₂.toEval (inst_closed cr (hS.right hσ).1 hce)
    have hS' := hext hσ (Nat.sub_le k _) hvac hwac hva.idem h₂.toEval.idem hr
    rw [csubst_substl1 hwac σr b cr] at h₃
    obtain ⟨r, hr', hrel⟩ := hc _ (va :: σl) (_ :: σr) hS' _ (by omega) w h₃
    exact ⟨r, .zeta hva (by rw [csubst_substl1 hvac σl c cl]; exact hr'),
      vrel_mono hrel (by omega)⟩
  | box h₁ _ => cases nlam h₁
  | fix _ h₁ _ _ _ => exact absurd (nlam h₁) (mkApps_fix_ne_lam _)
  | fixValue _ h₁ _ _ _ => exact absurd (nlam h₁) (mkApps_fix_ne_lam _)
  | fix' _ h₁ _ _ _ => cases nlam h₁
  | construct _ _ h₁ _ _ =>
    have := congrArg headOf (nlam h₁)
    simp [headOf_mkApps, headOf] at this
  | appCong h₁ hnot _ => rw [nlam h₁] at hnot; simp [isLambdaT] at hnot
  | atom h => simp [lbAtom] at h

section Source

open Lean NaturalModel.Asm

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

/-- The innermost bound variable occurs in a Lean term at a strict position through applications
whose head is not special (so that `TrM` translates them as applications). -/
inductive StrictSrc (B : Binds ζ) : Lean.Expr → Prop
  | bvar0 : StrictSrc B (.bvar 0)
  | appL {f a : Lean.Expr} : ¬ SpecialHead B f → StrictSrc B f → StrictSrc B (.app f a)
  | appR {f a : Lean.Expr} : ¬ SpecialHead B f → StrictSrc B a → StrictSrc B (.app f a)
  | mdata {d : MData} {e : Lean.Expr} : StrictSrc B e → StrictSrc B (.mdata d e)

/-- **Right strictness from the source.** If the `let`-bound local occurs strictly in the source
body, the erasure of every translation of the body (in the context where the local denotes `v`)
has the erasure of `v`, which `erG` inlines, at a strict occurrence. -/
theorem strictAt_of_strictSrc (Ep : ErParams ζ) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {v : Metalean.Expr ζ lps.length n} {e : Lean.Expr}
    (hs : StrictSrc B e) :
    ∀ {t : Metalean.Expr ζ lps.length n}, TrM E B lps Γ ((none, .vlet v) :: Δ) e t →
      StrictAt (erG Ep v) (erG Ep t) := by
  induction hs with
  | bvar0 =>
    intro t h
    have hf := trM_bvar_inv h
    simp only [MLCtx.findB, MLDecl.denote, Option.some.injEq] at hf
    subst hf
    exact .here
  | appL hsp _ ih =>
    intro t h
    obtain ⟨f', a', rfl, hf, -⟩ := trM_app_inv hsp h
    rw [erG_app]
    exact .appL (ih hf)
  | appR hsp _ ih =>
    intro t h
    obtain ⟨f', a', rfl, -, ha⟩ := trM_app_inv hsp h
    rw [erG_app]
    exact .appR (ih ha)
  | mdata _ ih =>
    intro t h
    exact ih (trM_mdata_inv h)

end Source

end NaturalModel.EraseSim2
