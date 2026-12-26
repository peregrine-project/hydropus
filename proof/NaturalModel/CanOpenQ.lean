import NaturalModel.CanQuot

open Metalean.OldSet

/-!
# The quotient operations satisfy the gluing judgement

For a quotient head whose atoms are `CanQuotAtoms`, the closure conditions of `COpen` for
`Quot.mk`, `Quot.lift` and `Quot.ind` hold (`cr_quotMk`, `cr_quotLift`, `cr_quotInd`). `Quot.lift`:
the major premise is `≡ Quot.mk a₀` with `a₀` realising a representative (the relation of the
quotient code), its denotation is the class of that representative, and `quotIota` and the
relation of `f` give the result. `Quot.ind`: the result is a proof; the minor premise applied to the
representative realises it, and proof irrelevance gives the term.
-/

namespace NaturalModel.Can

open Metalean ZFSet NaturalModel.SetModel NaturalModel.Asm NaturalModel.ZSem

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

variable {ζ : Sigs} {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}}

section Sound

variable (hrule : ZRules (canZ.{u} E) E ε ![]) (hE : EnvWF E)
include hrule hE

omit hrule hE in
/-- The denotation of a type of a derivation's sort is a saturated code (from the gluing
judgement at that sort). -/
theorem vc_of_cj {n : Nat} {Γ : Ctx ζ 0 0 n} {A : Expr ζ 0 n} {l : Level 0}
    (h : CJ E ε Γ A (.sort l)) {γ σ} (hγ : ZCtx (canZ E) ε ![] γ Γ) (hσ : E[.nil] ⊢ σ ⊣ Γ)
    (hC : CtxC E ε Γ γ σ) : cden E ε γ A ∈ VC E (l.eval ![]) := by
  have r := h γ σ hγ hσ hC
  change RelC (csort E _) _ _ at r
  rw [csort, relC_mkCodeC] at r
  exact r.1

/-- **`Quot.mk`.** -/
theorem cr_quotMk {η : Head ζ .quot} {eqHead : Head ζ (.inductive Eq.sig)}
    (Q : CanQuotAtoms E ε η eqHead η) {n : Nat} {Γ : Ctx ζ 0 0 n} {l : Level 0}
    {α₁ α₂ r₁ r₂ a₁ a₂ : Expr ζ 0 n}
    (dα : E[Γ] ⊢ α₁ ≡ α₂ : .sort l) (dr : E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁)
    (da : E[Γ] ⊢ a₁ ≡ a₂ : α₁) (iα : CJ E ε Γ α₁ (.sort l)) (ia : CJ E ε Γ a₁ α₁) :
    CJ E ε Γ (.quotMk η l α₁ r₁ a₁) (.quot η l α₁ r₁) ∧
      CJ E ε Γ (.quotMk η l α₂ r₂ a₂) (.quot η l α₁ r₁) := by
  have D := Defeq.quotMkDF (η := η) dα dr da
  have left : CJ E ε Γ (.quotMk η l α₁ r₁ a₁) (.quot η l α₁ r₁) := by
    intro γ σ hγ hσ hC
    have hVA := vc_of_cj iα hγ hσ hC
    have ra := ia γ σ hγ hσ hC
    have hx := mem_of_relC E hVA ra
    have Ds := Defeq.substitution hσ D
    obtain ⟨u, hu⟩ := Ds.regular
    change RelC (ε (.quot η l _ _)) (ε (.quotMk η l _ _ _)) _
    rw [Q.quot, Q.quotMk, qcodeC, relC_mkCodeC]
    exact ⟨quotientMk_mem hx, Ds.left, l, α₁.subst σ, r₁.subst σ, a₁.subst σ, _, hx, ra, rfl,
      TypeEq.ofDefEq hu, Ds.left⟩
  exact ⟨left, cr_expand hrule hE D.symm left⟩

/-- **`Quot.lift`.** -/
theorem cr_quotLift {η : Head ζ .quot} (Q : CanQuotAtoms E ε η (E.get η).eqHead η) {n : Nat}
    {Γ : Ctx ζ 0 0 n} {l₁ l₂ : Level 0} {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ : Expr ζ 0 n}
    (dα : E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁) (dr : E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁)
    (dβ : E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂) (df : E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk)
    (dh : E[Γ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁)
    (da : E[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁)
    (iα : CJ E ε Γ α₁ (.sort l₁)) (iβ : CJ E ε Γ β₁ (.sort l₂))
    (if_ : CJ E ε Γ f₁ (.forallE α₁ β₁.wk)) (ia : CJ E ε Γ a₁ (.quot η l₁ α₁ r₁)) :
    CJ E ε Γ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁) β₁ ∧
      CJ E ε Γ (.quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂) β₁ := by
  have D := Defeq.quotLiftDF dα dr dβ df dh da
  have left : CJ E ε Γ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁) β₁ := by
    intro γ σ hγ hσ hC
    have hVA := vc_of_cj iα hγ hσ hC
    have hVB := vc_of_cj iβ hγ hσ hC
    have ra := ia γ σ hγ hσ hC
    change RelC (ε (.quot η l₁ _ _)) _ _ at ra
    rw [Q.quot, qcodeC, relC_mkCodeC] at ra
    obtain ⟨-, -, l₀, α₀, r₀, a₀, x, hx, hxa, hqx, hT, htm⟩ := ra
    simp only [Expr.subst] at hT
    obtain ⟨hl, hαD, hr⟩ := TypeEq.quot_inj hE ctxWF_nil hT
    have hα := TypeEq.ofDefEq hαD
    subst hl
    have rf := if_ γ σ hγ hσ hC
    change RelC (cpi E _ _) _ _ at rf
    rw [cpi, relC_mkCodeC] at rf
    obtain ⟨-, -, A₀, B₀, k₁, k₂, hA₀, hB₀, hTf, hrel⟩ := rf
    simp only [Expr.subst] at hTf
    obtain ⟨hAA, hBB, -⟩ := TypeEq.forallE_inj hE ctxWF_nil hTf
    obtain ⟨hty0, hcl0⟩ := (sat_of_mem_VC E hVA) _ _ _ hxa
    have r1 := hrel x hx a₀ (hcl0 A₀ a₀ (hα.symm.trans hAA) hty0)
    have e1 : cden E ε (Fin.snoc γ x) β₁.wk = cden E ε γ β₁ := zden_wk _ _ _
    change RelC (cden E ε (Fin.snoc γ x) β₁.wk) _ (B₀.inst a₀, .app (f₁.subst σ) a₀) at r1
    rw [e1] at r1
    -- the denotation
    have hfm : cden E ε γ f₁ ∈ (canZ E).car (cden E ε γ (.forallE α₁ β₁.wk)) :=
      cmem hrule hE df.left γ hγ
    have hfp : cden E ε γ f₁ ∈ Aczel.pi (fst (cden E ε γ α₁)) fun _ => fst (cden E ε γ β₁) := by
      have := hfm; rwa [car_forallE_wkC] at this
    have hsem : cden E ε γ (.quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁) =
        Aczel.app (cden E ε γ f₁) x := by
      change ε (.quotLift η l₁ l₂ _ _ _ _ _ _) = _
      rw [Q.quotLift]
      change quotientLiftResult _ _ _ (cden E ε γ a₁) = _
      rw [hqx, qmk]
      exact liftResult_mk (fst_mem_of_mem_VC E hVA) (fst_mem_of_mem_VC E hVB)
        (arrow_of_forallE_wkC hfm)
        (compat_respectsC (Q.eqSep l₂) hfp (cmem hrule hE dh.left γ hγ)) hx
    rw [hsem]
    -- the term
    have hα₁s : E[.nil] ⊢ α₁.subst σ : .sort l₁ := Defeq.substitution hσ dα.left
    have hαα₀ : E[.nil] ⊢ α₁.subst σ ≡ α₀ : .sort l₁ := hαD
    have ha₀ : E[.nil] ⊢ a₀ : α₁.subst σ := TypeEq.conv hα.symm hty0
    have hmk : E[.nil] ⊢ a₁.subst σ ≡ .quotMk η l₁ (α₁.subst σ) (r₁.subst σ) a₀ :
        .quot η l₁ (α₁.subst σ) (r₁.subst σ) :=
      htm.trans (Defeq.quotMkDF hαα₀ hr ha₀).symm
    have hr' : E[.nil] ⊢ r₁.subst σ : Quot.relType (α₁.subst σ) := by
      simpa using Defeq.substitution hσ dr.left
    have hβ' : E[.nil] ⊢ β₁.subst σ : .sort l₂ := Defeq.substitution hσ dβ.left
    have hf' : E[.nil] ⊢ f₁.subst σ : .forallE (α₁.subst σ) (β₁.subst σ).wk := by
      simpa using Defeq.substitution hσ df.left
    have hh' : E[.nil] ⊢ h₁.subst σ :
        Quot.compatType (E.get η).eqHead l₂ (α₁.subst σ) (r₁.subst σ) (β₁.subst σ) (f₁.subst σ) := by
      simpa [Quot.compatType, Quot.eqApp, Expr.appList, Fin.fun_vecCons, Fin.fun_vecEmpty,
        Fin.const_fin_one] using
        Defeq.substitution hσ dh.left
    have D1 := Defeq.quotLiftDF hα₁s hr' hβ' hf' hh' hmk
    have hBt0 := TypeEq.substitution (SubstWF.inst ctxWF_nil ha₀) hBB
    change E[.nil] ⊢ ((β₁.wk).subst σ.lift).inst a₀ ≡ B₀.inst a₀ typ at hBt0
    rw [Expr.wk_subst_lift, Expr.inst_wk] at hBt0
    have happ : E[.nil] ⊢ .app (f₁.subst σ) a₀ : β₁.subst σ :=
      TypeEq.conv hBt0.symm ((sat_of_mem_VC E hVB) _ _ _ r1).1
    have D2 := Defeq.quotIota hα₁s hr' hβ' hf' hh' ha₀ D1.right happ
    obtain ⟨-, hcl1⟩ := (sat_of_mem_VC E hVB) _ _ _ r1
    exact hcl1 _ _ hBt0.symm (TypeEq.conv hBt0 (D1.trans D2).symm)
  exact ⟨left, cr_expand hrule hE D.symm left⟩

/-- **`Quot.ind`.** -/
theorem cr_quotInd {η : Head ζ .quot} {eqHead : Head ζ (.inductive Eq.sig)}
    (Q : CanQuotAtoms E ε η eqHead η) {n : Nat}
    {Γ : Ctx ζ 0 0 n} {l : Level 0} {α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ : Expr ζ 0 n}
    (dα : E[Γ] ⊢ α₁ ≡ α₂ : .sort l) (dr : E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁)
    (dβ : E[Γ] ⊢ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁)
    (df : E[Γ] ⊢ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁)
    (da : E[Γ] ⊢ a₁ ≡ a₂ : .quot η l α₁ r₁) (dres : E[Γ] ⊢ .app β₁ a₁ ≡ .app β₂ a₂ : .prop)
    (iα : CJ E ε Γ α₁ (.sort l)) (if_ : CJ E ε Γ f₁ (Quot.minorType η l α₁ r₁ β₁))
    (ia : CJ E ε Γ a₁ (.quot η l α₁ r₁)) :
    CJ E ε Γ (.quotInd η l α₁ r₁ β₁ f₁ a₁) (.app β₁ a₁) ∧
      CJ E ε Γ (.quotInd η l α₂ r₂ β₂ f₂ a₂) (.app β₁ a₁) := by
  have D := Defeq.quotIndDF dα dr dβ df da dres
  have left : CJ E ε Γ (.quotInd η l α₁ r₁ β₁ f₁ a₁) (.app β₁ a₁) := by
    intro γ σ hγ hσ hC
    have hVA := vc_of_cj iα hγ hσ hC
    have hVP := den_mem_VC hrule hE dres.left hγ
    have ra := ia γ σ hγ hσ hC
    change RelC (ε (.quot η l _ _)) _ _ at ra
    rw [Q.quot, qcodeC, relC_mkCodeC] at ra
    obtain ⟨-, -, l₀, α₀, r₀, a₀, x, hx, hxa, hqx, hT, htm⟩ := ra
    simp only [Expr.subst] at hT
    obtain ⟨hl, hαD, hr⟩ := TypeEq.quot_inj hE ctxWF_nil hT
    have hα := TypeEq.ofDefEq hαD
    subst hl
    have rf := if_ γ σ hγ hσ hC
    change RelC (cpi E _ _) _ _ at rf
    rw [cpi, relC_mkCodeC] at rf
    obtain ⟨-, -, A₀, B₀, k₁, k₂, hA₀, hB₀, hTf, hrel⟩ := rf
    simp only [Quot.minorType, Expr.subst] at hTf
    obtain ⟨hAA, hBB, -⟩ := TypeEq.forallE_inj hE ctxWF_nil hTf
    obtain ⟨hty0, hcl0⟩ := (sat_of_mem_VC E hVA) _ _ _ hxa
    have r1 := hrel x hx a₀ (hcl0 A₀ a₀ (hα.symm.trans hAA) hty0)
    have e1 : zden (canZ E) ε ![] (Fin.snoc γ x)
        (.app β₁.wk (Quot.minorQuotMk η l α₁ r₁)) = cden E ε γ (.app β₁ a₁) := by
      change Aczel.app (zden (canZ E) ε ![] (Fin.snoc γ x) β₁.wk)
        (ε (.quotMk η l (zden (canZ E) ε ![] (Fin.snoc γ x) α₁.wk)
          (zden (canZ E) ε ![] (Fin.snoc γ x) r₁.wk) ((Fin.snoc γ x : Fin (n + 1) → ZFSet.{u}) (Fin.last n)))) =
        Aczel.app (cden E ε γ β₁) (cden E ε γ a₁)
      rw [zden_wk, zden_wk, zden_wk, Fin.snoc_last, Q.quotMk, hqx]
    change RelC (zden (canZ E) ε ![] (Fin.snoc γ x)
      (.app β₁.wk (Quot.minorQuotMk η l α₁ r₁))) _ (B₀.inst a₀, .app (f₁.subst σ) a₀) at r1
    rw [e1] at r1
    -- the denotation is a proof
    have hsem : cden E ε γ (.quotInd η l α₁ r₁ β₁ f₁ a₁) = Aczel.app (cden E ε γ f₁) x := by
      have h1 : cden E ε γ (.quotInd η l α₁ r₁ β₁ f₁ a₁) ∈ fst (cden E ε γ (.app β₁ a₁)) :=
        cmem hrule hE D.left γ hγ
      exact eq_of_mem_truth (fst_mem_of_mem_VC E hVP) h1 (mem_of_relC E hVP r1)
    rw [hsem]
    -- the term
    have hα₁s : E[.nil] ⊢ α₁.subst σ : .sort l := Defeq.substitution hσ dα.left
    have hαα₀ : E[.nil] ⊢ α₁.subst σ ≡ α₀ : .sort l := hαD
    have ha₀ : E[.nil] ⊢ a₀ : α₁.subst σ := TypeEq.conv hα.symm hty0
    have hmk : E[.nil] ⊢ a₁.subst σ ≡ .quotMk η l (α₁.subst σ) (r₁.subst σ) a₀ :
        .quot η l (α₁.subst σ) (r₁.subst σ) :=
      htm.trans (Defeq.quotMkDF hαα₀ hr ha₀).symm
    have hr' : E[.nil] ⊢ r₁.subst σ : Quot.relType (α₁.subst σ) := by
      simpa using Defeq.substitution hσ dr.left
    have hq : E[.nil] ⊢ Expr.quot η l (α₁.subst σ) (r₁.subst σ) : .sort (.max .one l) :=
      Defeq.quotDF hα₁s hr'
    have hβ' : E[.nil] ⊢ β₁.subst σ : .forallE (.quot η l (α₁.subst σ) (r₁.subst σ)) .prop := by
      simpa using Defeq.substitution hσ dβ.left
    have hcong : E[.nil] ⊢ .app (β₁.subst σ) (.quotMk η l (α₁.subst σ) (r₁.subst σ) a₀) ≡
        .app (β₁.subst σ) (a₁.subst σ) : .prop :=
      Defeq.appDF hq .sortDF hβ' hmk.symm .sortDF
    have hBt0 := TypeEq.substitution (SubstWF.inst ctxWF_nil ha₀) hBB
    change E[.nil] ⊢ (Expr.subst σ.lift (.app β₁.wk (Quot.minorQuotMk η l α₁ r₁))).inst a₀ ≡
      B₀.inst a₀ typ at hBt0
    rw [Expr.inst_subst_lift] at hBt0
    simp only [Quot.minorQuotMk, Expr.subst, Expr.wk_subst_extend, Subst.extend_last] at hBt0
    have hBt : E[.nil] ⊢ B₀.inst a₀ ≡ (Expr.app β₁ a₁).subst σ typ :=
      hBt0.symm.trans (TypeEq.ofDefEq hcong)
    obtain ⟨hty1, hcl1⟩ := (sat_of_mem_VC E hVP) _ _ _ r1
    have hDs := Defeq.substitution hσ D
    have hP : E[.nil] ⊢ (Expr.app β₁ a₁).subst σ : .prop := Defeq.substitution hσ dres.left
    exact hcl1 _ _ hBt (TypeEq.conv hBt.symm
      (Defeq.proofIrrel hP (TypeEq.conv hBt hty1) hDs.left))
  exact ⟨left, cr_expand hrule hE D.symm left⟩

end Sound

end NaturalModel.Can
