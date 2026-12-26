import NaturalModel.Struct3.SK.VNRecK

/-!
# Injectivity of `succ` in the model, and the collapse of type equalities

For `Vec`, the target index of `cons k a v` is `succ k`, and the conversion of two typed `cons`
nodes (the right side of the constructor rule) relates their indices only through `succ`.
Metalean has no injectivity of constructors for `≡`; here the model supplies it:

* `ctorVal_succ_inj`: the value of `succ` at a recursive field determines the field (the trees of
  `Nat` are well-founded trees with the field as the child);
* `TypeEq.toDefeq`: a chain of type equalities between types of one context is one definitional
  equality at the sort of the first type (uniqueness of sort levels).
-/

namespace NaturalModel.Struct3.SK.VN

open Metalean Metalean.StructSemantics
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN mZ mS indN_typed mN_typed mZ_typed mS_typed)

universe w

section Inj

variable {M : StructModel.{w}} {S : SmallModelK M} {ζ₀ : Sigs} {E₀ : Env ζ₀}
  {H₀ : HeadSem ζ₀ M}

/-- **`succ` is injective in the model**: two values of `succ` that are defined and equal have
equal fields. -/
theorem ctorVal_succ_inj (us : Fin 0 → ℕ) (pv : Fin 0 → M.Obj) {rv₁ rv₂ : Fin 1 → M.Obj}
    (h₁ : Block.ctorVal E₀ M H₀ nBlock us pv S 0 1 Fin.elim0 rv₁ ≠ none)
    (h₂ : Block.ctorVal E₀ M H₀ nBlock us pv S 0 1 Fin.elim0 rv₂ ≠ none)
    (he : Block.ctorVal E₀ M H₀ nBlock us pv S 0 1 Fin.elim0 rv₁ =
      Block.ctorVal E₀ M H₀ nBlock us pv S 0 1 Fin.elim0 rv₂) :
    rv₁ 0 = rv₂ 0 := by
  unfold Block.ctorVal at h₁ h₂ he
  have hL : (nBlock (ζ := ζ₀)).level.eval us = 0 + 1 := rfl
  rw [hL] at h₁ h₂ he
  dsimp only at h₁ h₂ he
  by_cases hs : ∀ x, S.Small 0 (Block.Tree E₀ M H₀ nBlock us pv x)
  swap
  · rw [dif_neg hs] at h₁; exact absurd rfl h₁
  rw [dif_pos hs] at h₁ h₂
  rw [dif_pos hs, dif_pos hs] at he
  by_cases hc₁ : Block.FieldsOK E₀ M H₀ nBlock us pv 0 1 Fin.elim0 ∧
      Block.RecOK E₀ M H₀ nBlock us pv S 0 hs 0 1 Fin.elim0 rv₁
  swap
  · rw [dif_neg hc₁] at h₁; exact absurd rfl h₁
  by_cases hc₂ : Block.FieldsOK E₀ M H₀ nBlock us pv 0 1 Fin.elim0 ∧
      Block.RecOK E₀ M H₀ nBlock us pv S 0 hs 0 1 Fin.elim0 rv₂
  swap
  · rw [dif_neg hc₂] at h₂; exact absurd rfl h₂
  rw [dif_pos hc₁, dif_pos hc₂] at he
  have e1 := (S.codeKEquiv _).symm.injective (M.enc_inj _ he)
  have e2 := IW.sup.inj e1
  have hf := eq_of_heq e2.2
  have htv : CtxVal E₀ M H₀ us ((nBlock (ζ := ζ₀)).params ++ ((nBlock (ζ := ζ₀)).ctors 0 1).ordinaryTele ++
      (((nBlock (ζ := ζ₀)).ctors 0 1).recursive 0).tele)
      (Fin.append (Fin.append pv Fin.elim0) (Fin.elim0 : Fin 0 → M.Obj)) := by
    have h := hc₁.1
    show CtxVal E₀ M H₀ us (Block.fieldCtx nBlock 0 1 ++
      (Ctx.nil : Ctx ζ₀ 0 (nSig.nparams + (nSig.ctors 0 1).nfields)
        (nSig.nparams + (nSig.ctors 0 1).nfields + 0)))
      (Fin.append (Fin.append pv Fin.elim0) (Fin.elim0 : Fin 0 → M.Obj))
    rw [Fin.append_elim0]
    exact h
  have e3 := congrFun hf ⟨0, Fin.elim0, htv⟩
  have e4 := (S.codeKEquiv _).injective e3
  have e5 := congrArg (M.enc _) e4
  rw [M.enc_toElt, M.enc_toElt] at e5
  exact e5

end Inj

section TypeEqCollapse

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

/-- **A chain of type equalities is one definitional equality** at the sort of the first type. -/
theorem TypeEq.toDefeq (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {t₁ t₂ : Expr ζ ℓ n} {u : Level ℓ}
    (ht : E[Γ] ⊢ t₁ : .sort u) (h : E[Γ] ⊢ t₁ ≡ t₂ typ) : E[Γ] ⊢ t₁ ≡ t₂ : .sort u := by
  induction h with
  | single h' =>
    obtain ⟨v, h'⟩ := h'
    obtain rfl := level_uniq hE hΓ h'.left ht
    exact h'
  | tail _ h' ih =>
    obtain ⟨v, h'⟩ := h'
    have hm := ih
    obtain rfl := level_uniq hE hΓ h'.left hm.right
    exact hm.trans h'

end TypeEqCollapse

end NaturalModel.Struct3.SK.VN
