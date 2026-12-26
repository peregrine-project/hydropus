import NaturalModel.ZSem

open Metalean.OldSet

/-!
# The set model as a ZF-presented model

`setZ`: carriers are the sets themselves, `Sort ℓ` is `S_ ℓ`, `∀` is Aczel's `pi`. Its raw
interpretation is Metalean's (`zden_setZ`), its judgement is Metalean's (`zdefeq_setZ`), and
Metalean's hypotheses on the environment give `ZRules setZ` (`zrules_setZ`), so that
`zsoundness` at `setZ` is Metalean's `soundness` (`zsoundness_setZ`).
-/

namespace NaturalModel.ZSem

open Metalean ZFSet

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- Metalean's set model. -/
noncomputable def setZ : ZModel.{u} where
  car A := A
  sort := sort
  pi := Aczel.pi
  sort_mem l := sort_mem_succ l
  pi_congr _ _ _ h := Aczel.pi_congr h
  car_pi _ _ _ _ _ _ := rfl
  pi_mem _ _ _ _ ha hb := pi_mem_sort_imax ha fun x hx => hb x hx
  prop_irrel _ hp _ ha _ hb := eq_of_mem_truth hp ha hb

variable {ζ : Sigs} {ℓ : Nat} {ε : Atom ζ ℓ → ZFSet.{u}} {ν : Param ℓ → Nat}

theorem zden_setZ {n : Nat} (γ : Fin n → ZFSet.{u}) (e : Expr ζ ℓ n) :
    zden setZ ε ν γ e = Expr.denote ε ν γ e := by
  induction e <;> simp! [*] <;> rfl

theorem zdefeq_setZ {n : Nat} (γ : Fin n → ZFSet.{u}) (e₁ e₂ t : Expr ζ ℓ n) :
    ZDefeq setZ ε ν γ e₁ e₂ t = SemDefeq ε ν γ e₁ e₂ t := by
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rwa [zden_setZ, zden_setZ] at h1, by rwa [zden_setZ, zden_setZ] at h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rwa [zden_setZ, zden_setZ], by
      show zden setZ ε ν γ e₁ ∈ zden setZ ε ν γ t
      rwa [zden_setZ, zden_setZ]⟩

theorem zctx_setZ {n : Nat} (γ : Fin n → ZFSet.{u}) (Γ : Ctx ζ ℓ 0 n) :
    ZCtx setZ ε ν γ Γ ↔ SemCtx ε ν γ Γ := by
  unfold ZCtx SemCtx
  exact forall_congr' fun v => by rw [zden_setZ]; rfl

/-- Metalean's hypotheses on the environment give the rules of `setZ`. -/
theorem zrules_setZ {E : Env ζ} (hdecl : SemDecls E ε ν) (hrule : SemDeclRules E ε ν) :
    ZRules setZ E ε ν where
  decls η ls := by
    show _ ∈ zden setZ ε ν ![] _
    rw [zden_setZ]
    exact hdecl η ls
  inductiveRules hE := fun η ls => by
    have h := hrule.inductiveRules hE η ls
    constructor <;> simp only [zdefeq_setZ]
    · exact h.ind
    · exact h.ctor
    · exact h.recr
    · exact h.iota
    · exact h.etaStruct
  quotientRules hE := fun η => by
    have h := hrule.quotientRules hE η
    constructor <;> simp only [zdefeq_setZ]
    · exact h.quot
    · exact h.quotMk
    · exact h.quotLift
    · exact h.quotInd
    · exact h.quotIota
  delta hE := by
    simp only [zdefeq_setZ]
    exact hrule.delta hE

/-- At the set model the scheme is Metalean's soundness theorem. -/
theorem zsoundness_setZ {E : Env ζ} (hdecl : SemDecls E ε ν) (hrule : SemDeclRules E ε ν)
    (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) (γ : Fin n → ZFSet.{u}) (hγ : SemCtx ε ν γ Γ) :
    SemDefeq ε ν γ e₁ e₂ t := by
  rw [← zdefeq_setZ]
  exact zsoundness setZ (zrules_setZ hdecl hrule) hE h γ ((zctx_setZ γ Γ).mpr hγ)

end NaturalModel.ZSem
