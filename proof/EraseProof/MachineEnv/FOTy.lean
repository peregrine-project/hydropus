import EraseProof.MachineEnv.Defeq
import EraseProof.Erasable.Inv
import EraseProof.Oracle.Infer

/-!
# First-order types over `Nat` and `Bool` are not erasable types

`FOTy ηN ηB F`: `F` is `Nat`, `Bool` or a function type from `Nat` to a first-order type, at the Metalean
inductives `ηN`, `ηB`. When neither inductive is at level `0`:

* `FOTy.not_arity`: no type equal to a first-order type is an arity (`TypeEq.sort_ne_ind`,
  `TypeEq.forallE_ne_ind`, `TypeEq.sort_ne_forallE`, `TypeEq.forallE_inj`);
* `FOTy.not_prop`: no first-order type is a proposition (`Defeq.ind_inv`, `TypeEq.sort_inj`, the
  Π-rule's `imax`);
* `not_erasable_of_FO`: a term whose type is equal to a first-order type is not erasable.

`Shape`, `isArity_iff`, `arity_cod`, `prop_of_typeEq`, `prop_cod` repeat the private lemmas of
`EraseProof/Erasable/Inv.lean`.

Counterpart: MetaRocq's `EArities.v` (MetaRocq's `Is_type_or_proof` on inductive types of non-propositional
sorts).
-/

open Lean Erasure EraseProof
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF Ctx Sigs Env)

namespace EraseProof.MachineEnv

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

/-- **First-order types** over the inductives `ηN` (`Nat`) and `ηB` (`Bool`). -/
inductive FOTy (ηN : Head ζ (.inductive Metalean.Nat.sig))
    (ηB : Head ζ (.inductive Metalean.Bool.sig)) : {n : Nat} → Metalean.Expr ζ ℓ n → Prop
  | nat {n : Nat} : FOTy ηN ηB (Metalean.Expr.nat ηN : Metalean.Expr ζ ℓ n)
  | bool {n : Nat} : FOTy ηN ηB (Metalean.Expr.bool ηB : Metalean.Expr ζ ℓ n)
  | arrow {n : Nat} {C : Metalean.Expr ζ ℓ (n + 1)} :
      FOTy ηN ηB C → FOTy ηN ηB (.forallE (Metalean.Expr.nat ηN) C)

/-! ## Arities and propositions (as in `Erasable/Inv.lean`) -/

namespace FO

/-- A sort under Π-binders. -/
inductive Shape : {n : Nat} → Metalean.Expr ζ ℓ n → Prop
  | sort {n : Nat} {u : Metalean.Level ℓ} : Shape (.sort u : Metalean.Expr ζ ℓ n)
  | forallE {n : Nat} {A : Metalean.Expr ζ ℓ n} {B : Metalean.Expr ζ ℓ (n + 1)} :
      Shape B → Shape (.forallE A B)

theorem Shape.pi {a b : Nat} {X : Metalean.Expr ζ ℓ b} (hX : Shape X) :
    ∀ Δ : Metalean.Ctx ζ ℓ a b, Shape (Metalean.Ctx.pi X Δ) := by
  intro Δ
  induction Δ with
  | nil => exact hX
  | snoc Δ A ih => exact ih (.forallE hX)

theorem arity_shape {n : Nat} {Γ : Ctx ζ ℓ 0 n} {T : Metalean.Expr ζ ℓ n}
    (h : IsArity E Γ T) : ∃ X, Shape X ∧ E[Γ] ⊢ T ≡ X typ := by
  obtain ⟨k, Δ, u, h⟩ := h
  exact ⟨_, Shape.pi .sort Δ, h⟩

theorem imax_eq_zero {l₁ l₂ : Metalean.Level ℓ} (h : l₁.imax l₂ = .zero) : l₂ = .zero := by
  apply Metalean.Level.ext
  intro ν
  have := congrArg (Metalean.Level.eval ν) h
  simp only [Metalean.Level.eval_imax, Metalean.Level.eval_zero] at this
  have := Nat.le_imax_right (n := Metalean.Level.eval ν l₁) (m := Metalean.Level.eval ν l₂)
  simp only [Metalean.Level.eval_zero]
  omega

theorem prop_of_typeEq (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {T U : Metalean.Expr ζ ℓ n} (hT : E[Γ] ⊢ T : .prop) (h : E[Γ] ⊢ T ≡ U typ) :
    E[Γ] ⊢ U : .prop := by
  obtain ⟨l, hl⟩ := TypeEq.sort_uniq hE hΓ h
  obtain rfl := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hl.left hT)
  exact hl.right

theorem prop_cod {n : Nat} {Γ : Ctx ζ ℓ 0 n} {A : Metalean.Expr ζ ℓ n}
    {B : Metalean.Expr ζ ℓ (n + 1)} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ .forallE A B : .prop) : E[Γ.snoc A] ⊢ B : .prop := by
  obtain ⟨_, _, -, hB, hs⟩ := Defeq.forallE_ty_inv h
  have := TypeEq.sort_inj hE hΓ hs
  rw [imax_eq_zero this.symm] at hB
  exact hB

end FO

open FO

/-! ## First-order types -/

section
variable {ηN : Head ζ (.inductive Metalean.Nat.sig)} {ηB : Head ζ (.inductive Metalean.Bool.sig)}

theorem snoc_nat_ok {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    E[Γ.snoc (Metalean.Expr.nat ηN)] ⊢ ok :=
  Tele.Forall.snoc hΓ ⟨_, Metalean.Expr.nat_typed⟩

/-- **No type equal to a first-order type is an arity.** -/
theorem FOTy.not_arity (hE : EnvWF E) {n : Nat} {F : Metalean.Expr ζ ℓ n} (hF : FOTy ηN ηB F) :
    ∀ {Γ : Ctx ζ ℓ 0 n} {X : Metalean.Expr ζ ℓ n}, E[Γ] ⊢ ok → Shape X → ¬ E[Γ] ⊢ F ≡ X typ := by
  induction hF with
  | nat =>
    intro Γ X hΓ hX h
    cases hX with
    | sort => exact TypeEq.sort_ne_ind hE hΓ h.symm
    | forallE => exact TypeEq.forallE_ne_ind hE hΓ h.symm
  | bool =>
    intro Γ X hΓ hX h
    cases hX with
    | sort => exact TypeEq.sort_ne_ind hE hΓ h.symm
    | forallE => exact TypeEq.forallE_ne_ind hE hΓ h.symm
  | arrow _ ih =>
    intro Γ X hΓ hX h
    cases hX with
    | sort => exact TypeEq.sort_ne_forallE hE hΓ h.symm
    | forallE hY => exact ih (snoc_nat_ok hΓ) hY (TypeEq.forallE_inj hE hΓ h).2.1

/-- **No first-order type is a proposition**, when `Nat` and `Bool` are not at level `0`. -/
theorem FOTy.not_prop (hE : EnvWF E)
    (hN : (E.get ηN).block.level{(![] : Fin 0 → Metalean.Level ℓ)} ≠ .zero)
    (hB : (E.get ηB).block.level{(![] : Fin 0 → Metalean.Level ℓ)} ≠ .zero)
    {n : Nat} {F : Metalean.Expr ζ ℓ n} (hF : FOTy ηN ηB F) :
    ∀ {Γ : Ctx ζ ℓ 0 n}, E[Γ] ⊢ ok → ¬ E[Γ] ⊢ F : .prop := by
  induction hF with
  | nat =>
    intro Γ hΓ hI
    obtain ⟨_, _, -, -, hs⟩ := Defeq.ind_inv hI
    exact hN (TypeEq.sort_inj hE hΓ hs).symm
  | bool =>
    intro Γ hΓ hI
    obtain ⟨_, _, -, -, hs⟩ := Defeq.ind_inv hI
    exact hB (TypeEq.sort_inj hE hΓ hs).symm
  | arrow _ ih =>
    intro Γ hΓ hI
    exact ih (snoc_nat_ok hΓ) (prop_cod hE hΓ hI)

/-- **A term whose type is equal to a first-order type is not erasable.** -/
theorem not_erasable_of_FO (hE : EnvWF E)
    (hN : (E.get ηN).block.level{(![] : Fin 0 → Metalean.Level ℓ)} ≠ .zero)
    (hB : (E.get ηB).block.level{(![] : Fin 0 → Metalean.Level ℓ)} ≠ .zero)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {t T F : Metalean.Expr ζ ℓ n}
    (ht : E[Γ] ⊢ t : T) (hTF : E[Γ] ⊢ T ≡ F typ) (hF : FOTy ηN ηB F) : ¬ IsErasable E Γ t := by
  rintro ⟨T', ht', hT'⟩
  have hT'F : E[Γ] ⊢ T' ≡ F typ := (Defeq.uniqTy hE hΓ ht' ht).trans hTF
  rcases hT' with hT' | hT'
  · obtain ⟨X, hX, hTX⟩ := arity_shape hT'
    exact hF.not_arity hE hΓ hX (hT'F.symm.trans hTX)
  · exact hF.not_prop hE hN hB hΓ (prop_of_typeEq hE hΓ hT' hT'F)

/-- First-order types are closed under substitution. -/
theorem FOTy.subst {m : Nat} {F : Metalean.Expr ζ ℓ m} (hF : FOTy ηN ηB F) :
    ∀ {n : Nat} (σ : Metalean.Subst ζ ℓ m n), FOTy ηN ηB (F.subst σ) := by
  induction hF with
  | nat => intro n σ; simpa [Fin.fun_vecEmpty] using (FOTy.nat (ηB := ηB) (ηN := ηN) (n := n))
  | bool => intro n σ; simpa [Fin.fun_vecEmpty] using (FOTy.bool (ηB := ηB) (ηN := ηN) (n := n))
  | arrow _ ih =>
    intro n σ
    simpa [Fin.fun_vecEmpty] using FOTy.arrow (ih _)

/-- First-order types are closed under instantiation. -/
theorem FOTy.inst {n : Nat} {F : Metalean.Expr ζ ℓ (n + 1)} (hF : FOTy ηN ηB F)
    (v : Metalean.Expr ζ ℓ n) : FOTy ηN ηB (F.inst v) :=
  hF.subst _

end

end EraseProof.MachineEnv
