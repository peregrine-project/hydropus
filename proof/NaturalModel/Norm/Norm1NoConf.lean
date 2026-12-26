import NaturalModel.Norm.Norm1Core
import MetaleanExt.Compat.Semantics.Inversion
import Metalean.Injectivity.Inversion

/-!
# No-confusion of the type formers from Metalean's domain model

Metalean's domain model (`Metalean/Injectivity/`) gives convertible types equal values
(`typeValue_eq`). A sort and a Π-type have values with different head layers (`.sort`, `.pi`), and
every neutral of a core environment reflects a spine (`ne_reflects`, Metalean's `Reflects`), whose
value at a sort is a neutral layer (`.ne` or `.propNe`, `Reflects.sort`). So the three
no-confusion steps of `NormCoreOpen` hold in every well-formed core environment
(`normCoreOpen`).
-/

namespace NaturalModel.Norm

open Metalean

variable {ζ : Sigs} {E : Env ζ}

/-- A sort is not a Π-type. -/
theorem noConf_sort_pi (hE : EnvWF E) {n : Nat} {Δ : Ctx ζ 0 0 n} (hΔ : E[Δ] ⊢ ok)
    {l : Level 0} {A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)}
    (h : E[Δ] ⊢ .sort l ≡ .forallE A B typ) : False := by
  have e := congrArg unpack (typeValue_eq hE hΔ h)
  simp [value, eval_eq E Δ (.sort _), evaluate, eval_pi, pi] at e

/-- A neutral of a core environment reflects a spine at every type it has (upstream's `Reflects`
at the valuation `valuation E Δ`). -/
theorem ne_reflects (hE : EnvWF E) (hC : CoreSigs ζ) : ∀ {n : Nat} {Δ : Ctx ζ 0 0 n}
    {e T : Expr ζ 0 n}, Ne E Δ e T → E[Δ] ⊢ ok → ∀ {A : Expr ζ 0 n}, E[Δ] ⊢ e : A →
      ∃ z, Reflects E Δ (valuation E Δ) e z A
  | _, _, _, _, .var _, hΔ, _, ht => ⟨_, .var hE hΔ ht⟩
  | _, _, _, _, .opaque _ _, hΔ, _, ht =>
    ⟨_, .conv hE hΔ (.const (fun h => nomatch h) ht) ht.const_inv.symm⟩
  | _, _, _, _, .app hf _, hΔ, _, ht => by
    obtain ⟨_, _, hf', ha', hB⟩ := ht.app_inv
    obtain ⟨_, hz⟩ := ne_reflects hE hC hf hΔ hf'
    exact ⟨_, .conv hE hΔ (.app hE (admissible hΔ) hz ha') hB.symm⟩
  | _, _, _, _, .recr (η := η) .., _, _, _ => (hC.not_ind η).elim
  | _, _, _, _, .proj (η := η) .., _, _, _ => (hC.not_ind η).elim
  | _, _, _, _, .recrP (η := η) .., _, _, _ => (hC.not_ind η).elim
  | _, _, _, _, .conv h _, hΔ, _, ht => ne_reflects hE hC h hΔ ht

/-- A neutral is not a sort. -/
theorem noConf_ne_sort (hE : EnvWF E) (hC : CoreSigs ζ) {n : Nat} {Δ : Ctx ζ 0 0 n}
    (hΔ : E[Δ] ⊢ ok) {e T : Expr ζ 0 n} {l : Level 0} (hN : Ne E Δ e T)
    (h : E[Δ] ⊢ e ≡ .sort l typ) : False := by
  obtain ⟨_, hu⟩ := h.left
  obtain ⟨_, hz⟩ := ne_reflects hE hC hN hΔ hu
  have e := congrArg unpack (typeValue_eq hE hΔ h)
  unfold value at e
  rw [hz.sort] at e
  simp [eval_eq E Δ (.sort _), evaluate] at e
  split at e <;> simp at e

/-- A neutral is not a Π-type. -/
theorem noConf_ne_pi (hE : EnvWF E) (hC : CoreSigs ζ) {n : Nat} {Δ : Ctx ζ 0 0 n}
    (hΔ : E[Δ] ⊢ ok) {e T A : Expr ζ 0 n} {B : Expr ζ 0 (n + 1)} (hN : Ne E Δ e T)
    (h : E[Δ] ⊢ e ≡ .forallE A B typ) : False := by
  obtain ⟨_, hu⟩ := h.left
  obtain ⟨_, hz⟩ := ne_reflects hE hC hN hΔ hu
  have e := congrArg unpack (typeValue_eq hE hΔ h)
  unfold value at e
  rw [hz.sort] at e
  simp [eval_eq E Δ (.forallE _ _), evaluate, eval_pi, pi] at e
  split at e <;> simp at e

/-- **The no-confusion steps hold** in every well-formed core environment. -/
theorem normCoreOpen (hE : EnvWF E) (hC : CoreSigs ζ) : NormCoreOpen E where
  sort_pi _ _ _ _ hΔ h := noConf_sort_pi hE hΔ h
  ne_sort _ _ _ _ hΔ hN h := noConf_ne_sort hE hC hΔ hN h
  ne_pi _ _ _ _ _ hΔ hN h := noConf_ne_pi hE hC hΔ hN h

end NaturalModel.Norm
