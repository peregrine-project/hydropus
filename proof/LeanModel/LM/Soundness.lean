import LM.Instances
import MetaleanExt.StructSemantics.Acceptance
import MetaleanExt.StructSemantics.NonVacuity

/-!
# The interpretation of Metalean's syntax in any `LM.LeanModel`, and its soundness

A `LeanModel` with injective `Π`-codes (`PiMono`) gives the three structures over which
Metalean's structural semantics is stated: `toStructModel` (the core, `Ω` as `propEquiv`, the
`Π`-codes), `toSmall` (the universe chain), `toQuot` (the quotient codes, with relations into
`Prop` read through `Ω`). The interpretation of Metalean's syntax is Metalean's `den` over
`toStructModel`: terms in a context valuation to values (`Obj`), heads through a `HeadSem` that
models the environment (`Models`: definitions by their values, axioms by valuations checked
against their types, quotients by `toQuot`, inductive blocks by an `IndInterp`).

* `soundness`: in every `LeanModel` with `PiMono`, for every interpretation of inductive blocks
  and every model of a well-formed environment, definitional equality goes to equality of values
  and typing to membership in the decoded type.
* `soundness_blocks`: the same with the interpretation of inductive blocks built from the
  model's own universe chain (`blocks`: Metalean's `blockInterp` at `toSmall` with the recursor
  values `recrVal`, whose rules for recursors, structure `η` and `ι` Metalean proves for every
  `SmallModel`: `blockRules_of_etaIota`, `etaIotaOpen_of_iota`, `iotaOpen_of_indep`,
  `recIndep`).
* `soundness_nil`: for the empty environment, with no hypothesis beyond `PiMono`.
* `closed_section`: a closed term of a closed type denotes an element of the decoded type (a
  global section).
* `consistency`: no closed term of type `∀ p : Prop, p` in the empty environment.
-/

namespace LM

open Metalean Metalean.StructSemantics

universe w

namespace LeanModel

variable (M : LeanModel.{w}) (hπ : M.PiMono)

/-- The structural model of a `LeanModel` with injective `Π`-codes. -/
def toStructModel : StructModel.{w} where
  toModelCore := M.toModelCore
  propEquiv := M.omega
  prop_nonempty_iff := M.omega_spec
  pi_inj := hπ.pi_inj

/-- The universe chain of a `LeanModel`, as Metalean's `SmallModel`. -/
def toSmall : SmallModel (M.toStructModel hπ) where
  Small := M.Small
  el := M.small_el
  ofInjective := M.small_ofInjective
  sigma := M.small_sigma
  punit := M.small_punit
  fin := M.small_fin
  iw := M.small_iw
  code := M.code
  codeEquiv := M.codeEquiv

theorem rel_omega {α : Sort*} (r : α → α → Prop) :
    (fun a b => Nonempty (M.El (M.propCode (r a b)))) = r :=
  funext fun a => funext fun b => propext (M.propCode_iff (r a b))

theorem quotM_level (ℓ : Nat) : (ℓ - 1) + 1 = max 1 ℓ := by omega

theorem el_cast {a b : Nat} (h : a = b) (c : M.U a) : M.El (h ▸ c) = M.El c := by
  subst h; rfl

/-- A quotient of a code of level `ℓ` is small at `ℓ - 1`: it embeds into the code's decoding by
`Quot.out`. -/
theorem small_quotOut {ℓ : Nat} (A : M.U ℓ) (r : M.El A → M.El A → Prop) :
    M.Small (ℓ - 1) (Quot r) :=
  M.small_ofInjective Quot.out (fun x y h => by rw [← Quot.out_eq x, ← Quot.out_eq y, h])
    (M.small_el (by omega) A)

/-- The quotient code of level `max 1 ℓ` that Metalean's rule `Defeq.quotDF` needs: the code of
the small type `Quot r`. -/
noncomputable def quotCodeM {ℓ : Nat} (A : M.U ℓ) (r : M.El A → M.El A → Prop) :
    M.U (max 1 ℓ) :=
  quotM_level ℓ ▸ M.code (M.small_quotOut A r)

noncomputable def quotCodeME {ℓ : Nat} (A : M.U ℓ) (r : M.El A → M.El A → Prop) :
    M.El (M.quotCodeM A r) ≃ Quot r :=
  (Equiv.cast (M.el_cast (quotM_level ℓ) _)).trans (M.codeEquiv (M.small_quotOut A r))

/-- The quotient codes of a `LeanModel`, for relations into `Prop`. -/
noncomputable def toQuot : QuotModel (M.toStructModel hπ) where
  quot A r := M.quot A fun a b => M.propCode (r a b)
  quotEquiv A r := (M.quotEquiv A _).trans (Equiv.cast (congrArg Quot (M.rel_omega r)))
  quotM A r := M.quotCodeM A r
  quotEquivM A r := M.quotCodeME A r

/-- The rules of blocks (recursors, structure `η`, `ι`) for the recursor values `recrVal` of the
universe chain (Metalean's `NonVacuity`, generic in the `SmallModel`). -/
theorem blockRules : BlockRules (M.toSmall hπ) (recrVal (M.toSmall hπ)) :=
  blockRules_of_etaIota _ (etaIotaOpen_of_iota _ (iotaOpen_of_indep _ (recIndep _)))

/-- **The interpretation of inductive blocks from the universe chain**, no hypothesis. -/
noncomputable def blocks : IndInterp (M.toStructModel hπ) :=
  blockInterp (M.toSmall hπ) (recrVal _) (M.blockRules hπ)

end LeanModel

variable {ζ : Sigs} {ℓ : Nat}

/-- **Soundness** in every `LeanModel` with injective `Π`-codes, for every interpretation of
inductive blocks and every model `H` of a well-formed environment `E`: definitional equality
goes to equality of values, typing to membership. -/
theorem soundness (M : LeanModel.{w}) (hπ : M.PiMono) (Ind : IndInterp (M.toStructModel hπ))
    {E : Env ζ} {H : HeadSem ζ (M.toStructModel hπ)} (hM : Models (M.toQuot hπ) Ind E H)
    (hE : EnvWF E) (ν : Param ℓ → Nat) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) (hΓ : E[Γ] ⊢ ok) (γ : Fin n → (M.toStructModel hπ).Obj)
    (hγ : CtxVal E (M.toStructModel hπ) H ν Γ γ) :
    den E (M.toStructModel hπ) H ν Γ e₁ γ = den E (M.toStructModel hπ) H ν Γ e₂ γ ∧
      (M.toStructModel hπ).Mem (den E (M.toStructModel hπ) H ν Γ e₁ γ)
        ((M.toStructModel hπ).decode (den E (M.toStructModel hπ) H ν Γ t γ)) :=
  hM.soundness hE ν h hΓ γ hγ

/-- **Soundness with the inductive blocks of the model's universe chain.** -/
theorem soundness_blocks (M : LeanModel.{w}) (hπ : M.PiMono)
    {E : Env ζ} {H : HeadSem ζ (M.toStructModel hπ)}
    (hM : Models (M.toQuot hπ) (M.blocks hπ) E H)
    (hE : EnvWF E) (ν : Param ℓ → Nat) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t : Expr ζ ℓ n}
    (h : E[Γ] ⊢ e₁ ≡ e₂ : t) (hΓ : E[Γ] ⊢ ok) (γ : Fin n → (M.toStructModel hπ).Obj)
    (hγ : CtxVal E (M.toStructModel hπ) H ν Γ γ) :
    den E (M.toStructModel hπ) H ν Γ e₁ γ = den E (M.toStructModel hπ) H ν Γ e₂ γ ∧
      (M.toStructModel hπ).Mem (den E (M.toStructModel hπ) H ν Γ e₁ γ)
        ((M.toStructModel hπ).decode (den E (M.toStructModel hπ) H ν Γ t γ)) :=
  soundness M hπ _ hM hE ν h hΓ γ hγ

/-- **Soundness for the empty environment**, with no hypothesis beyond `PiMono`. -/
theorem soundness_nil (M : LeanModel.{w}) (hπ : M.PiMono) (ν : Param ℓ → Nat) {n : Nat}
    {Γ : Ctx .nil ℓ 0 n} {e₁ e₂ t : Expr .nil ℓ n} (h : E₀[Γ] ⊢ e₁ ≡ e₂ : t) (hΓ : E₀[Γ] ⊢ ok)
    (γ : Fin n → (M.toStructModel hπ).Obj)
    (hγ : CtxVal E₀ (M.toStructModel hπ) (HeadSem.trivial .nil _) ν Γ γ) :
    den E₀ (M.toStructModel hπ) (HeadSem.trivial .nil _) ν Γ e₁ γ =
        den E₀ (M.toStructModel hπ) (HeadSem.trivial .nil _) ν Γ e₂ γ ∧
      (M.toStructModel hπ).Mem (den E₀ (M.toStructModel hπ) (HeadSem.trivial .nil _) ν Γ e₁ γ)
        ((M.toStructModel hπ).decode
          (den E₀ (M.toStructModel hπ) (HeadSem.trivial .nil _) ν Γ t γ)) :=
  Metalean.StructSemantics.soundness _ _ ν h hΓ γ hγ

/-- **Typing goes to sections**: a closed term of type `T`, in a model `H` of a well-formed
environment, denotes an element of the decoded type of `T`, and definitionally equal closed terms
denote the same element. -/
theorem closed_section (M : LeanModel.{w}) (hπ : M.PiMono) (Ind : IndInterp (M.toStructModel hπ))
    {E : Env ζ} {H : HeadSem ζ (M.toStructModel hπ)} (hM : Models (M.toQuot hπ) Ind E H)
    (hE : EnvWF E) (ν : Param ℓ → Nat) {e₁ e₂ T : Expr ζ ℓ 0} (h : E[.nil] ⊢ e₁ ≡ e₂ : T) :
    ∃ x : (M.toStructModel hπ).Elt
        ((M.toStructModel hπ).decode (den E (M.toStructModel hπ) H ν .nil T Fin.elim0)),
      (M.toStructModel hπ).enc _ x = den E (M.toStructModel hπ) H ν .nil e₁ Fin.elim0 ∧
      (M.toStructModel hπ).enc _ x = den E (M.toStructModel hπ) H ν .nil e₂ Fin.elim0 := by
  obtain ⟨heq, x, hx⟩ := soundness M hπ Ind hM hE ν h .nil Fin.elim0 trivial
  exact ⟨x, hx, hx.trans heq⟩

/-- **Consistency** in every `LeanModel` with injective `Π`-codes. -/
theorem consistency (M : LeanModel.{w}) (hπ : M.PiMono) (e : Expr .nil ℓ 0) :
    ¬ E₀[(Γ₀ : Ctx .nil ℓ 0 0)] ⊢ e : .falseTy :=
  Metalean.StructSemantics.consistency (M.toStructModel hπ) e

end LM
