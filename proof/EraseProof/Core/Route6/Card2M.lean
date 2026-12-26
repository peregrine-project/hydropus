import EraseProof.Core.Route6.A13

/-!
# The length of a telescope

A telescope `Tele T a b` leads from a context of `a` variables to one of `b` variables. `tele_le`:
then `a ≤ b`.
-/

open Metalean (EnvWF Defeq)

namespace Middle.Feat.BrecOn

/-- **Strengthening of Metalean's typing past one binder**: a term typed after weakening past one
binder is typed without it. The single-binder case of `MLStrengthen`. -/
def MLStrengthen1 : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {A : Metalean.Expr ζ ℓ n} {e : Metalean.Expr ζ ℓ n} {T : Metalean.Expr ζ ℓ (n + 1)},
    EnvWF E → E[Γ.snoc A] ⊢ e.wk : T → ∃ T' : Metalean.Expr ζ ℓ n, E[Γ] ⊢ e : T'

/-- The end index of a telescope is not below its start. -/
theorem tele_le {T : Nat → Type} : ∀ {a b : Nat}, Tele T a b → a ≤ b
  | _, _, .nil => Nat.le_refl _
  | _, _, .snoc Δ' _ => Nat.le_succ_of_le (tele_le Δ')

/-- **`MLStrengthen` from `MLStrengthen1`**: by induction on the length of the telescope. -/
theorem mlStrengthen_of_one (h1 : MLStrengthen1) : MLStrengthen := by
  intro ζ E ℓ n k Γ Δ e T hE h
  induction k with
  | zero =>
    cases Δ with
    | nil => exact ⟨T, h⟩
    | snoc Δ' A =>
      have := tele_le Δ'
      simp only [Nat.add_eq, Nat.add_zero] at this
      omega
  | succ k ih =>
    cases Δ with
    | snoc Δ' A =>
      obtain ⟨T', hT'⟩ := h1 (Γ := Γ ++ Δ') (A := A) (e := e.wkN k) hE h
      exact ih hT'

/-- **Strengthening of Metalean's conversion past one binder**: two terms convertible after
weakening past one binder are convertible without it. The missing lemma of A10 (a Church–Rosser
property of Metalean's declarative conversion with `trans`, `proofIrrel` and `etaStruct`).
Counterpart: the strengthening of conversion in PCUIC (`MR P/PCUICStrengthening.v`), proved there
through the confluence of untyped reduction. -/
def DefeqStrengthen1 : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {A : Metalean.Expr ζ ℓ n} {a b : Metalean.Expr ζ ℓ n} {T : Metalean.Expr ζ ℓ (n + 1)},
    EnvWF E → E[Γ.snoc A] ⊢ a.wk ≡ b.wk : T → ∃ T' : Metalean.Expr ζ ℓ n, E[Γ] ⊢ a ≡ b : T'

/-- `MLStrengthen1` is the reflexive case of `DefeqStrengthen1` (Metalean's typing is the
reflexive conversion judgment). -/
theorem mlStrengthen1_of_defeq (h : DefeqStrengthen1) : MLStrengthen1 :=
  fun hE ht => h hE ht

/-- **`MLStrengthen` from the strengthening of conversion past one binder.** -/
theorem mlStrengthen_of_defeq (h : DefeqStrengthen1) : MLStrengthen :=
  mlStrengthen_of_one (mlStrengthen1_of_defeq h)

/-- **Strengthening past an inhabited binder**: a term typed after weakening past a binder whose
type is inhabited in `Γ` is typed in `Γ` (Metalean's substitution lemma, `Defeq.inst_congr`, at the
inhabitant; `Expr.inst_wk`). `MLStrengthen1` without the inhabitant is the open step (A10): the
binders that Metalean's front end adds around a wrapped minor (`Frontend.wrapCase`) are the
constructor's fields, whose types need not be inhabited in `Γ`. -/
theorem strengthen1_of_inhabited {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {A : Metalean.Expr ζ ℓ n} {e : Metalean.Expr ζ ℓ n}
    {T : Metalean.Expr ζ ℓ (n + 1)} (h : E[Γ.snoc A] ⊢ e.wk : T) {a : Metalean.Expr ζ ℓ n}
    (ha : E[Γ] ⊢ a : A) : E[Γ] ⊢ e : T.inst a := by
  have := Metalean.Defeq.inst_congr h ha
  simpa using this

/-- **Strengthening past a closed telescope**: a term typed in `Γ ++ Δ` after weakening past `Δ`
is typed in `Γ` when a well-typed substitution `σ` from `Γ ++ Δ` to `Γ` is the identity on `Γ`'s
variables (it closes `Δ` by inhabitants of its binders; Metalean's substitution lemma
`Defeq.substitution`, `Expr.wkN_eq_subst`, `Expr.subst_subst`). The telescope form of
`strengthen1_of_inhabited`; `MLStrengthen` without `σ` is the open step (A10). -/
theorem strengthen_of_subst {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {ℓ n k : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {Δ : Metalean.Ctx ζ ℓ n (n + k)} {e : Metalean.Expr ζ ℓ n}
    {T : Metalean.Expr ζ ℓ (n + k)} (h : E[Γ ++ Δ] ⊢ e.wkN k : T)
    {σ : Metalean.Subst ζ ℓ (n + k) n} (hσ : E[Γ] ⊢ σ ⊣ (Γ ++ Δ))
    (hid : ∀ v : Metalean.Var n, σ (Metalean.Ren.wkN k v) = .var v) :
    E[Γ] ⊢ e : T.subst σ := by
  have := Metalean.Defeq.substitution hσ h
  have he : (e.wkN k).subst σ = e := by
    rw [Metalean.Expr.wkN_eq_subst, Metalean.Expr.subst_subst]
    conv => rhs; rw [← Metalean.Expr.subst_id e]
    congr 1
    funext v
    simp [Metalean.Subst.comp, Metalean.Expr.subst, hid, Metalean.Subst.id]
  rwa [he] at this

end Middle.Feat.BrecOn
