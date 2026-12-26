import EraseProof.Core.Route6.Card5R
import EraseProof.Relation.Inst
import EraseProof.Bridge.Weak

/-!
# A field type inhabited through a closed term

The route of a field whose closed Lean type has an inhabitant among the program's closed terms
(`String`, `Char`, `Fin k`, whose constructors have a proof field) needs two facts about the
translation in a context, both made here:

* `trM_defeqC`: two typed translations of a Lean term in a well-formed context are definitionally
  equal (`SimCases.trM_defeq` in a context; through `TrM.dcong` and `DCong.defeq₂`).
* `inh_of_closed`: when a closed Lean type `A` has a typed translation `A₀` in the empty context
  with an inhabitant `x₀`, every typed translation `A'` of `A` in a well-formed context `Γ` is
  inhabited, by the weakening of `x₀` (the weakened `A₀` is a translation of `A` in `Γ`,
  `trM_wkNilR`, and converts to `A'` by `trM_defeqC`); the conversion alone is
  `trM_typeEq_closed`.

The field condition that uses the conversion is the closed-constant case of the field condition
of route 6.
-/

open Lean Erasure EraseProof Metalean

namespace Middle.Feat.BrecOn

variable {ζ : Sigs} {E : Metalean.Env ζ}

/-- **A translation in the empty context is one in every context**, weakened
(`RelInst.TrM.rename` from the empty context). -/
theorem trM_wkNilR {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}
    (hord : ∀ c {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (o : List Nat), B c = some (.ctor η s k o) →
      MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields)
    {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    {e : Lean.Expr} {t : Metalean.Expr ζ lps.length 0} (h : TrM E B lps .nil List.nil e t)
    {T : Metalean.Expr ζ lps.length n} (ht : E[Γ] ⊢ t.wkClosed : T) :
    TrM E B lps Γ Δ e t.wkClosed := by
  let ρ : Ren 0 n := fun v => v.elim0
  have hr : t.rename ρ = t.wkClosed := by
    rw [← Metalean.Expr.subst_vars, Metalean.Expr.subst_closed]
  have W : InstPre.MLCtx.Subs 0 0 (fun v => .var (ρ v)) (List.nil : MLCtx ζ lps.length 0) Δ :=
    ⟨fun i t h => by simp [MLCtx.findB] at h, fun x t h => by simp [MLCtx.findF] at h⟩
  have := RelInst.TrM.rename hord hΓ W h (T := T) (by rw [hr]; exact ht)
  rw [liftLooseBVars'_zero, hr] at this
  exact this

/-- **Two typed translations of a Lean term in a well-formed context are definitionally equal**,
at the first one's type. -/
theorem trM_defeqC (hE : EnvWF E) {B : Binds ζ} {lps : List Name} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {e : Lean.Expr}
    {t₁ t₂ T₁ : Metalean.Expr ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    (h₁ : TrM E B lps Γ Δ e t₁) (h₂ : TrM E B lps Γ Δ e t₂)
    (ht₁ : E[Γ] ⊢ t₁ : T₁) (ht₂ : ∃ T₂, E[Γ] ⊢ t₂ : T₂) : E[Γ] ⊢ t₁ ≡ t₂ : T₁ :=
  (TrM.dcong h₁ h₂ (LocCong.refl Δ)).defeq₂ hE hΓ hΓ (DCong.CtxConv.refl hΓ) ht₂ ht₁

/-- **A typed translation of a closed Lean type in a context is an equal type to the weakening of
its closed translation** (the conversion inside `inh_of_closed`; the step by which the Lean side
puts a closed type in place of a field's entry, `TeleTypeEq.setE`). -/
theorem trM_typeEq_closed (hE : EnvWF E) {B : Binds ζ} {lps : List Name}
    (hord : ∀ c {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (o : List Nat), B c = some (.ctor η s k o) →
      MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    {A : Lean.Expr} {A' : Metalean.Expr ζ lps.length n} {u : Metalean.Level lps.length}
    (hA : TrM E B lps Γ Δ A A') (hA'u : E[Γ] ⊢ A' : .sort u)
    {A₀ : Metalean.Expr ζ lps.length 0} (hA₀ : TrM E B lps .nil List.nil A A₀)
    {u₀ : Metalean.Level lps.length} (hA₀u : E[.nil] ⊢ A₀ : .sort u₀) :
    E[Γ] ⊢ A' ≡ A₀.wkClosed typ := by
  have hw : E[Γ] ⊢ A₀.wkClosed : .sort u₀ := by
    simpa using Defeq.wkClosed (Γ := Γ) hA₀u
  have htr : TrM E B lps Γ Δ A A₀.wkClosed := trM_wkNilR hord hΓ hA₀ hw
  exact TypeEq.ofDefEq (trM_defeqC hE hΓ hA htr hA'u ⟨_, hw⟩)

/-- **A closed Lean type with an inhabited closed translation is inhabited in every context**:
every translation `A'` of `A` in a well-formed context `Γ` that is a type has the weakened
inhabitant of the closed translation `A₀`. -/
theorem inh_of_closed (hE : EnvWF E) {B : Binds ζ} {lps : List Name}
    (hord : ∀ c {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (o : List Nat), B c = some (.ctor η s k o) →
      MetaOrderOK o (ι.ctors s k).nfields (ι.ctors s k).nrecFields)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    {A : Lean.Expr} {A' : Metalean.Expr ζ lps.length n} {u : Metalean.Level lps.length}
    (hA : TrM E B lps Γ Δ A A') (hA'u : E[Γ] ⊢ A' : .sort u)
    {A₀ : Metalean.Expr ζ lps.length 0} (hA₀ : TrM E B lps .nil List.nil A A₀)
    {u₀ : Metalean.Level lps.length} (hA₀u : E[.nil] ⊢ A₀ : .sort u₀)
    {x₀ : Metalean.Expr ζ lps.length 0} (hx₀ : E[.nil] ⊢ x₀ : A₀) :
    ∃ x, E[Γ] ⊢ x : A' := by
  have hw : E[Γ] ⊢ A₀.wkClosed : .sort u₀ := by
    simpa using Defeq.wkClosed (Γ := Γ) hA₀u
  have htr : TrM E B lps Γ Δ A A₀.wkClosed := trM_wkNilR hord hΓ hA₀ hw
  have hd : E[Γ] ⊢ A' ≡ A₀.wkClosed : .sort u := trM_defeqC hE hΓ hA htr hA'u ⟨_, hw⟩
  exact ⟨x₀.wkClosed, (TypeEq.ofDefEq hd).symm.conv (Defeq.wkClosed (Γ := Γ) hx₀)⟩

end Middle.Feat.BrecOn
