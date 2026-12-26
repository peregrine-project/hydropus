import EraseProof.Core.Route6.Card4G
import EraseProof.Core.Route6.Card5R

/-!
# `CtorTeleSorts` with a closed type put at one field (A24)

`CtorTeleSorts`'s fourth disjunct asks the field's entry of `Θ` to be `A₀.wkClosed` for a closed
`A₀` with a closed inhabitant. `ctorTeleSorts_of_closed` produces it from a telescope `Θ` whose
entry at that field is only an equal type to `A₀.wkClosed`, in the left telescope's prefix: `Θ`
with that entry replaced (`Ctx.setE`, `TeleTypeEq.setE_of_prefix`) has the other entries
unchanged, so the other fields keep their conditions.
-/

open Metalean

namespace Middle.Feat.BrecOn

variable {ζ : Sigs} {E : Env ζ}

/-- **`CtorTeleSorts` with a closed inhabited type at the field at Lean position `j₀`**: the data of
`CtorTeleSorts` with the condition at every ordinary field but `j₀`, and at `j₀` the entry of `Θ`
an equal type to `A₀.wkClosed` in a prefix with the left telescope's entries. -/
theorem ctorTeleSorts_of_closed {ι : IndSig} {η : Head ζ (.inductive ι)} {t : Fin ι.nsorts}
    {c : Fin (ι.nctors t)} {ℓ : Nat} {ls : Fin ι.nlevels → Level ℓ} {R : Fin ι.nparams → Prop}
    (order : List Nat)
    (π πinv : Fin ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) →
      Option (Fin ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields)))
    (fields' : Ctx ζ ℓ ι.nparams
      (ι.nparams + ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields)))
    (Θ : Ctx ζ ℓ 0 (ι.nparams + ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields)))
    (hπ : Frontend.orderMaps? order ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields) =
      some (π, πinv))
    (hperm : Ctx.permute? (k := (ι.ctors t c).nfields + (ι.ctors t c).nrecFields)
      (Nat.add_assoc _ _ _) π πinv
      (((E.get η).block.ctors t c).fieldTele η ls fun p => .var p) = some fields')
    (hΘ : TeleTypeEq E .nil ((E.get η).block.params{ls} ++ fields') Θ)
    (hsurj : ∀ f : Fin (ι.ctors t c).nfields, ∃ (j : Nat)
      (hj : j < (ι.ctors t c).nfields + (ι.ctors t c).nrecFields),
      π ⟨j, hj⟩ = some (Fin.castAdd _ f))
    (j₀ : Nat) (hj₀ : j₀ < (ι.ctors t c).nfields + (ι.ctors t c).nrecFields)
    (A₀ x₀ : Expr ζ ℓ 0) (hx₀ : E[.nil] ⊢ x₀ : A₀)
    (Δp₀ : Ctx ζ ℓ 0 (ι.nparams + j₀))
    (hag₀ : ∀ (q : Nat) (hq : 0 ≤ q) (hqp : q < ι.nparams + j₀),
      Δp₀.entry hq hqp = ((E.get η).block.params{ls} ++ fields').entry hq (by omega))
    (hconv : E[(.nil : Ctx ζ ℓ 0 0) ++ Δp₀] ⊢ Θ.entry (p := ι.nparams + j₀) (Nat.zero_le _) (by omega) ≡
      A₀.wkClosed typ)
    (hsort : ∀ (j : Nat) (hj : j < (ι.ctors t c).nfields + (ι.ctors t c).nrecFields)
      (o : Fin ((ι.ctors t c).nfields + (ι.ctors t c).nrecFields)), π ⟨j, hj⟩ = some o →
      o.val < (ι.ctors t c).nfields → j ≠ j₀ →
      FieldInhR E R (Θ.entry (p := ι.nparams + j) (Nat.zero_le _) (by omega)) ∨
        (∃ (l : Level ℓ) (q : Fin ι.nparams),
          Θ.entry (p := ι.nparams + j) (Nat.zero_le _) (by omega) = .sort l ∧
          Θ.entry (p := q.val) (Nat.zero_le _) (by omega) = .sort l) ∨
        ∃ (A₁ x₁ : Expr ζ ℓ 0), E[.nil] ⊢ x₁ : A₁ ∧
          Θ.entry (p := ι.nparams + j) (Nat.zero_le _) (by omega) = A₁.wkClosed) :
    CtorTeleSorts E η t c ls R := by
  refine ⟨order, π, πinv, fields', Ctx.setE (A₀.wkClosed (n := ι.nparams + j₀)) Θ, hπ, hperm,
    hΘ.setE_of_prefix (Nat.zero_le _) (by omega) _ Δp₀ hag₀ hconv, hsurj,
    fun j hj o ho hor => ?_⟩
  by_cases hjj : j = j₀
  · subst hjj
    exact .inr (.inr ⟨A₀, x₀, hx₀, Ctx.entry_setE_self _ Θ _ _⟩)
  · have hne : ι.nparams + j ≠ ι.nparams + j₀ := by omega
    rcases hsort j hj o ho hor hjj with h | ⟨l, q, h1, h2⟩ | ⟨A₁, x₁, hx₁, h1⟩
    · refine .inl ?_
      rw [Ctx.entry_setE_of_ne _ hne]
      exact h
    · refine .inr (.inl ⟨l, q, ?_, ?_⟩)
      · rw [Ctx.entry_setE_of_ne _ hne]; exact h1
      · rw [Ctx.entry_setE_of_ne _ (by omega)]; exact h2
    · refine .inr (.inr ⟨A₁, x₁, hx₁, ?_⟩)
      rw [Ctx.entry_setE_of_ne _ hne]; exact h1

end Middle.Feat.BrecOn
