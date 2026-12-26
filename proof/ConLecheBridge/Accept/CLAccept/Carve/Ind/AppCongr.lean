import CLStandalone.Carve.EP
import CLAccept.Carve.MathlibBase

/-!
# Congruence of a Metalean spine in its head and in its arguments

`appList_congr_head` and `appList_congr_args`, moved here from `Ind/Adequacy.lean`: they are statements about Metalean's typing only, and `Heads/TypeSort.lean`
(on the path of the acceptance fold, `Ind/Program.lean`) uses the first.
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Expr Defeq EnvWF)

variable {ζ : Sigs}

/-- Congruence of a spine in its head. -/
theorem appList_congr_head {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat} {R : Ctx ζ ℓ 0 n}
    (hR : E[R] ⊢ ok) :
    ∀ {X Y U T : Expr ζ ℓ n} (rest : List (Expr ζ ℓ n)),
      E[R] ⊢ X ≡ Y : U → E[R] ⊢ Y.appList rest : T → E[R] ⊢ X.appList rest ≡ Y.appList rest : T
  | X, Y, U, T, [], h, hY => (Defeq.uniqTy hE hR h.right hY).conv h
  | X, Y, _, _, r :: rest, h, hY => by
    rw [Metalean.Expr.appList_cons] at hY ⊢
    obtain ⟨⟨_, hYr⟩, -⟩ := CLStandalone.EP.InstPre.appList_inv hY
    obtain ⟨A, B, hYf, hr, -⟩ := hYr.app_inv
    have h' := (Defeq.uniqTy hE hR h.right hYf).conv h
    obtain ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ := hYf.regular.choose_spec.forallE_inv
    exact appList_congr_head hE hR rest (Defeq.appDF hA hB h' hr (hB.inst_congr hr)) hY

/-- Congruence of a spine in its arguments. -/
theorem appList_congr_args {E : Env ζ} {ℓ n : Nat} {R : Ctx ζ ℓ 0 n} {X : Expr ζ ℓ n} :
    ∀ (as₁ as₂ : List (Expr ζ ℓ n)) {T : Expr ζ ℓ n}, as₁.length = as₂.length →
      (∀ (i : Nat) a₁ a₂, as₁[i]? = some a₁ → as₂[i]? = some a₂ →
        ∀ A, E[R] ⊢ a₁ : A → E[R] ⊢ a₁ ≡ a₂ : A) →
      E[R] ⊢ X.appList as₁ : T → E[R] ⊢ X.appList as₁ ≡ X.appList as₂ : T := by
  intro as₁
  induction as₁ using List.reverseRecOn with
  | nil =>
    intro as₂ T hlen _ hX
    rw [List.length_nil] at hlen
    rw [List.eq_nil_of_length_eq_zero hlen.symm]; exact hX
  | append_singleton l a ih =>
    intro as₂ T hlen hargs hX
    obtain ⟨l₂, a₂, rfl⟩ : ∃ l₂ a₂, as₂ = l₂ ++ [a₂] := by
      rcases List.eq_nil_or_concat as₂ with h | ⟨l₂, a₂, h⟩
      · subst h; simp at hlen
      · exact ⟨l₂, a₂, by simpa using h⟩
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
    rw [CLStandalone.EP.TrApps.appList_append] at hX
    rw [CLStandalone.EP.TrApps.appList_append, CLStandalone.EP.TrApps.appList_append]
    simp only [Metalean.Expr.appList_cons, Metalean.Expr.appList_nil] at hX ⊢
    obtain ⟨A, B, hf, ha, hT⟩ := hX.app_inv
    have hl : E[R] ⊢ X.appList l ≡ X.appList l₂ : .forallE A B :=
      ih l₂ hlen (fun i a₁ a₂' h₁ h₂ A' hA' => hargs i a₁ a₂'
        (by rw [List.getElem?_append_left (by
          have := List.getElem?_eq_some_iff.mp h₁; exact this.1)]; exact h₁)
        (by rw [List.getElem?_append_left (by
          have := List.getElem?_eq_some_iff.mp h₂; exact this.1)]; exact h₂) A' hA') hf
    have haa : E[R] ⊢ a ≡ a₂ : A := hargs l.length a a₂ (by simp) (by simp [hlen]) A ha
    obtain ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ := hf.regular.choose_spec.forallE_inv
    exact hT.symm.conv (Defeq.appDF hA hB hl haa (hB.inst_congr haa))

/-! ## Substitutions -/

end CLAccept
