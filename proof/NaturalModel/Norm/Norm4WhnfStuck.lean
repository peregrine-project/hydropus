import NaturalModel.Norm.Norm4Closed

/-!
# A `whnf` answer has no unfoldable head

Con-leche's `whnf` iterates `whnfStep` (head normalization, literal acceleration, one δ-step),
and returns a term only when no definition can be unfolded at its head, or a computed literal
(`whnfLoop_stuck`). So a constant `whnf` answers is not a definition at a matching number of
levels (`whnf_const_stuck`). The constant-head steps of the `false` direction take this as a
premise: without it they fail for two definitions with one value.
-/

namespace NaturalModel.Norm

theorem whnfLoop_stuck (r : ConLeche.CoreFns) (env : ConLeche.Env) (d : Nat) :
    ∀ (n : Nat) (e w : ConLeche.Expr), ConLeche.whnfLoop r env d n e = .ok w →
      w.isLit = true ∨ ConLeche.unfoldDefinition env w = none := by
  intro n
  induction n with
  | zero => intro e w h; simp [ConLeche.whnfLoop, throw, throwThe, MonadExceptOf.throw] at h
  | succ n ih =>
    intro e w h
    simp only [ConLeche.whnfLoop, ConLeche.whnfStep] at h
    cases h1 : r.whnfCore false d e with
    | error _ => rw [h1] at h; cases h
    | «ok» e₁ =>
      rw [h1] at h
      simp only [bind, Except.bind] at h
      cases h2 : ConLeche.reduceNat r env d e₁ with
      | error _ => rw [h2] at h; cases h
      | «ok» o =>
        rw [h2] at h
        simp only at h
        cases o with
        | some e₂ =>
          simp only at h
          by_cases hl : e₂.isLit = true
          · simp only [hl, ite_true] at h
            cases h
            exact .inl hl
          · simp only [hl, ite_false, Bool.false_eq_true] at h
            exact ih _ _ h
        | none =>
          simp only at h
          cases h3 : ConLeche.unfoldDefinition env e₁ with
          | some e₂ =>
            rw [h3] at h
            exact ih _ _ h
          | none =>
            rw [h3] at h
            cases h
            exact .inr h3

/-- **A constant answered by `whnf` is not unfolded by its δ-step.** -/
theorem whnf_const_stuck {env : ConLeche.Env} {d : Nat} {a : ConLeche.Expr} {c : ConLeche.Name}
    {us : List ConLeche.Level} (h : ConLeche.whnf .verified false env d a = .ok (.const c us)) :
    ConLeche.unfoldDefinition env (.const c us) = none := by
  rw [ConLeche.whnf_unfold] at h
  rcases whnfLoop_stuck _ env d _ a _ h with h' | h'
  · simp [ConLeche.Expr.isLit] at h'
  · exact h'

end NaturalModel.Norm
