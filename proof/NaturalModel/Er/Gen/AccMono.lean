import EraseProof.Oracle.Agree

/-!
# The answers of the oracle at different fuels agree

The traversal adds all missing arguments of a spine from one inferred type; the walk infers the type again for each added
argument, with one less fuel inside. If the oracle has an answer at a fuel, it has the same answer at every greater fuel.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof

variable {cx : Pure.Ctx} {ls : List Local}

theorem whnf_succ : ∀ (f : Nat) {e w : Expr}, Pure.whnf cx f ls e = .ok w → Pure.whnf cx (f + 1) ls e = .ok w
  | 0, _, _, h => by cases h
  | f + 1, .app g a, w, h => by
    rw [Pure.whnf] at h ⊢
    obtain ⟨g', h1, h2⟩ := OracleWhnf.ok_of_bind h
    rw [whnf_succ f h1]
    simp only [bind, Except.bind] at h2 ⊢
    split at h2
    · exact whnf_succ f h2
    · split at h2
      · obtain ⟨wa, h3, h4⟩ := OracleWhnf.ok_of_bind h2
        rw [whnf_succ f h3]
        simp only at h4 ⊢
        split at h4
        · exact whnf_succ f h4
        · exact h4
      · exact h2
  | f + 1, .letE _ _ v b _, w, h => by rw [Pure.whnf] at h ⊢; exact whnf_succ f h
  | f + 1, .mdata _ e, w, h => by rw [Pure.whnf] at h ⊢; exact whnf_succ f h
  | f + 1, .fvar x, w, h => by
    rw [Pure.whnf] at h ⊢
    split at h
    · exact whnf_succ f h
    · exact h
  | f + 1, .const c us, w, h => by
    rw [Pure.whnf] at h ⊢
    split at h
    · split at h
      · rename_i hu; rw [ite_eq_left hu]; exact h
      · rename_i hu; rw [ite_eq_right hu]; exact whnf_succ f h
    · exact h
  | f + 1, .proj T i s, w, h => by
    rw [Pure.whnf] at h ⊢
    obtain ⟨s', h1, h2⟩ := OracleWhnf.ok_of_bind h
    rw [whnf_succ f h1]
    simp only [bind, Except.bind] at h2 ⊢
    split at h2
    · split at h2
      · split at h2
        · exact whnf_succ f h2
        · exact h2
      · exact h2
    · exact h2
  | f + 1, .bvar _, _, h | f + 1, .sort _, _, h | f + 1, .lam .., _, h | f + 1, .forallE .., _, h
  | f + 1, .lit _, _, h | f + 1, .mvar _, _, h => h

theorem instForalls_succ (f : Nat) : ∀ (as : List Expr) {r w : Expr}, Pure.instForalls cx f ls r as = .ok w →
    Pure.instForalls cx (f + 1) ls r as = .ok w
  | [], _, _, h => h
  | a :: as, r, w, h => by
    rw [Pure.instForalls] at h ⊢
    obtain ⟨r', h1, h2⟩ := OracleWhnf.ok_of_bind h
    rw [whnf_succ f h1]
    simp only [bind, Except.bind] at h2 ⊢
    split at h2
    · exact instForalls_succ f as h2
    · cases h2

theorem instProjs_succ (f : Nat) (T : Name) (s : Expr) : ∀ (k j : Nat) {r w : Expr},
    Pure.instProjs cx f ls T s k j r = .ok w → Pure.instProjs cx (f + 1) ls T s k j r = .ok w
  | 0, _, _, _, h => h
  | k + 1, j, r, w, h => by
    rw [Pure.instProjs] at h ⊢
    obtain ⟨r', h1, h2⟩ := OracleWhnf.ok_of_bind h
    rw [whnf_succ f h1]
    simp only [bind, Except.bind] at h2 ⊢
    split at h2
    · exact instProjs_succ f T s k (j + 1) h2
    · cases h2

theorem inferType_succ : ∀ (f : Nat) (Γ : List Expr) {e T : Expr}, Pure.inferType cx f ls Γ e = .ok T →
    Pure.inferType cx (f + 1) ls Γ e = .ok T
  | 0, _, _, _, h => by cases h
  | f + 1, Γ, .app g a, T, h => by
    rw [Pure.inferType] at h ⊢
    obtain ⟨G, h1, h⟩ := OracleWhnf.ok_of_bind h
    obtain ⟨W, h2, h⟩ := OracleWhnf.ok_of_bind h
    rw [inferType_succ f Γ h1]
    simp only [bind, Except.bind]
    rw [whnf_succ f h2]
    exact h
  | f + 1, Γ, .lam n t b bi, T, h => by
    rw [Pure.inferType] at h ⊢
    obtain ⟨B, h1, h⟩ := OracleWhnf.ok_of_bind h
    rw [inferType_succ f _ h1]
    exact h
  | f + 1, Γ, .forallE n t b bi, T, h => by
    rw [Pure.inferType] at h ⊢
    obtain ⟨A, h1, h⟩ := OracleWhnf.ok_of_bind h
    obtain ⟨U, h2, h⟩ := OracleWhnf.ok_of_bind h
    rw [inferType_succ f _ h1]
    simp only [bind, Except.bind] at h ⊢
    rw [whnf_succ f h2]
    simp only at h ⊢
    split at h
    · obtain ⟨B, h3, h⟩ := OracleWhnf.ok_of_bind h
      obtain ⟨V, h4, h⟩ := OracleWhnf.ok_of_bind h
      rw [inferType_succ f _ h3]
      simp only
      rw [whnf_succ f h4]
      exact h
    · cases h
  | f + 1, Γ, .letE _ _ v b _, T, h => by rw [Pure.inferType] at h ⊢; exact inferType_succ f Γ h
  | f + 1, Γ, .mdata _ e, T, h => by rw [Pure.inferType] at h ⊢; exact inferType_succ f Γ h
  | f + 1, Γ, .proj S i s, T, h => by
    rw [Pure.inferType] at h ⊢
    obtain ⟨U, h1, h⟩ := OracleWhnf.ok_of_bind h
    obtain ⟨W, h2, h⟩ := OracleWhnf.ok_of_bind h
    rw [inferType_succ f _ h1]
    simp only [bind, Except.bind]
    rw [whnf_succ f h2]
    simp only at h ⊢
    split at h
    · split at h
      · split at h
        · cases h
        · rename_i hl
          rw [ite_eq_right hl]
          simp only [pure, Except.pure] at h ⊢
          split at h
          · split at h
            · split at h
              · rename_i hu
                rw [ite_eq_left hu]
                obtain ⟨r, h3, h⟩ := OracleWhnf.ok_of_bind h
                obtain ⟨x, h4, h⟩ := OracleWhnf.ok_of_bind h
                obtain ⟨w, h5, h⟩ := OracleWhnf.ok_of_bind h
                rw [instForalls_succ f _ h3]
                simp only
                rw [instProjs_succ f _ _ _ _ h4]
                simp only
                rw [whnf_succ f h5]
                exact h
              · cases h
            · cases h
          · cases h
      · cases h
    · cases h
  | f + 1, Γ, .bvar i, _, h => h
  | f + 1, Γ, .fvar x, _, h => h
  | f + 1, Γ, .sort _, _, h | f + 1, Γ, .const .., _, h | f + 1, Γ, .mvar _, _, h
  | f + 1, Γ, .lit (.natVal _), _, h | f + 1, Γ, .lit (.strVal _), _, h => h

/-- **The type of a term with one more argument** is the codomain of the type of the term, at the same fuel. -/
theorem inferType_app {f : Nat} {e a T : Expr} (h : Pure.inferType cx f ls .nil (.app e a) = .ok T) :
    ∃ U x A B bi, Pure.inferType cx f ls .nil e = .ok U ∧ Pure.whnf cx f ls U = .ok (.forallE x A B bi) ∧
      T = B.instantiate1' a := by
  cases f with
  | zero => cases h
  | succ f =>
    rw [Pure.inferType] at h
    obtain ⟨G, h1, h⟩ := OracleWhnf.ok_of_bind h
    obtain ⟨W, h2, h⟩ := OracleWhnf.ok_of_bind h
    split at h
    · cases h; exact ⟨G, _, _, _, _, inferType_succ f _ h1, whnf_succ f h2, rfl⟩
    · cases h

/-- A function type is its own weak head normal form. -/
theorem whnf_forallE {f : Nat} {x : Name} {A B w : Expr} {bi : BinderInfo} (h : Pure.whnf cx f ls (.forallE x A B bi) = .ok w) :
    w = .forallE x A B bi := by
  cases f with
  | zero => cases h
  | succ f => rw [Pure.whnf] at h <;> first | (cases h; rfl) | simp

end NaturalModel.E4.Gen
