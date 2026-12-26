import CLAccept.Carve.TransLemmas
import CLAccept.Carve.MathlibBase

/-!
# The `fvar` annotations under the term operations

`FvTys tys d e` (every `fvar i ty` in `e` has `i < d` and `ty = tys i`) is preserved by
`instantiate1` with an annotated term, by opening with `.fvar d ty` at the extension
`extendTys tys d ty`, and by closing that variable again (`abstract1`).
-/

namespace CLAccept

theorem FvTys.mono {tys : Nat → CExpr} {d d' : Nat} (hd : d ≤ d') {e : CExpr}
    (h : FvTys tys d e) : FvTys tys d' e := by
  induction e <;> simp only [FvTys] at * <;> grind

/-- Changing the annotations above `d` does not matter. -/
theorem FvTys.congr {tys tys' : Nat → CExpr} {d : Nat} (ht : ∀ i, i < d → tys' i = tys i)
    {e : CExpr} (h : FvTys tys d e) : FvTys tys' d e := by
  induction e <;> simp only [FvTys] at * <;> grind

theorem FvTys.instantiate1 {tys : Nat → CExpr} {d : Nat} {v : CExpr} (hv : FvTys tys d v)
    {e : CExpr} (h : FvTys tys d e) (k : Nat) : FvTys tys d (e.instantiate1 v k) := by
  induction e generalizing k with
  | bvar i =>
    simp only [ConLeche.Expr.instantiate1]
    split_ifs <;> first | exact hv | trivial
  | fvar => exact h
  | sort | const | lit => trivial
  | app f a ihf iha => exact ⟨ihf h.1 k, iha h.2 k⟩
  | lam A b ihA ihb => exact ⟨ihA h.1 k, ihb h.2 (k + 1)⟩
  | forallE A b ihA ihb => exact ⟨ihA h.1 k, ihb h.2 (k + 1)⟩
  | letE T v b ihT ihv ihb => exact ⟨ihT h.1 k, ihv h.2.1 k, ihb h.2.2 (k + 1)⟩
  | proj s i e ih => exact ih h k

/-- The annotations of a context extended by one variable. -/
def extendTys (tys : Nat → CExpr) (d : Nat) (ty : CExpr) : Nat → CExpr :=
  fun i => if i = d then ty else tys i

theorem extendTys_lt {tys : Nat → CExpr} {d : Nat} {ty : CExpr} {i : Nat} (h : i < d) :
    extendTys tys d ty i = tys i := by
  simp [extendTys, Nat.ne_of_lt h]

/-- Opening a binder body with the new variable `fvar d ty`. -/
theorem FvTys.open1 {tys : Nat → CExpr} {d : Nat} {ty body : CExpr} (h : FvTys tys d body) :
    FvTys (extendTys tys d ty) (d + 1) (body.instantiate1 (.fvar d ty)) := by
  have h' : FvTys (extendTys tys d ty) (d + 1) body :=
    (h.congr fun _ hi => extendTys_lt hi).mono (Nat.le_succ d)
  have hv : FvTys (extendTys tys d ty) (d + 1) (.fvar d ty) :=
    ⟨Nat.lt_succ_self d, by simp [extendTys]⟩
  exact FvTys.instantiate1 hv h' 0

/-- Closing the top variable `fvar d`: the result lives at depth `d` under `tys`. -/
theorem FvTys.close {tys : Nat → CExpr} {d : Nat} {ty₀ : CExpr} {e : CExpr}
    (h : FvTys (extendTys tys d ty₀) (d + 1) e) (k : Nat) :
    FvTys tys d (e.abstract1 d k) := by
  induction e generalizing k with
  | fvar i ty =>
    simp only [ConLeche.Expr.abstract1]
    split_ifs with hi
    · trivial
    · have h1 : i < d := by have := h.1; omega
      exact ⟨h1, by rw [h.2, extendTys_lt h1]⟩
  | bvar | sort | const | lit => trivial
  | app f a ihf iha => exact ⟨ihf h.1 k, iha h.2 k⟩
  | lam A b ihA ihb => exact ⟨ihA h.1 k, ihb h.2 (k + 1)⟩
  | forallE A b ihA ihb => exact ⟨ihA h.1 k, ihb h.2 (k + 1)⟩
  | letE T v b ihT ihv ihb => exact ⟨ihT h.1 k, ihv h.2.1 k, ihb h.2.2 (k + 1)⟩
  | proj s i e ih => exact ih h k

end CLAccept
