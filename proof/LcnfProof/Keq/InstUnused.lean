import LeanToLambdaBox.Erasure.ExprOps

/-!
# Instantiating a bound variable that does not occur

A minor premise of a recursor whose body ignores an induction hypothesis has a binder whose bound
variable does not occur in the body. `bvarFree e j` decides that the loose bound variable `j` does
not occur in `e`. Then `instantiate1' e a j` does not depend on `a` (`inst_bvarFree`), it equals
the lowering of `e` above `j` (`inst_bvarFree_lower`), and lifting the lowered term back gives `e`
(`lift_lowerAbove`).
-/

open Lean

namespace LcnfProof.Keq

/-- The loose bound variable `j` does not occur in `e`. -/
def bvarFree : Expr → Nat → Bool
  | .bvar i, j => i != j
  | .app f a, j => bvarFree f j && bvarFree a j
  | .lam _ t b _, j => bvarFree t j && bvarFree b (j + 1)
  | .forallE _ t b _, j => bvarFree t j && bvarFree b (j + 1)
  | .letE _ t v b _, j => bvarFree t j && bvarFree v j && bvarFree b (j + 1)
  | .mdata _ e, j => bvarFree e j
  | .proj _ _ e, j => bvarFree e j
  | .const .., _ | .sort _, _ | .fvar _, _ | .mvar _, _ | .lit _, _ => true

/-- Lower by one the loose bound variables above `j` (the variable `j` itself is kept). -/
def lowerAbove : Expr → Nat → Expr
  | .bvar i, j => .bvar (if i ≤ j then i else i - 1)
  | .app f a, j => .app (lowerAbove f j) (lowerAbove a j)
  | .lam n t b bi, j => .lam n (lowerAbove t j) (lowerAbove b (j + 1)) bi
  | .forallE n t b bi, j => .forallE n (lowerAbove t j) (lowerAbove b (j + 1)) bi
  | .letE n t v b nd, j => .letE n (lowerAbove t j) (lowerAbove v j) (lowerAbove b (j + 1)) nd
  | .mdata m e, j => .mdata m (lowerAbove e j)
  | .proj S i e, j => .proj S i (lowerAbove e j)
  | e@(.const ..), _ | e@(.sort _), _ | e@(.fvar _), _ | e@(.mvar _), _ | e@(.lit _), _ => e

/-- Instantiating a bound variable that does not occur lowers the variables above it. -/
theorem inst_bvarFree_lower (a : Expr) : ∀ (e : Expr) (j : Nat), bvarFree e j = true →
    e.instantiate1' a j = lowerAbove e j
  | .bvar i, j, h => by
    simp only [bvarFree, bne_iff_ne, ne_eq] at h
    simp only [Expr.instantiate1', lowerAbove]
    by_cases hi : i < j
    · simp [hi, show i ≤ j by omega]
    · simp [hi, h, show ¬ i ≤ j by omega]
  | .app f x, j, h => by
    simp only [bvarFree, Bool.and_eq_true] at h
    simp only [Expr.instantiate1', lowerAbove, inst_bvarFree_lower a f j h.1,
      inst_bvarFree_lower a x j h.2]
  | .lam n t b bi, j, h => by
    simp only [bvarFree, Bool.and_eq_true] at h
    simp only [Expr.instantiate1', lowerAbove, inst_bvarFree_lower a t j h.1,
      inst_bvarFree_lower a b (j + 1) h.2]
  | .forallE n t b bi, j, h => by
    simp only [bvarFree, Bool.and_eq_true] at h
    simp only [Expr.instantiate1', lowerAbove, inst_bvarFree_lower a t j h.1,
      inst_bvarFree_lower a b (j + 1) h.2]
  | .letE n t v b nd, j, h => by
    simp only [bvarFree, Bool.and_eq_true] at h
    simp only [Expr.instantiate1', lowerAbove, inst_bvarFree_lower a t j h.1.1,
      inst_bvarFree_lower a v j h.1.2, inst_bvarFree_lower a b (j + 1) h.2]
  | .mdata m e, j, h => by
    simp only [bvarFree] at h
    simp only [Expr.instantiate1', lowerAbove, inst_bvarFree_lower a e j h]
  | .proj S i e, j, h => by
    simp only [bvarFree] at h
    simp only [Expr.instantiate1', lowerAbove, inst_bvarFree_lower a e j h]
  | .const .., _, _ | .sort _, _, _ | .fvar _, _, _ | .mvar _, _, _ | .lit _, _, _ => rfl

/-- Instantiating a bound variable that does not occur does not depend on the value. -/
theorem inst_bvarFree (a b : Expr) (e : Expr) (j : Nat) (h : bvarFree e j = true) :
    e.instantiate1' a j = e.instantiate1' b j := by
  rw [inst_bvarFree_lower a e j h, inst_bvarFree_lower b e j h]

/-- Lifting the lowered term back over `j` gives the term, when `j` does not occur in it. -/
theorem lift_lowerAbove : ∀ (e : Expr) (j : Nat), bvarFree e j = true →
    (lowerAbove e j).liftLooseBVars' j 1 = e
  | .bvar i, j, h => by
    simp only [bvarFree, bne_iff_ne, ne_eq] at h
    simp only [lowerAbove, Expr.liftLooseBVars']
    by_cases hi : i < j
    · simp [hi, show i ≤ j by omega]
    · have : ¬ i ≤ j := by omega
      simp only [this, ite_false, show ¬ i - 1 < j by omega, Expr.bvar.injEq]
      omega
  | .app f x, j, h => by
    simp only [bvarFree, Bool.and_eq_true] at h
    simp only [lowerAbove, Expr.liftLooseBVars', lift_lowerAbove f j h.1,
      lift_lowerAbove x j h.2]
  | .lam n t b bi, j, h => by
    simp only [bvarFree, Bool.and_eq_true] at h
    simp only [lowerAbove, Expr.liftLooseBVars', lift_lowerAbove t j h.1,
      lift_lowerAbove b (j + 1) h.2]
  | .forallE n t b bi, j, h => by
    simp only [bvarFree, Bool.and_eq_true] at h
    simp only [lowerAbove, Expr.liftLooseBVars', lift_lowerAbove t j h.1,
      lift_lowerAbove b (j + 1) h.2]
  | .letE n t v b nd, j, h => by
    simp only [bvarFree, Bool.and_eq_true] at h
    simp only [lowerAbove, Expr.liftLooseBVars', lift_lowerAbove t j h.1.1,
      lift_lowerAbove v j h.1.2, lift_lowerAbove b (j + 1) h.2]
  | .mdata m e, j, h => by
    simp only [bvarFree] at h
    simp only [lowerAbove, Expr.liftLooseBVars', lift_lowerAbove e j h]
  | .proj S i e, j, h => by
    simp only [bvarFree] at h
    simp only [lowerAbove, Expr.liftLooseBVars', lift_lowerAbove e j h]
  | .const .., _, _ | .sort _, _, _ | .fvar _, _, _ | .mvar _, _, _ | .lit _, _, _ => rfl

/-- A term lifted by one over `s` does not contain the variable `s`. -/
theorem bvarFree_lift : ∀ (e : Expr) (s : Nat), bvarFree (e.liftLooseBVars' s 1) s = true
  | .bvar i, s => by
    simp only [Expr.liftLooseBVars', bvarFree, bne_iff_ne, ne_eq]
    split <;> omega
  | .app f x, s => by
    simp only [Expr.liftLooseBVars', bvarFree, bvarFree_lift f s, bvarFree_lift x s,
      Bool.and_self]
  | .lam n t b bi, s => by
    simp only [Expr.liftLooseBVars', bvarFree, bvarFree_lift t s,
      bvarFree_lift b (s + 1), Bool.and_self]
  | .forallE n t b bi, s => by
    simp only [Expr.liftLooseBVars', bvarFree, bvarFree_lift t s,
      bvarFree_lift b (s + 1), Bool.and_self]
  | .letE n t v b nd, s => by
    simp only [Expr.liftLooseBVars', bvarFree, bvarFree_lift t s, bvarFree_lift v s,
      bvarFree_lift b (s + 1), Bool.and_self]
  | .mdata m e, s => by
    simp only [Expr.liftLooseBVars', bvarFree, bvarFree_lift e s]
  | .proj S i e, s => by
    simp only [Expr.liftLooseBVars', bvarFree, bvarFree_lift e s]
  | .const .., _ | .sort _, _ | .fvar _, _ | .mvar _, _
  | .lit _, _ => rfl

end LcnfProof.Keq
