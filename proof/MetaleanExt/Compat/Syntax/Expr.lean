module

public import Metalean.Syntax.Expr

/-!
# Compatibility: `Expr.isVar`

The variable test of the earlier kernel (`Metalean/Syntax/Expr.lean`), with its earlier
definition and lemma.
-/

@[expose] public section

namespace Metalean.Expr

variable {ζ : Sigs} {ℓ n : Nat}

def isVar : Expr ζ ℓ n → Option Nat
  | .var v => some v.val
  | _ => none

theorem eq_var_of_isVar (e : Expr ζ ℓ n) (v : Fin n)
    (h : e.isVar = some v.val) :
    e = .var v := by
  cases e <;> simp! at h
  rename_i actual
  congr 1
  exact Fin.ext h

open CategoryTheory in
/-- `isVar` is invariant under the signature maps (a variable maps to itself). -/
@[simp] theorem isVar_map {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) (e : Expr ζ ℓ n) :
    (e.map pre).isVar = e.isVar := by
  cases e <;> rfl

end Metalean.Expr
