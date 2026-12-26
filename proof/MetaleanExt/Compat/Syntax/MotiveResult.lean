/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Inductive.Recursor

/-!
# Compatibility: `Inductive.motiveResult` along signature morphisms

The earlier tree's `Inductive.motiveResult_map`: the result type of a recursor commutes with a
signature morphism, as `Inductive.motiveResult_subst` does with a substitution.
-/

@[expose] public section

namespace Metalean

open CategoryTheory

variable {ζ₁ ζ₂ : Sigs} {ℓ n k : Nat}

@[simp] theorem Inductive.motiveResult_map (motive : Expr ζ₁ ℓ n) (is : Fin k → Expr ζ₁ ℓ n)
    (maj : Expr ζ₁ ℓ n) (pre : ζ₁ ⟶ ζ₂) :
    (Inductive.motiveResult motive is maj).map pre =
      Inductive.motiveResult (motive.map pre) (fun i => (is i).map pre) (maj.map pre) := by
  simp [Inductive.motiveResult]

end Metalean
