/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Syntax.Structure.Projection
public import MetaleanExt.Compat.Syntax.Structure
public import Metalean.Syntax.Structure
import Metalean.Syntax.Substitution

/-!
`IsStructure.projTypeWith_subst` and `IsStructure.projType_eq_projTypeWith` of the earlier
`Syntax/Structure/Projection.lean`.
-/

@[expose] public section

namespace Metalean.Inductive

variable {ζ : Sigs} {ℓ n m : Nat} {ι : IndSig}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {I : Inductive ζ ι}
  (h : I.IsStructure s c)
  (η : Head ζ (.inductive ι))
  (ls : Fin ι.nlevels → Level ℓ)
  (ps : Fin ι.nparams → Expr ζ ℓ n)
  (ms : Fin ι.nsorts → Expr ζ ℓ n)
  (f : Fin (ι.ctors s c).nfields)
  (maj : Expr ζ ℓ n)
  (σ : Subst ζ ℓ n m)
  (cut : Nat)

@[simp] theorem IsStructure.projTypeWith_subst
    (previous : Fin f.val → Expr ζ ℓ n)
    (σ : Subst ζ ℓ n m) :
    (projTypeWith I ls ps f previous).subst σ =
      projTypeWith I ls (fun param => (ps param).subst σ)
        f fun prior => (previous prior).subst σ := by
  simp [projTypeWith]

include h

theorem IsStructure.projType_eq_projTypeWith :
    h.projType η ls ps f maj =
      projTypeWith I ls ps f fun prior =>
        h.projTerm η ls ps (prior.castLE f.isLt.le) maj := by
  rw [projType, projection]
  rfl

end Metalean.Inductive

