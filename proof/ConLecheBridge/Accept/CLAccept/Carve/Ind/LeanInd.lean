import CLAccept.Carve.Ind.Adequacy
import CLAccept.Carve.Ind.HeadMap
import CLAccept.Carve.MathlibBase

/-!
# Inductive blocks in the acceptance fold: auxiliary lemmas

The declarations of this module are stated in con-leche's and Metalean's terms: `names`,
`extendBinds_ne`.
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Expr Defeq IsType EnvWF Level Inductive IndSig)
open CategoryTheory

variable {ζ : Sigs}

/-! ## Heads along a signature prefix -/

/-! ## The binding along a definition step -/

/-- The new binding at an old name. -/
theorem extendBinds_ne {B' : CBinds ζ} {c c' : Lean.Name} {nl : Nat} (hne : c' ≠ c) :
    (extendBinds B' (ConLeche.Name.ofLeanName c) nl).const (ConLeche.Name.ofLeanName c') =
      (B'.const (ConLeche.Name.ofLeanName c')).map (CHead.map (.step .refl)) := by
  have : ConLeche.Name.ofLeanName c' ≠ ConLeche.Name.ofLeanName c :=
    fun h => hne (ofLeanName_injective h)
  simp only [extendBinds, ite_eq_right this, CBinds.map]

/-! ## The fold with the invariant -/

end CLAccept
