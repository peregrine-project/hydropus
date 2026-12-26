import CLAccept.Carve.G3.Thm
import CLAccept.Carve.Ind.LeanInd
import CLAccept.Carve.MathlibBase

/-!
# Theorems in the chain (the Lean side)

The bindings' agreement (`BindsCorr`, `BindsCorrI`) and the name correspondence (`NameCorr`)
along a constant of any kind (`extendBindsK`; group 1's and the lemmas are stated for
definitions, `extendBinds`), and the con-leche reading of a Lean theorem (`convThm`).
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Expr Defeq IsType)
open CategoryTheory

variable {ζ : Sigs}

theorem extendBindsK_ne {B' : CBinds ζ} {c c' : Lean.Name} {k : ConstKind} {nl : Nat}
    (hne : c' ≠ c) :
    (extendBindsK B' (ConLeche.Name.ofLeanName c) k nl).const (ConLeche.Name.ofLeanName c') =
      (B'.const (ConLeche.Name.ofLeanName c')).map (CHead.map (.step .refl)) := by
  have : ConLeche.Name.ofLeanName c' ≠ ConLeche.Name.ofLeanName c :=
    fun h => hne (ofLeanName_injective h)
  simp only [extendBindsK, ite_eq_right this, CBinds.map]

end CLAccept
