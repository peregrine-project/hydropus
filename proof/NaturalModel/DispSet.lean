import NaturalModel.Disp
import NaturalModel.SetModel
import MetaleanExt.Compat.OldSet.SetSemantics.Soundness

open Metalean.OldSet

/-!
# Displayed interpretations of Metalean's syntax over the set model

A display `D` over `setModel` is applied to Metalean's syntax through a displayed interpretation
(`DispInterp`): displayed valuations of contexts (`ctx`) and displayed types of the denotations of
type expressions (`ty`). The interpretation is a parameter: its compatibility with the displayed
type formers is not stated here.
-/

namespace NaturalModel.SetModel

open Metalean ZFSet

universe u v

variable {ζ : Sigs}

/-- A displayed interpretation of Metalean's contexts and type expressions over the set model. -/
structure DispInterp (D : LeanModel.Disp.{u + 1, v} setModel.{u}) (ε : Atom ζ 0 → ZFSet.{u}) where
  /-- Displayed valuations of a context. -/
  ctx : {n : Nat} → Ctx ζ 0 0 n → (Fin n → ZFSet.{u}) → Type v
  /-- Displayed types of the denotation of a type expression. -/
  ty : {n : Nat} → (Γ : Ctx ζ 0 0 n) → (γ : Fin n → ZFSet.{u}) → ctx Γ γ → (A : Expr ζ 0 n) →
    (ℓ : Nat) → (h : ε[![]; γ]⟦A⟧ ∈ S_ ℓ) → D.Ty (ℓ := ℓ) ⟨_, h⟩

/-- **The fundamental lemma** of a display for Metalean derivations: every derivable typing
judgement has a displayed element over the denotation of the term (a choice of displayed
elements, as a proposition: `Nonempty` of the dependent function). -/
def FundamentalLemma {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}} (hdecl : SemDecls E ε ![])
    (hrule : SemDeclRules E ε ![]) (hE : EnvWF E) (D : LeanModel.Disp.{u + 1, v} setModel.{u})
    (I : DispInterp D ε) : Prop :=
  Nonempty <| ∀ {n : Nat} (Γ : Ctx ζ 0 0 n) (t A : Expr ζ 0 n) (l : Level 0)
    (hA : E[Γ] ⊢ A : .sort l) (ht : E[Γ] ⊢ t : A) (γ : Fin n → ZFSet.{u})
    (hγ : ε[![]] ⊨ γ : Γ) (γd : I.ctx Γ γ),
    D.Tm (I.ty Γ γ γd A (l.eval ![]) (soundness hdecl hrule hE hA γ hγ).mem)
      (⟨ε[![]; γ]⟦t⟧, (soundness hdecl hrule hE ht γ hγ).mem⟩ :
        ↥(ε[![]; γ]⟦A⟧))

/-- The trivial interpretation for the trivial display. -/
def trivialInterp (ε : Atom ζ 0 → ZFSet.{u}) :
    DispInterp (LeanModel.trivialDisp.{u + 1, v} setModel.{u}) ε where
  ctx _ _ := PUnit
  ty _ _ _ _ _ _ := PUnit.unit

/-- The fundamental lemma holds for the trivial display. -/
theorem trivial_fundamental {E : Env ζ} {ε : Atom ζ 0 → ZFSet.{u}} (hdecl : SemDecls E ε ![])
    (hrule : SemDeclRules E ε ![]) (hE : EnvWF E) :
    FundamentalLemma hdecl hrule hE (LeanModel.trivialDisp.{u + 1, v} setModel.{u})
      (trivialInterp ε) :=
  ⟨fun _ _ _ _ _ _ _ _ _ => PUnit.unit⟩

end NaturalModel.SetModel
