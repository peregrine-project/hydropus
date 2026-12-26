import CLAccept.Carve.Ind.Heads
import CLAccept.Carve.MathlibBase

/-!
# The inductive heads along a signature prefix

`CHead.ext_nl` and `indHead_map'`, moved here from `Ind/LeanInd.lean` so that
the acceptance fold (`Ind/Program.lean`) reaches them without importing the Lean-level target.
-/

namespace CLAccept

open Metalean (Sigs Head Expr Level Inductive IndSig)
open CategoryTheory

variable {ζ : Sigs}

theorem CHead.ext_nl {nl : Nat} {t₁ t₂ : ∀ {ℓ : Nat}, (Fin nl → Level ℓ) → Expr ζ ℓ 0}
    {p₁ p₂} (h : ∀ {ℓ : Nat} (ls : Fin nl → Level ℓ), t₁ ls = t₂ ls) :
    (CHead.mk nl t₁ p₁ : CHead ζ) = CHead.mk nl t₂ p₂ := by
  have : @t₁ = @t₂ := by funext ℓ ls; exact h ls
  subst this; rfl

theorem indHead_map' {ζ₂ : Sigs} (pre : ζ ⟶ ζ₂) {ι : IndSig} (I : Inductive ζ ι)
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) :
    (indHead I η s).map pre = indHead (I.map pre) (η.map pre) s :=
  CHead.ext_nl fun ls => CLStandalone.EP.indTerm_map pre I η s ls

end CLAccept
