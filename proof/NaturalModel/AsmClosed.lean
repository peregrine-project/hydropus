import NaturalModel.AsmCor
import NaturalModel.AsmRecr

open Metalean.OldSet

/-!
# Closed terms realised by their erasure, as a hypothesis

`AClosed ρ ε Ep E`: every closed term typed in `E` is realised by its erasure `er Ep t` in the
assembly model. The composed erasure theorems use the realizability of the assembly model only
through this property (at the main term and at the bound values of a `let`-context). It follows
from `AOpen` (`AOpen.aclosed`, by `asm_closed`) and from the components
`AOpenK`, `AQuot`, `ACtor`, `ARecr` (`aclosed_of_r`, by `asm_fundamental_r`).

`AOpen` asks for more: each of its fields has two-sided premises `Mot Γ e₁ e₂ T` (both sides
realised, no equality of their denotations) and concludes the second side at the first side's
type. For `recr` with the majors `B.t` and `B.f` of a two-constructor block, the motive
`fun b => B.rec B (B → B) b` (a large elimination) and the minors `B.t`, `fun x => x`, the second
side evaluates to the λ of the minor of `B.f` and has to be realised at `B`, whose realizers in
the assembly model are constructor values (this argument is not formalised). `AClosed` has no such field.
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem
open NaturalModel.SetModel.Real

universe u

variable {ρ : RParams} {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {Ep : ErParams ζ} {E : Env ζ}

variable (ρ ε Ep E) in
/-- **Closed typed terms are realised by their erasure.** -/
def AClosed : Prop :=
  ∀ {t A : Expr ζ 0 0}, E[.nil] ⊢ t : A → CompF ρ (aden ρ ε ![] A) (aden ρ ε ![] t) (er Ep t)

/-- `AOpen` gives `AClosed`. -/
theorem AOpen.aclosed (hrule : ZRules (asmZ ρ) E ε ![]) (hE : EnvWF E) (hc : Ep.Closed)
    (O : AOpen ρ ε Ep E) : AClosed ρ ε Ep E :=
  fun ht => asm_closed hrule hE hc O ht

/-- The components give `AClosed`. -/
theorem aclosed_of_r (hrule : ZRules (asmZ ρ) E ε ![]) (hE : EnvWF E) (hc : Ep.Closed)
    (O : AOpenK ρ ε Ep E) (Q : AQuot ρ ε E) (C : ACtor ρ ε Ep E) (R : ARecr ρ ε Ep E) :
    AClosed ρ ε Ep E :=
  fun ht => (asm_fundamental_r hrule hE hc O Q C R ht).1 ![] zctx_nil List.nil ctxR_nil

end NaturalModel.Asm
