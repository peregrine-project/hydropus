import NaturalModel.Struct3.PropExtProg
import NaturalModel.Struct3.LBCount

open Metalean.OldSet

/-!
# The acceptance tests, with the tower as the only hypothesis

The size bound `hΛ` on λ□ terms holds (`LBCount.lift_mk_LBTerm_lt`), so the non-vacuity
theorems hold for every strictly increasing sequence of inaccessibles:

* `accept_nv0`: NV-0 (`B.t`): the erasure evaluates, and every result is a closed final value
  realising `⟦B.t⟧` at `⟦B⟧`; the erasure is `construct iidB 1 []`;
* `accept_propext`: `(fun (h : propextType) => B.t) propext`, whose closure declares `propext`
  and uses it in an erased position: the erasure evaluates to `construct iidB 1 []`, and every
  result realises the value of the program at `⟦B⟧`.
-/

namespace NaturalModel.Struct3.Acceptance

open Metalean Metalean.StructSemantics EraseProof EraseProof.Test.NV1
open NaturalModel.SetModel.Real (Ev)
open NaturalModel.Struct3.NV0 (ρB MB SB H1 Ep1)
open NaturalModel.Struct3.PropExtProg (EQ HQ EpQ tP ηBQ)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

/-- **NV-0**, the tower as the only hypothesis. -/
theorem accept_nv0 :
    erS Ep1 (canonPf E1) Ctx.nil (mT ηB1 : Expr ζ1 0 0) = .construct iidB 1 List.nil ∧
    (∃ w, Ev ρB (erS Ep1 (canonPf E1) Ctx.nil (mT ηB1 : Expr ζ1 0 0)) w) ∧
      ∀ w, Ev ρB (erS Ep1 (canonPf E1) Ctx.nil (mT ηB1 : Expr ζ1 0 0)) w → Val ρB w ∧
        (SB hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))).RelO
          ((MB hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))).decode
            (den E1 (MB hm hi _) (H1 hm hi _) ν0 Ctx.nil (mB ηB1) Fin.elim0))
          (den E1 (MB hm hi _) (H1 hm hi _) ν0 Ctx.nil (mT ηB1) Fin.elim0) w :=
  ⟨NV0.nv0_erase, NV0.nv0_eval hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))⟩

/-- **The program with `propext` in an erased position**, the tower as the only hypothesis. -/
theorem accept_propext :
    Ev ρB (erS EpQ (canonPf EQ) Ctx.nil tP) (.construct iidB 1 List.nil) ∧
      ∀ w, Ev ρB (erS EpQ (canonPf EQ) Ctx.nil tP) w → Val ρB w ∧
        (SB hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))).RelO
          ((MB hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))).decode
            (den EQ (MB hm hi _) (HQ hm hi _) ν0 Ctx.nil (mB ηBQ) Fin.elim0))
          (den EQ (MB hm hi _) (HQ hm hi _) ν0 Ctx.nil tP Fin.elim0) w :=
  PropExtProg.prog_eval hm hi (LBCount.lift_mk_LBTerm_lt (hi 0))

end NaturalModel.Struct3.Acceptance
