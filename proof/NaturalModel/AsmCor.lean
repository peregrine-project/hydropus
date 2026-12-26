import NaturalModel.AsmFund
import EraseProof.BErase.Defs

open Metalean.OldSet

/-!
# Closed terms: corollaries from the assembly model

`asm_closed`: the erasure of a closed term `t : A` evaluates, and every result is a closed final
realizer of `⟦t⟧` at `⟦A⟧` in the assembly model. The first-order corollaries
(`asm_closed_firstorder`, `asm_closed_foErase`) need no interpretation of type expressions:
the realizers of a closed type are those of its denotation in the assembly model. The value relation is the one of
the #erase development, with the denotation taken in the assembly model (`AFoValRel`).
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem
open NaturalModel.SetModel.Real

universe u

variable {ρ : RParams} {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {Ep : ErParams ζ} {E : Env ζ}
  (hrule : ZRules (asmZ ρ) E ε ![]) (hE : EnvWF E)
include hrule hE

omit hrule hE in
theorem ctxR_nil : CtxR ρ ε .nil ![] List.nil := ⟨rfl, by simp, fun v => v.elim0⟩

omit hrule hE in
theorem zctx_nil : ZCtx (asmZ ρ) ε ![] ![] (.nil : Ctx ζ 0 0 0) := fun v => v.elim0

/-- **Closed terms are realised by their erasure.** -/
theorem asm_closed (hc : Ep.Closed) (O : AOpen ρ ε Ep E) {t A : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : A) : CompF ρ (aden ρ ε ![] A) (aden ρ ε ![] t) (er Ep t) :=
  asm_fundamental_typing hrule hE hc O ht ![] zctx_nil List.nil ctxR_nil

/-- **The first-order corollary.** If the realizers of the closed type `A` in the assembly model
are related by `FoRel`, the erasure of `t : A` evaluates and each value is related to `⟦t⟧`. -/
theorem asm_closed_firstorder (hc : Ep.Closed) (O : AOpen ρ ε Ep E) {t A : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : A) (FoRel : ZFSet.{u} → LBTerm → Prop)
    (hrel : ∀ z w, RelZ (aden ρ ε ![] A) z w → FoRel z w) :
    (∃ w, Ev ρ (er Ep t) w) ∧ ∀ w, Ev ρ (er Ep t) w → FoRel (aden ρ ε ![] t) w := by
  obtain ⟨h1, h2⟩ := asm_closed hrule hE hc O ht
  exact ⟨h1, fun w hw => hrel _ _ (h2 w hw).2.2⟩

omit hrule hE in
/-- The value relation of the #erase development at first-order types, with the denotation in
the assembly model: `w` is the structural erasure of a first-order source value whose Metalean
translation denotes `z`. -/
def AFoValRel (ρ : RParams) (σ : EvalEnv) (E : Env ζ) (B : Binds ζ) (ε : Atom ζ 0 → ZFSet.{u})
    (z : ZFSet.{u}) (w : LBTerm) : Prop :=
  ∃ (v : Lean.Expr) (tv : Expr ζ 0 0), FirstOrderValue σ v ∧ TrM0 E B v tv ∧
    aden ρ ε ![] tv = z ∧ w = foErase σ v List.nil

/-- **The first-order corollary with the #erase value relation.** -/
theorem asm_closed_foErase (hc : Ep.Closed) (O : AOpen ρ ε Ep E) {t A : Expr ζ 0 0}
    (ht : E[.nil] ⊢ t : A) (σ : EvalEnv) (B : Binds ζ)
    (hrel : ∀ z w, RelZ (aden ρ ε ![] A) z w → AFoValRel ρ σ E B ε z w) :
    (∃ w, Ev ρ (er Ep t) w) ∧ ∀ w, Ev ρ (er Ep t) w →
      ∃ (v : Lean.Expr) (tv : Expr ζ 0 0), FirstOrderValue σ v ∧ TrM0 E B v tv ∧
        aden ρ ε ![] tv = aden ρ ε ![] t ∧ w = foErase σ v List.nil :=
  asm_closed_firstorder hrule hE hc O ht (AFoValRel ρ σ E B ε) hrel

end NaturalModel.Asm
