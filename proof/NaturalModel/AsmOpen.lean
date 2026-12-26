import NaturalModel.AsmCor
import NaturalModel.AsmElim

open Metalean.OldSet

/-!
# Open cases: constants defined by a body

`ar_const_def`: a definition whose erasure is the erasure of its body (`Ep.cst η = er (body)`) is
realised at its type in every context, when its body is realised in the empty context. The
denotation of the constant is that of its body by the δ-rule of `ZRules`. This is the step of the
induction over the environment for definitions; axioms and opaque constants (`Classical.choice`
among them) have no body and are excluded.
-/

namespace NaturalModel.Asm

open Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem
open NaturalModel.SetModel.Real

universe u

variable {ρ : RParams} {ζ : Sigs} {ε : Atom ζ 0 → ZFSet.{u}} {Ep : ErParams ζ} {E : Env ζ}

/-- **Definitions are realised by the erasure of their body.** -/
theorem ar_const_def (hrule : ZRules (asmZ ρ) E ε ![]) (hE : EnvWF E) (hc : Ep.Closed)
    {nl : Nat} {η : Head ζ (.const .def nl)} {ls : Fin nl → Level 0}
    (hcst : Ep.cst η = er Ep (E.get η).defValue{ls})
    (hbody : RJ ρ ε Ep .nil (E.get η).defValue{ls} (E.get η).constType{ls})
    {n : Nat} (Γ : Ctx ζ 0 0 n) :
    RJ ρ ε Ep Γ (.const η ls) (E.get η).constType{ls}.wkClosed := by
  intro γ _ σ _
  have hδ := (hrule.delta (n := n) (γ := γ) (η := η) (ls := ls) hE).eq
  have hT : aden ρ ε γ (E.get η).constType{ls}.wkClosed = aden ρ ε ![] (E.get η).constType{ls} :=
    zden_wkClosed _ _
  have hv : aden ρ ε γ (.const η ls) = aden ρ ε ![] (E.get η).defValue{ls} := by
    rw [aden, hδ, zden_wkClosed]
  rw [hT, hv]
  show CompF ρ _ _ (substl σ (Ep.cst η))
  rw [substl_closed _ _ (hc.cst η), hcst]
  exact hbody ![] zctx_nil List.nil ctxR_nil

/-! ## The empty environment

With no declarations the environment's rules and the open cases are vacuous (`Head .nil` is
empty): every closed term of Metalean's type theory without environment (`Sort`, `∀`, `λ`,
application, `let`) is realised by its erasure in the assembly model, unconditionally. -/

theorem zrules_nil (ε : Atom .nil 0 → ZFSet.{u}) : ZRules (asmZ ρ) Env.nil ε ![] where
  decls η := nomatch η
  inductiveRules _ := fun η => nomatch η
  quotientRules _ := fun η => nomatch η
  delta := fun {_ _ _ η} => nomatch η

theorem aopen_nil (ε : Atom .nil 0 → ZFSet.{u}) (Ep : ErParams .nil) : AOpen ρ ε Ep Env.nil where
  const := fun {_ _ _ _ η} => nomatch η
  ctor := fun {_ _ _ η} => nomatch η
  recr := fun {_ _ _ η} => nomatch η
  quotMk := fun {_ _ η} => nomatch η
  quotLift := fun {_ _ η} => nomatch η
  quotInd := fun {_ _ η} => nomatch η

theorem erClosed_nil (Ep : ErParams .nil) : Ep.Closed where
  cst η := nomatch η
  ctor η := nomatch η
  recr η := nomatch η

/-- **Closed terms of the theory without environment are realised by their erasure**, with no
hypothesis. -/
theorem asm_closed_nil (ε : Atom .nil 0 → ZFSet.{u}) (Ep : ErParams .nil) {t A : Expr .nil 0 0}
    (ht : Env.nil[.nil] ⊢ t : A) : CompF ρ (aden ρ ε ![] A) (aden ρ ε ![] t) (er Ep t) :=
  asm_closed (zrules_nil ε) .nil (erClosed_nil Ep) (aopen_nil ε Ep) ht

end NaturalModel.Asm
