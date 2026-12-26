import EraseProof.Machine.DriveMA

/-!
# The fields of constructor values of the corrected rules

`shapeM_of_valueMA`: a value (`ValueMA`) that is a special spine has the shape of a constructor or
`Quot.mk` value (the argument of `valueSpecialA`, for any value). `fieldsShapeMA_of_eval`: the
fields of a constructor value of `SrcEvalMA` have that shape and evaluate to themselves only, the
first two conditions of `FieldOKMA` for `driveMA`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine

variable {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop}

/-- A value that is a special spine has the shape of a constructor or `Quot.mk` value. -/
theorem shapeM_of_valueMA (hT : TableOK σ) {v : Lean.Expr} (hv : ValueMA σ v)
    (hs : SpecialSpine σ v) : ShapeM σ v := by
  obtain ⟨c, us, hc, hsp⟩ := hs
  have hna := specialArity_of_specialSpine hsp
  cases hv with
  | ctor hC _ hlen => exact .inl ⟨_, _, _, _, rfl, hC, hlen⟩
  | quotMk hC hk => exact .inr ⟨_, _, _, _, _, _, rfl, hC, hk⟩
  | spine hsp' =>
    obtain ⟨c', us', hc', hat⟩ := RelInst.atomSpine_head hsp'
    rw [hc] at hc'; cases hc'
    exact absurd (SimIota.isAtom_spec hat).2 hna
  | propProj hp =>
    obtain ⟨S, i, e₀, he⟩ := RelInst.propProj_head hp
    rw [hc] at he; cases he
  | decPf hp =>
    obtain ⟨S, i, e₀, he⟩ := hp.head
    rw [hc] at he; cases he
  | table hk _ =>
    rw [SrcDefeq.getAppFn_mkAppN_const] at hc; cases hc
    exact absurd (hT.noArity _ _ hk) hna
  | lam | sort | forallE | lit => simp [Lean.Expr.getAppFn] at hc

/-- The fields of a constructor value of `SrcEvalMA` have the shape of `valueSpecialA` and evaluate
to themselves only. -/
theorem fieldsShapeMA_of_eval (hT : TableOK σ) {m mv : Lean.Expr} {T : Name} {i : Nat}
    {fs : List Lean.Expr} (hm : SrcEvalMA σ C m mv) (hcv : CtorValue σ T mv i fs) :
    ∀ f ∈ fs, (SpecialSpine σ f → ShapeM σ f) ∧ FixedMA σ C f := fun f hf =>
  let h := fieldsMA_of_eval hT hm hcv f hf
  ⟨shapeM_of_valueMA hT h.1, h.2⟩

end EraseProof.Machine
