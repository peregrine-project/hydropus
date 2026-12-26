import Middle.Contract.SimStmt

/-!
# Case `pg_apply_1` of the main simulation

The call of the runtime's closure application `pg_apply_1` at fuel `j < n`, from the induction
hypothesis for the companions at `j` (`pg_apply_1_total`). The proof is that of the local fact `hap`
in `knot2CE` (`PureVeir/Proof/KnotRt.lean`).
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof Lean Lean.Compiler.LCNF

namespace Middle.Contract

variable {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc} {E : CallOracle}

/-- **`pg_apply_1`**: from the simulation below `n`, the model's `pg_apply_1` meets `ApplySpec`
at every fuel below `n`. -/
theorem sim_case_apply (H : KnotHyp T R Pg fns E) {n : Nat}
    (ih : ∀ j, j < n → SimAt T R Pg fns E j) :
    ∀ k j, j < n → ApplySpec R Pg (knotCall2CE T R Pg E fns k) j := by
  obtain ⟨pa, hT⟩ := H.ptr
  obtain ⟨sg16, hT16⟩ := H.int 16
  intro k j hj m f us v w c x hinv hc hx hlt hP hsrc
  have hne : sym "pg_apply_1" ≠ sym "pg_alloc" := fun h => by
    have := sym_inj h; simp at this
  cases k with
  | zero => exact .inl ⟨none, by simp [knotCall2CE, hne]⟩
  | succ k =>
    simp only [knotCall2CE, hne, ite_false, ite_true]
    have har : R.arity f < 2 ^ 16 := H.ar16 f _ hP
    refine OkOrFail.check ((pg_apply_1_total hT16 hT hinv hc hx hlt har hP ((ih j hj).2 k f) hsrc).mono
      fun r ⟨he, hi, q, hq, hr⟩ => ⟨he, hi, .addr (.val q), hq, hr⟩) ?_
    rintro ⟨m', rs⟩ ⟨-, -, rv, hrs, hrv⟩
    simp only at hrs; subst hrs
    obtain ⟨p, rfl⟩ := rv_obj_addr hrv
    exact rsConform_addr hT p

end Middle.Contract
