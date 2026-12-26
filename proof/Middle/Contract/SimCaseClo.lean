import Middle.Contract.SimStmt

/-!
# Case companion of the main simulation

The call of a companion `f._clo` (the code of a closure: unpack the fixed arguments and call
`f`) at fuel `n`, from the declaration case at `n` (`clo_run`). The proof is the last part of
`knot2CE` (`PureVeir/Proof/KnotRt.lean:733`).
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof Lean Lean.Compiler.LCNF

namespace Middle.Contract

variable {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc} {E : CallOracle}

/-- **A companion**: from the declarations at fuel `n`, every companion meets `CloSpecT` at
`n`. -/
theorem sim_case_clo (H : KnotHyp T R Pg fns E) {n : Nat} (hA : SimDeclAt T R Pg fns E n) :
    ∀ k f, CloSpecT R Pg (knotCall2CE T R Pg E fns k) f n := by
  obtain ⟨pa, hT⟩ := H.ptr
  intro k f m₀ arr vs w hinv hl hargs hcd
  have hdp := callDecl_decl_or_prim hcd
  have ⟨hn1, hn2⟩ := H.linked.cloNot f hdp
  suffices h : OkOrFail (knotCall2CE T R Pg E fns k (R.cloSym f) #[.addr (.val arr)] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ p, r.2 = #[.addr (.val p)] ∧
        RObj R r.1 w p.address.toNat by
    refine ⟨h.noUB, fun m₁ rs hr => ?_⟩
    rcases h with ⟨op, hf⟩ | ⟨a, ha, hq⟩
    · rw [hr] at hf; cases hf
    · rw [hr] at ha; cases ha; exact hq
  cases k with
  | zero => exact .inl ⟨none, by simp [knotCall2CE, hn1]⟩
  | succ k =>
    simp only [knotCall2CE, hn1, hn2, ite_false]
    split
    · rename_i fn hfn
      obtain ⟨d, hd, hsig, ms, ms', hc⟩ := H.linked.clo f fn hdp hfn
      split
      · have hp : Pg.arity? f = some d.params.size := by simp [IProg.arity?, hd]
        have hlen : vs.length = d.params.size := by rw [hl, H.arity f _ hp]
        have hcs : CallSpec R Pg (knotCall2CE T R Pg E fns k) f n :=
          callSpec_of_T hsig (hA k f d _ _ (SigT.of_obj hsig))
        refine OkOrFail.check (clo_run hT hsig hc hinv hlen hargs hcs hcd k) ?_
        rintro ⟨m', rs⟩ ⟨-, -, p, hrs, -⟩
        simp only at hrs; subst hrs
        rw [compileClo_ret hc]; exact rsConform_addr hT p
      · exact .inl ⟨none, rfl⟩
    · exact .inl ⟨none, rtCall_none (H.cloNames f hdp)⟩

end Middle.Contract
