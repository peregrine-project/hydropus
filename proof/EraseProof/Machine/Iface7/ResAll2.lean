import EraseProof.Machine.Iface7.ResRec

/-!
# The result frame for `noLimbs` from the `casesOn` and recursor sub-arms

`ResIn.visitExpr_allN2`: every run of `visitExpr` returns a term without a λ named `limbs` and
keeps `NoLimbsI` when `visitCases` and `visitRec` do (the constructor sub-arm is
`ResIn.visitConstructorNL`, the constant step `ResIn.visitConstNLM`).
`ResIn.visitExpr_allN1`: the same with the recursor sub-arm proved (`ResIn.visitRecNL`), so that only
`visitCases` is a premise. `noLimbsProg_of_cases`: under this premise the output of the eraser has
no λ named `limbs`, neither in the main term nor in a stored body, without a bound on the literals.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat Middle.LBoxNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface5
  EraseProof.Machine.Iface6 EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame

section
variable {pc : PureCtx}

theorem ResIn.visitConstructor_zero {C : TravCtx → Prop} {I : ErasureState → Prop}
    {P : LBTerm → Prop} {c : Name} {args : Array Lean.Expr} :
    ResIn pc C I P (Erasure.visitConstructor (m := PureM) 0 c args) := by
  rw [Erasure.visitConstructor]
  exact ResIn.throwM _

/-- **The fuel induction of the result frame for `noLimbs` with two sub-arms left**:
`visitCases` and `visitRec`. Counterpart: none. -/
theorem ResIn.visitExpr_allN2 {cfg : ErasureConfig} {σ : EvalEnv} (hnat : cfg.nat = .machine)
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hcases : ∀ m, (∀ j ≤ m, ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI
        (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) → ∀ ci args,
      ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitCases (m := PureM) m ci args))
    (hrec : ∀ m, (∀ j ≤ m, ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI
        (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) → ∀ r e,
      ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitRec (m := PureM) m r e)) :
    ∀ n x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (visitExpr (m := PureM) n x) := by
  refine ResIn.visitExpr_allN3 hnat hdecls hirr hext hnd hcases ?_ hrec
  intro m ih c args
  cases m with
  | zero => exact ResIn.visitConstructor_zero
  | succ k =>
    refine ResIn.visitConstructorNL (fun t args ht => ?_) (fun l => ?_)
      (fun c us => ResIn.visitConstNLM fun i hi => ih i (by omega))
    · cases k with
      | zero => exact ResIn.visitAppArgs_zero
      | succ i => exact ResIn.visitAppArgs ht fun a _ => ih i (by omega) a
    · cases k with
      | zero => exact ResIn.visitLiteral_zero
      | succ i => exact ResIn.visitLiteral hnat fun n => ih i (by omega) _

end

/-- **`noLimbsProg` of the eraser's output from the `casesOn` and recursor sub-arms**: the
eighth conjunct of `TravMRStatementFN` without the literal bound. Counterpart: none. -/
theorem noLimbsProg_of_casesRec {decls : List ConstantInfo} {view : EnvView}
    {cfg : ErasureConfig} {e : Lean.Expr} (hm : cfg.nat = .machine)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false)
    (hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hcases : ∀ m, (∀ j ≤ m, ∀ x, ResIn ⟨decls, view⟩ (fun tc => tc.config = cfg) NoLimbsI
        (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) → ∀ ci args,
      ResIn ⟨decls, view⟩ (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitCases (m := PureM) m ci args))
    (hrec : ∀ m, (∀ j ≤ m, ∀ x, ResIn ⟨decls, view⟩ (fun tc => tc.config = cfg) NoLimbsI
        (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) → ∀ r e,
      ResIn ⟨decls, view⟩ (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitRec (m := PureM) m r e)) :
    ∀ (lenv : GlobalDeclarations) (tb : LBTerm) (inl : List Kername),
      erasePureD view cfg decls e = .ok (.untyped lenv (some tb), inl) →
      noLimbsProg (lenv, tb) = true := by
  intro lenv tb inl hrun
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hd, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hres := ResIn.visitExpr_allN2 (pc := ⟨decls, view⟩) (σ := evalEnvOf view cfg decls) hm rfl
    hirr hext hnd hcases hrec travFuel e _ _ _ _ _ _ rfl
    (noLimbsI_declare_empty hirr hext hnd u st₁ ps₁ hd) hvis
  unfold NoLimbsI at hres
  simp [noLimbsProg, hres.1, hres.2]

section
variable {pc : PureCtx}

theorem ResIn.visitRec_zero {C : TravCtx → Prop} {I : ErasureState → Prop} {P : LBTerm → Prop}
    {r : RecursorVal} {e : Lean.Expr} :
    ResIn pc C I P (Erasure.visitRec (m := PureM) 0 r e) := by
  rw [Erasure.visitRec]
  exact ResIn.throwM _

/-- **The fuel induction of the result frame for `noLimbs` with one sub-arm left**: `visitCases`.
Counterpart: none. -/
theorem ResIn.visitExpr_allN1 {cfg : ErasureConfig} {σ : EvalEnv} (hnat : cfg.nat = .machine)
    (hdecls : pc.decls = σ.decls) (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl σ.decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      pc.view.isExtern cn = false)
    (hnd : ∀ n iv, findConst pc.decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hcases : ∀ m, (∀ j ≤ m, ∀ x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI
        (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) → ∀ ci args,
      ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitCases (m := PureM) m ci args)) :
    ∀ n x, ResIn pc (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
      (visitExpr (m := PureM) n x) := by
  refine ResIn.visitExpr_allN2 hnat hdecls hirr hext hnd hcases ?_
  intro m ih r e
  cases m with
  | zero => exact ResIn.visitRec_zero
  | succ k =>
    refine ResIn.visitRecNL (ih k (by omega)) (fun t args ht => ?_)
      (fun c us => ResIn.visitConstNLM fun i hi => ih i (by omega))
    cases k with
    | zero => exact ResIn.visitAppArgs_zero
    | succ i => exact ResIn.visitAppArgs ht fun a _ => ih i (by omega) a

end

/-- **`noLimbsProg` of the eraser's output from the `casesOn` sub-arm**, without a bound on
the literals: the fact about `visitCases` is a premise. Counterpart: none. -/
theorem noLimbsProg_of_cases {decls : List ConstantInfo} {view : EnvView}
    {cfg : ErasureConfig} {e : Lean.Expr} (hm : cfg.nat = .machine)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false)
    (hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup)
    (hcases : ∀ m, (∀ j ≤ m, ∀ x, ResIn ⟨decls, view⟩ (fun tc => tc.config = cfg) NoLimbsI
        (fun r => noLimbs r = true) (visitExpr (m := PureM) j x)) → ∀ ci args,
      ResIn ⟨decls, view⟩ (fun tc => tc.config = cfg) NoLimbsI (fun r => noLimbs r = true)
        (Erasure.visitCases (m := PureM) m ci args)) :
    ∀ (lenv : GlobalDeclarations) (tb : LBTerm) (inl : List Kername),
      erasePureD view cfg decls e = .ok (.untyped lenv (some tb), inl) →
      noLimbsProg (lenv, tb) = true := by
  intro lenv tb inl hrun
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hd, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hres := ResIn.visitExpr_allN1 (pc := ⟨decls, view⟩) (σ := evalEnvOf view cfg decls) hm rfl
    hirr hext hnd hcases travFuel e _ _ _ _ _ _ rfl
    (noLimbsI_declare_empty hirr hext hnd u st₁ ps₁ hd) hvis
  unfold NoLimbsI at hres
  simp [noLimbsProg, hres.1, hres.2]

end EraseProof.Machine.Iface7
