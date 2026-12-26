import EraseProof.Machine.Trav.M.CasesCase

/-!
# The `casesOn` step of the `.machine` induction

`casesSatSpecM_of`: the copy of `Core/StepsAssemble.lean`'s `casesSatSpec_of_case` (`visitCases`
on saturated spines, by its branches: `□`, reduced, `case`), and `visitExprM_cases_step`: the
field `cases` of `StepsM` (`casesM_step_of_sat` with it), for a fragment test whose `casesOn`
spines are not headed by `Nat.casesOn` or `Int.casesOn`.

Counterpart: the `tCase` case of `erases_erase` (`MR E/ErasureFunction.v:1228`), rule
`erases_tCase` (`MR E/Extract.v:111`).
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM ErasesAltM)
open Metalean (Defeq TypeEq EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame StepsCases

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop} {I : ErasureState → Prop}
  {X : Name → Prop}

/-- `visitCases` on saturated spines at `.machine` (`casesSatSpec_of_case`). -/
theorem casesSatSpecM_ofI (hG : CoreEnvM E B P decls view cfg) (hF : FragLAM Q)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hQci : ∀ c us xs0, Q (mkAppN (.const c us) (List.toArray xs0)) →
      c ≠ ``Nat.casesOn ∧ c ≠ ``Int.casesOn) {j : Nat}
    (hK : KeepI E B (evalEnvOf view cfg decls) I) (ih : StepIHMI E B view cfg decls I X Q j) {c : Name}
    {ci : CasesInfo} (hci : casesInfo? decls c = some ci) :
    CasesSatSpecMI E B view cfg decls I X Q j c ci := by
  intro lps n Γ Δ S us as t st tc ps r st' ps' hctx hsc hocc hq hok hI hfX he ht hsat hrun
  obtain ⟨iv, cd, hiv, hd, hdn, -, har, hdp⟩ := casesInfo?_eval (view := view) (cfg := cfg) hci
  by_cases hlp : cd.levelParams.length = iv.levelParams.length
  · exact casesSatM_box hG hci hd hiv hlp hctx hok he ht hsat hrun
  have hmlt : casesMajor iv < as.length := by simp only [casesArity] at har; omega
  cases hTL : Pure.typeLevel ⟨decls⟩ oracleFuel tc.locals (as[casesMajor iv]'hmlt) with
  | error err =>
    exfalso
    have hdisc : as.toArray[ci.discrPos]? = some (as[casesMajor iv]'hmlt) := by
      rw [hdp]; simp
    cases j with
    | zero => rw [visitCases] at hrun; cases hrun
    | succ j =>
    rw [visitCases, TravFrame.runPure_bind, StepsCases.getOrFail_run hdisc, Steps.ok_bind'] at hrun
    dsimp only at hrun
    rw [TravFrame.runPure_bind,
      StepsCases.getConst_run (pc := ⟨decls, view⟩) (show findConst decls _ = _ from hiv),
      Steps.ok_bind'] at hrun
    dsimp only at hrun
    rw [TravFrame.runPure_bind, hdn,
      StepsCases.getConst_run (pc := ⟨decls, view⟩) (show findConst decls _ = _ from hd),
      Steps.ok_bind'] at hrun
    dsimp only at hrun
    simp only [show (cd.levelParams.length == iv.levelParams.length) = false by simpa using hlp,
      Bool.false_eq_true, ↓reduceIte] at hrun
    rw [TravFrame.runPure_read_bind, TravFrame.runPure_read_bind, TravFrame.runPure_bind,
      TravFrame.runPure_liftM, TravFrame.typeLevel_run, hTL] at hrun
    obtain ⟨_, h, -⟩ := OracleWhnf.ok_of_bind hrun
    cases h
  | «ok» u =>
    have hu : ∀ m, as[casesMajor iv]? = some m →
        Pure.typeLevel ⟨decls⟩ oracleFuel tc.locals m = .ok u := fun m hm => by
      rw [List.getElem?_eq_getElem hmlt] at hm
      cases hm
      exact hTL
    by_cases hred : u.isNeverZero = false ∧ iv.ctors.length = 1
    · exact casesSatM_reducedI hG hF.appQ hK ih hci hd hiv hlp hred.2 hu hred.1 hctx hsc hocc hq hok hI hfX
        he ht hsat hrun
    · have hc3 : u.isNeverZero = true ∨ iv.ctors.length ≠ 1 := by
        cases hz : u.isNeverZero
        · exact .inr fun h1 => hred ⟨hz, h1⟩
        · exact .inl rfl
      exact casesSatM_caseI hG hF hQfvapp hK ih hci hd hiv hlp hu hc3 hctx hsc hocc hq hok hI hfX he ht
        hsat (hQci c us as hq) hrun


/-- **The `casesOn` step at `.machine`** (the field `cases` of `StepsM`), for `casesOn` constants
other than `Nat.casesOn` and `Int.casesOn`. -/
theorem visitExprM_cases_stepI (hG : CoreEnvM E B P decls view cfg) (hF : FragLAM Q)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hQci : ∀ c us xs0, Q (mkAppN (.const c us) (List.toArray xs0)) →
      c ≠ ``Nat.casesOn ∧ c ≠ ``Int.casesOn)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {ci : CasesInfo}
    (hK : KeepI E B (evalEnvOf view cfg decls) I) (ih : StepIHMI E B view cfg decls I X Q fuel)
    (hc : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = some ci) : ExprSpecMI E B view cfg decls I X Q (fuel + 1) e :=
  casesM_step_of_satI hG hQfvapp ih hc hci fun j hj =>
    casesSatSpecM_ofI hG hF hQfvapp hQci hK
      ⟨fun m hm => ih.expr m (by omega), fun m hm => ih.mutDecl m (by omega)⟩ hci

/-! ### At `I := fun _ => True` -/

theorem casesSatSpecM_of (hG : CoreEnvM E B P decls view cfg) (hF : FragLAM Q)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hQci : ∀ c us xs0, Q (mkAppN (.const c us) (List.toArray xs0)) →
      c ≠ ``Nat.casesOn ∧ c ≠ ``Int.casesOn) {j : Nat}
    (ih : StepIHM E B view cfg decls Q j) {c : Name} {ci : CasesInfo}
    (hci : casesInfo? decls c = some ci) : CasesSatSpecM E B view cfg decls Q j c ci := by
  intro lps n Γ Δ S us as t st tc ps r st' ps' hctx hsc hocc hq hok he ht hsat hrun
  exact casesSatSpecM_ofI (I := fun _ => True) (X := fun _ => False) hG hF hQfvapp hQci keepI_true ih.toI hci hctx (ScopeOK.toX hsc) hocc hq
    hok trivial (fixFree_false _) he ht hsat hrun

theorem visitExprM_cases_step (hG : CoreEnvM E B P decls view cfg) (hF : FragLAM Q)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hQci : ∀ c us xs0, Q (mkAppN (.const c us) (List.toArray xs0)) →
      c ≠ ``Nat.casesOn ∧ c ≠ ``Int.casesOn)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {ci : CasesInfo}
    (ih : StepIHM E B view cfg decls Q fuel) (hc : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = some ci) : ExprSpecM E B view cfg decls Q (fuel + 1) e :=
  (visitExprM_cases_stepI hG hF hQfvapp hQci keepI_true ih.toI hc hci).toM

end

end EraseProof.Machine.Trav.M
