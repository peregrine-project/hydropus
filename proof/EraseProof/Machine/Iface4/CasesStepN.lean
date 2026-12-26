import EraseProof.Machine.Iface4.CasesAltN

/-!
# The `casesOn` step over `StateOKMX`

Two steps of the traversal's correctness, for the state invariant `StateOKMX` (with an exception for
`Nat.rec`) and the relations `ErasesMR`. `casesSatSpecN_of`: `visitCases` on saturated spines, by its
branches (`□`, reduced, `case`). `exprSpecN_cases`: the `casesOn` step for `casesOn` constants other
than `Nat.casesOn` and `Int.casesOn`. The versions over `ErasesM` are in `Trav/M/CasesStep.lean`.

Counterpart: the `tCase` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`), rule
`erases_tCase` (`MR E/Extract.v:111`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame StepsCases

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- **`visitCases` on saturated spines over `StateOKMX`** (`casesSatSpecM_ofI` at the
corrected relation, without the scope). Counterpart: the `tCase` case of `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem casesSatSpecN_of (hG : CoreEnvM E B P decls view cfg) (hF : FragLAM Q)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hQci : ∀ c us xs0, Q (mkAppN (.const c us) (List.toArray xs0)) →
      c ≠ ``Nat.casesOn ∧ c ≠ ``Int.casesOn) {j : Nat}
    (ih : ∀ m ≤ j, ∀ e, Q e → ExprSpecN E B view cfg decls m e) {c : Name}
    {ci : CasesInfo} (hci : casesInfo? decls c = some ci) :
    CasesSatSpecN E B view cfg decls Q j c ci := by
  intro lps n Γ Δ us as t st tc ps r st' ps' hctx hq hok he ht hsat hrun
  obtain ⟨iv, cd, hiv, hd, hdn, -, har, hdp⟩ := casesInfo?_eval (view := view) (cfg := cfg) hci
  by_cases hlp : cd.levelParams.length = iv.levelParams.length
  · exact casesSatN_box hG hci hd hiv hlp hctx hok he ht hsat hrun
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
    · exact casesSatN_reduced hG hF.appQ ih hci hd hiv hlp hred.2 hu hred.1 hctx hq hok
        he ht hsat hrun
    · have hc3 : u.isNeverZero = true ∨ iv.ctors.length ≠ 1 := by
        cases hz : u.isNeverZero
        · exact .inr fun h1 => hred ⟨hz, h1⟩
        · exact .inl rfl
      exact casesSatN_case hG hF hQfvapp ih hci hd hiv hlp hu hc3 hctx hq hok he ht
        hsat (hQci c us as hq) hrun


/-- **The `casesOn` step over `StateOKMX`** (`visitExprM_cases_stepI` at the corrected
relation, without the scope), for `casesOn` constants other than `Nat.casesOn` and `Int.casesOn`.
Counterpart: the `tCase` case of `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem exprSpecN_cases (hG : CoreEnvM E B P decls view cfg) (hF : FragLAM Q)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hQci : ∀ c us xs0, Q (mkAppN (.const c us) (List.toArray xs0)) →
      c ≠ ``Nat.casesOn ∧ c ≠ ``Int.casesOn)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {ci : CasesInfo}
    (ih : ∀ m ≤ fuel, ∀ e, Q e → ExprSpecN E B view cfg decls m e)
    (hc : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = some ci) (hq : Q e) : ExprSpecN E B view cfg decls (fuel + 1) e :=
  casesN_step_of_sat hG hQfvapp hc hci (fun j hj =>
    casesSatSpecN_of hG hF hQfvapp hQci (fun m hm => ih m (by omega)) hci) hq

end

end EraseProof.Machine.Iface4
