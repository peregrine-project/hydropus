import EraseProof.Machine.Iface6.QuotNR
import EraseProof.Machine.Iface6.CasesNR
import EraseProof.Machine.Iface6.MutualNR
import EraseProof.Machine.Iface6.TravNR

/-!
# The steps assembled at the restricted hypothesis

The remaining steps of the induction at the restricted hypothesis (`Iface6/StepsNR3.lean`):

* `stepsNR_cases_of_sat`: the recognized `casesOn` step,
  given the specification of `visitCases` on saturated spines at the fuel below; the assembly uses
  the form of this step in `Iface6/CasesNR.lean` with the weaker premise `CasesSatSpecNR`, which
  has the spine's `FixUs` (`hsat`);
* `stepsNR_recr_of_noRec`: the recursor step for a fragment without recursor heads;
* `mutDeclStepNR_of_ordered`: the mutual-declaration step at every constant, from
  the specification of `visitMutual` for ordered declarations outside `NatIntX ∪ {Nat.rec}` and,
  inside, from a state predicate under which those constants are already registered (`hX`);
* `stepsNRRest_of`, and `erasePureD_travMR_of_parts`: the open step's conclusion
  (`erasePureD_travMR_of_stepsNR`) from the fragment's closure conditions, the state predicate's
  invariance and `hsat`.

Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`), by induction with one case per
construct.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps StateLemmas TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- **The recognized `casesOn` step at the restricted hypothesis**, in the shape of
the `cases` field of the bundle of remaining steps (the specification used is
`ExprSpecNR` without the fragment and `FixUs` premises), from the saturated-spine specification
at the fuel below (`hsat`). Counterpart: the `tCase` case of `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem stepsNR_cases_of_sat (hG : CoreEnvM E B P decls view cfg)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hsat : ∀ {fuel : Nat} {c : Name} {ci : CasesInfo}, StepIHNR E B view cfg decls R Q fuel →
      casesInfo? decls c = some ci → ∀ j, j + 2 = fuel → CasesSatSpecNP E B view cfg decls Q R j c ci)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {ci : CasesInfo}
    (ih : StepIHNR E B view cfg decls R Q fuel) (hc : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = some ci) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e :=
  fun _ _ _ _ _ _ hq _ he ht => casesNP_step_of_sat hG hQfvapp hc hci (hsat ih hci) hq he ht

/-- **The recursor step for a fragment without recursor heads**, in the shape of
the recursor field of the bundle of remaining steps (vacuous). Counterpart: none (the `.machine` recursors). -/
theorem stepsNR_recr_of_noRec
    (hnoRec : ∀ e c us rv, Q e → e.getAppFn = .const c us → findDecl decls c ≠ some (.recInfo rv))
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal}
    (_ih : StepIHNR E B view cfg decls R Q fuel) (hfn : e.getAppFn = .const c us)
    (_hci : casesInfo? decls c = none) (_hca : ctorArity? decls c = none)
    (hrv : findDecl decls c = some (.recInfo rv)) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e :=
  fun _ _ _ _ _ _ hq => absurd hrv (hnoRec _ c us rv hq hfn)

/-- **The mutual-declaration step at every constant**, in the shape of the `mutDeclStep` field of
the bundle of remaining steps:
outside `NatIntX ∪ {Nat.rec}` by the specification of `visitMutual` for ordered declarations;
inside, a state with the predicate
`R` has already registered the constant when it emits a declaration (`hX`), so `MutualSpecNR`'s
premise `st.constants[c]? = none` fails. Counterpart: `erase_global_deps`
(`MR E/ErasureFunction.v:1602`). -/
theorem mutDeclStepNR_of_ordered (hG : CoreEnvM E B P decls view cfg)
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hRv : ∀ st st' fv, st'.constants = st.constants → st'.inductives = st.inductives →
      st'.gdecls = st.gdecls → R st fv → R st' none)
    (hRf : ∀ (c : Name) st st' fv y, ¬ NatIntX c → c ≠ ``Nat.rec →
      st'.constants = st.constants →
      st'.inductives = st.inductives → st'.gdecls = st.gdecls → R st fv →
      R st' (some (Erasure.AssocMap.ofList [(c, y)])))
    (hX : ∀ st fv c, R st fv → NatIntX c ∨ c = ``Nat.rec →
      (∃ ci, findDecl decls c = some ci ∧
        (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)) →
      st.constants[c]? ≠ none)
    (hnat : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : AxBranch ⟨decls, view⟩ cfg ``Int.neg)
    (hdum0 : findConst decls `_inhabitedExprDummy = none)
    {fuel : Nat} {c : Name} (ih : StepIHNR E B view cfg decls R Q fuel) :
    MutualSpecNR E B view cfg decls R (fuel + 1) c := by
  by_cases h : NatIntX c ∨ c = ``Nat.rec
  · intro st tc ps st' ps' _ _ _ hem _ hR hnew _
    exact absurd hnew (hX st tc.fixvars c hR h hem)
  · exact mutualSpecNR_of_ordered hG hM hD hRv hRf hnat hirr hrax hall hint hdum0
      (ih.expr fuel le_rfl) (fun h' => h (.inl h')) (fun h' => h (.inr h'))

/-- **The bundle of remaining steps from the steps**: `exprSpecNR_plain`, the constructor step,
`exprSpecNR_quot`, the `casesOn` step, `stepsNR_recr_of_noRec` and
`mutDeclStepNR_of_ordered`. Counterpart: none (the induction's assembly). -/
theorem stepsNRRest_of (hG : CoreEnvM E B P decls view cfg)
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRv : ∀ st st' fv, st'.constants = st.constants → st'.inductives = st.inductives →
      st'.gdecls = st.gdecls → R st fv → R st' none)
    (hRf : ∀ (c : Name) st st' fv y, ¬ NatIntX c → c ≠ ``Nat.rec →
      st'.constants = st.constants →
      st'.inductives = st.inductives → st'.gdecls = st.gdecls → R st fv →
      R st' (some (Erasure.AssocMap.ofList [(c, y)])))
    (hX : ∀ st fv c, R st fv → NatIntX c ∨ c = ``Nat.rec →
      (∃ ci, findDecl decls c = some ci ∧
        (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)) →
      st.constants[c]? ≠ none)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec) ∧ ¬ SpecialHead B (.const c us) ∧
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧
        (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind))
    (hQctor : ∀ e c us, Q e → e.getAppFn = .const c us → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hnatC : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
      c = ``Nat.zero ∨ c = ``Nat.succ)
    (hnoRec : ∀ e c us rv, Q e → e.getAppFn = .const c us → findDecl decls c ≠ some (.recInfo rv))
    (hsat : ∀ {fuel : Nat} {c : Name} {ci : CasesInfo}, StepIHNR E B view cfg decls R Q fuel →
      casesInfo? decls c = some ci → ∀ j, j + 2 = fuel → CasesSatSpecNR E B view cfg decls Q R j c ci)
    (hnat : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : AxBranch ⟨decls, view⟩ cfg ``Int.neg)
    (hdum0 : findConst decls `_inhabitedExprDummy = none) :
    StepsNRRest E B decls view cfg R Q where
  plain ih hae hpl := exprSpecNR_plain hG hRk hQapp hhead ih hae hpl
  ctor ih hfn hci hca := exprSpecNR_ctor hG hRk hQfv hQapp hQctor hnatC ih hfn hci hca
  cases ih hc hci := stepsNR_cases_of_satR hG hQfvapp hsat ih hc hci
  quot ih hfn hci hca hqv hqs := exprSpecNR_quot hG hRk hQfv hQapp ih hfn hci hca hqv hqs
  recr ih hfn hci hca hrv := stepsNR_recr_of_noRec hnoRec ih hfn hci hca hrv
  mutDeclStep ih :=
    mutDeclStepNR_of_ordered hG hM hD hRv hRf hX hnat hirr hrax hall hint hdum0 ih

/-- **The conclusion of the open step from the ported steps** (`erasePureD_travMR_of_stepsNR`
with `StepsNR` built from the remaining steps, `stepsNRRest_of`): for a fragment `Q` with the closure
conditions (the premises on `Q`, `hhead`, `hnoRec`, `hsplit`), a state predicate `R` that the runs keep
(`hRk`, `hRc`, `hRv`, `hRf`), holds after `declareNatMachineDeps` (`hdecl`) and registers
`NatIntX ∪ {Nat.rec}` (`hX`), and the saturated `casesOn` spines' specification (`hsat`).
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem erasePureD_travMR_of_parts (hG : CoreEnvM E B P decls view cfg)
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRc : ∀ st st' fv, st'.constants = st.constants → R st fv → R st' fv)
    (hRv : ∀ st st' fv, st'.constants = st.constants → st'.inductives = st.inductives →
      st'.gdecls = st.gdecls → R st fv → R st' none)
    (hRf : ∀ (c : Name) st st' fv y, ¬ NatIntX c → c ≠ ``Nat.rec →
      st'.constants = st.constants →
      st'.inductives = st.inductives → st'.gdecls = st.gdecls → R st fv →
      R st' (some (Erasure.AssocMap.ofList [(c, y)])))
    (hX : ∀ st fv c, R st fv → NatIntX c ∨ c = ``Nat.rec →
      (∃ ci, findDecl decls c = some ci ∧
        (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)) →
      st.constants[c]? ≠ none)
    (hQm : ∀ {d e}, Q (.mdata d e) → Q e)
    (hQl : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
      Q (.lam x A b bi) → Q (b.instantiate1' (.fvar y)))
    (hQv : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool}, Q (.letE x T v b nd) →
      Q v ∧ FrameM.MachineFreeM cfg v)
    (hQb : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool} {y : FVarId}, Q (.letE x T v b nd) →
      Q (b.instantiate1' (.fvar y)))
    (hQp : ∀ {s i b}, Q (.proj s i b) → Q b)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {k : Nat} {t : Metalean.Expr ζ lps.length n},
      machineMaxLiteral < k → Q (.lit (.natVal k)) →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
        Q (natLimbSplit k) ∧ FixUs tc lps (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec) ∧ ¬ SpecialHead B (.const c us) ∧
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧
        (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind))
    (hQctor : ∀ e c us, Q e → e.getAppFn = .const c us → c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ)
    (hnatC : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
      c = ``Nat.zero ∨ c = ``Nat.succ)
    (hnoRec : ∀ e c us rv, Q e → e.getAppFn = .const c us → findDecl decls c ≠ some (.recInfo rv))
    (hsat : ∀ {fuel : Nat} {c : Name} {ci : CasesInfo}, StepIHNR E B view cfg decls R Q fuel →
      casesInfo? decls c = some ci → ∀ j, j + 2 = fuel → CasesSatSpecNR E B view cfg decls Q R j c ci)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : AxBranch ⟨decls, view⟩ cfg ``Int.neg)
    (hdum0 : findConst decls `_inhabitedExprDummy = none)
    (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom)
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hdd : Iface7.DecOpIn decls → DecDeclM (evalEnvOf view cfg decls))
    {lps : List Name} {e : Lean.Expr} {t : Metalean.Expr ζ lps.length 0} (hq : Q e)
    (hdecl : ∀ u s ps', (declareNatMachineDeps (m := PureM)).runPure {} { «config» := cfg }
      ⟨decls, view⟩ {} = .ok ((u, s), ps') → R s none)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hkd : ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec)
    {p : Program} {inl : List Kername} (hrun : erasePureD view cfg decls e = .ok (p, inl))
    (hns : ∀ lenv tb, p = .untyped lenv tb → NoShadow lenv) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv ∧
      MachineLenv E B (evalEnvOf view cfg decls) lenv ∧
      EntriesMR E B (evalEnvOf view cfg decls) lenv ∧ LcnfProof.LBEnv.G0.N.AxResOK lenv :=
  erasePureD_travMR_of_stepsNR hG
    (stepsNR_of_rest hG hD hm hQm hQl hQv hQb hQp hsplit hRk hRc
      (stepsNRRest_of hG hM hD hRk hRv hRf hX hQfv hQapp hQfvapp hhead hQctor hnatC hnoRec hsat hm
        hirr hrax hall hint hdum0))
    hinj hax hm hpa hirr hbd hnpB hdd hq hdecl he hty hkd hrun hns

end

end EraseProof.Machine.Iface6
