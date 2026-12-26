import EraseProof.Machine.Iface6.CasesNatNR
import EraseProof.Machine.Iface6.AssembleNR

/-!
# The saturated `casesOn` specification at the restricted hypothesis

* `casesSatSpecNR_ofN`: the specification of `visitCases` on saturated spines at the restricted
  hypothesis, by its branches (`casesSatN_box`, `casesSatNR_reduced`, `casesSatNR_caseNat`,
  `casesSatNR_case`), for a state predicate `R` that implies `NatR`;
* `hsat_of_ofN`: the premise `hsat` of `stepsNRRest_of` from it;
* `erasePureD_travMR_of_partsN`: the open step's conclusion without `hsat`, under the premises of
  the `casesOn` step (`FragLAM`, the fragment's conditions on `Nat.casesOn` spines,
  `NatCasesEnvM`, `NatEnvM`, the oracle condition of the `Nat.casesOn` branch) and
  `hRN`.

Counterpart: the `tCase` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps StateLemmas TravFrame StepsCases Machine

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- **The saturated `casesOn` spines at the restricted hypothesis** (`ExprSpecNR` and
`CasesSatSpecNR`): for a state predicate `R` that
implies `NatR` (`hRN`) and that the runs keep (`hRk`), from the restricted hypothesis at the fuels
up to `j`. Counterpart: the `tCase` case of `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem casesSatSpecNR_ofN (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRN : ∀ st fv, R st fv → NatR st fv)
    (hF : FragLAM Q)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hC : FragCasesNM cfg Q) (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B)
    (hO : CasesNatOracleM decls Q) (hinj : KernameInj decls)
    (hmach : cfg.nat = .machine) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hbd : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls))
    {j : Nat} (ih : ∀ m ≤ j, ∀ e, ExprSpecNR E B view cfg decls R Q m e) {c : Name}
    {ci : CasesInfo} (hci : casesInfo? decls c = some ci) :
    CasesSatSpecNR E B view cfg decls Q R j c ci := by
  intro lps n Γ Δ us as t st tc ps r st' ps' hctx hq hfu hok hR he ht hsat hrun
  obtain ⟨hI, hXb, hXs⟩ := hRN _ _ hR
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
    · exact casesSatNR_reduced hG hRk hF.appQ ih hci hd hiv hlp hred.2 hu hred.1 hctx hq hfu hok
        hR he ht hsat hrun
    · have hc3 : u.isNeverZero = true ∨ iv.ctors.length ≠ 1 := by
        cases hz : u.isNeverZero
        · exact .inr fun h1 => hred ⟨hz, h1⟩
        · exact .inl rfl
      obtain ⟨⟨T₀, hc₀, hT₀⟩, -⟩ := casesInfo?_spec hci
      have hname : iv.name = ci.indName := (findDecl_eq_some hiv).2
      by_cases hN : iv.name = ``Nat
      · have hcN : c = ``Nat.casesOn := by rw [hc₀, ← hT₀, ← hname, hN]
        subst hcN
        have hivN : findDecl decls ``Nat = some (.inductInfo iv) := by rw [← hN, hname]; exact hiv
        exact casesSatNR_caseNat hG hRk hF ih hci hd hiv hlp hu hctx hq hfu hok hR hI hinj he ht hsat
          hmach hN (hNE.natInd iv hivN) (hC.natLam us as hq) (hC.natMF us as hq) hD hbd hXb hXs
          hNE.ops (fun x _ T hT b hb => by
            rcases List.mem_append.1 hT with h | h
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl | rfl | rfl
              · exact hO.oracle tc.locals x us as hq _ (by simp) b hb
              · exact hO.oracle tc.locals x us as hq _ (by simp) b hb
              · exact isErasable_fvar_natCase hG hD hNv x tc.locals b hb
              · exact isErasable_lit_natCase hG hD hNv hctx _ 0 b hb
              · exact isErasable_lit_natCase hG hD hNv hctx _ 1 b hb
            · exact hO.oracle tc.locals x us as hq _ (List.mem_append_right _ h) b hb) hrun
      · refine casesSatNR_case hG hRk hF (EraseProof.Machine.Iface14.FvCl.of hF hQfvapp).toC ih hci hd hiv hlp hu hc3 hctx hq hfu hok hR he ht
          hsat ⟨fun h => hN ?_, hC.notInt c us as hq⟩ hrun
        rw [hc₀] at h
        cases h
        rw [hname]; exact hT₀

/-- **The premise `hsat` of `stepsNRRest_of`** from `casesSatSpecNR_ofN`. Counterpart: the `tCase`
case of `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem hsat_of_ofN (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRN : ∀ st fv, R st fv → NatR st fv) (hF : FragLAM Q)
    (hQfvapp : ∀ f x, Q f → Q (.app f (.fvar x)))
    (hC : FragCasesNM cfg Q) (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B)
    (hO : CasesNatOracleM decls Q) (hinj : KernameInj decls)
    (hmach : cfg.nat = .machine) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hbd : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls))
    {fuel : Nat} {c : Name} {ci : CasesInfo} (ih : StepIHNR E B view cfg decls R Q fuel)
    (hci : casesInfo? decls c = some ci) (j : Nat) (hj : j + 2 = fuel) :
    CasesSatSpecNR E B view cfg decls Q R j c ci :=
  casesSatSpecNR_ofN hG hRk hRN hF hQfvapp hC hNE hNv hO hinj hmach hD hbd
    (fun m hm => ih.expr m (by omega)) hci


/-- **The conclusion of the open step without `hsat`** (`erasePureD_travMR_of_parts` with
`hsat_of_ofN`): the saturated `casesOn` spines from the premises of the `casesOn` step and a
state predicate `R` that implies `NatR`. Counterpart: `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem erasePureD_travMR_of_partsN (hG : CoreEnvM E B P decls view cfg)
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
    (hRN : ∀ st fv, R st fv → NatR st fv) (hF : FragLAM Q) (hC : FragCasesNM cfg Q)
    (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B) (hO : CasesNatOracleM decls Q)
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
  erasePureD_travMR_of_parts hG hM hD hRk hRc hRv hRf hX hQm hQl hQv hQb hQp hsplit hQfv hQapp
    hQfvapp hhead hQctor hnatC hnoRec
    (fun ih hci j hj => hsat_of_ofN hG hRk hRN hF hQfvapp hC hNE hNv hO hinj hm hD hbd ih hci j hj)
    hirr hrax hall hint hdum0 hinj hax hm hpa hbd hnpB hdd hq hdecl he hty hkd hrun hns

end

end EraseProof.Machine.Iface6
