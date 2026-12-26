import EraseProof.Machine.Iface6.NatRecNR
import EraseProof.Machine.Iface6.NatRAx

/-!
# The state predicate `NatRR`

`NatRR` is the predicate `NatR` (`Iface6/NatRInst.lean`) together with the condition that `Nat.rec`
is no fix variable. It is the predicate for programs with `Nat.rec` spines. The file proves the
conditions that the induction over the traversal asks of a state predicate: `natRR_keep`,
`natRR_congr`, `natRR_none`, `natRR_fix` (one fix variable for a constant outside
`NatIntX ∪ {Nat.rec}`) and `natRR_declare` (it holds after `declareNatMachineDeps`).

Counterpart: none (the machine encoding of `Nat.rec`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps StateLemmas

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- **The recursor step for `Nat.rec` spines**, in the shape of `StepsNRRest.recr`: the
fragment's recursor heads are `Nat.rec` with a saturated spine and an erasable motive (`hrecQ`),
whose arguments have typed translations (`htypR`). Counterpart: none. -/
theorem stepsNR_recr_natRec {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRrec : ∀ st fv, R st fv → (fv.bind fun m => m[``Nat.rec]?) = none)
    (hinj : KernameInj decls) (hax : AxDeclOKM E B (evalEnvOf view cfg decls))
    (hcl : ClosedDecls decls) (hm : cfg.nat = .machine)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.name = ``Nat.rec ∧
      rv.all = [``Nat] ∧ ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true)
    (hrecQ : ∀ e c us rv (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      findDecl decls c = some (.recInfo rv) → Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      c = ``Nat.rec ∧
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ (Steps.spineArgs e).length ∧
      ∀ m, (Steps.spineArgs e)[rv.numParams]? = some m → motiveErasableB decls m = true)
    (htypR : ∀ e c us rv (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      findDecl decls c = some (.recInfo rv) → Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
        {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n},
      TrM E B lps Γ Δ e t → (∃ T, E[Γ] ⊢ t : T) →
      ∀ x ∈ Steps.spineArgs e, ∃ x', TrM E B lps Γ Δ x x' ∧ ∃ A, E[Γ] ⊢ x' : A)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal}
    (ih : StepIHNR E B view cfg decls R Q fuel) (hfn : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = none) (_hca : ctorArity? decls c = none)
    (hrv : findDecl decls c = some (.recInfo rv)) :
    ExprSpecNR E B view cfg decls R Q (fuel + 1) e := by
  intro lps n Γ Δ tc t hq hfu he ht st ps r st' ps' hctx hok hR hrun
  have hrun0 := hrun
  have hor2 : (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok true ∧ r = .box ∧ st' = st ∧
      ps' = ps) ∨ (Pure.isErasable ⟨decls⟩ oracleFuel tc.locals e = .ok false ∧
      (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps')) := by
    cases e with
    | app f a => rw [visitExpr] at hrun; exact oracle_run hrun
    | const c' us' => rw [visitExpr] at hrun; exact oracle_run hrun
    | _ => simp [Lean.Expr.getAppFn] at hfn
  rcases hor2 with ⟨hor, rfl, rfl, rfl⟩ | ⟨hor, -⟩
  · exact ⟨.box (Pure.isErasable_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals hctx.nobv he ht
      hor), .box, hok, LenvExt.refl, Nat.le_refl _⟩
  obtain ⟨rfl, hsat, hmot⟩ := hrecQ e c us rv tc.locals hq hfn hrv hor
  obtain ⟨hr, hall, ivs, cvs, hblk, hstay⟩ := hNR rv hrv
  cases e with
  | app f a =>
    exact exprSpecNR_natRecF hG hRk hRrec hinj hax hcl hm hQapp ih hrv hnb hci hr hall hblk hstay
      hfn hsat (fun m hm => EraseProof.Machine.Iface14.motOKB_of_closed (hmot m hm))
      (fun _ => htypR _ _ us rv tc.locals hq hfn hrv hor) hq hfu he ht hctx hok hR hrun0
  | const c' us' => simp [Steps.spineArgs] at hsat
  | _ => simp [Lean.Expr.getAppFn] at hfn

/-- **`NatR` with `Nat.rec` no fix variable**: the state predicate of the assembly with `Nat.rec`
spines. Counterpart: none. -/
def NatRR (st : ErasureState) (fv : Option (Erasure.AssocMap Name FVarId)) : Prop :=
  NatR st fv ∧ (fv.bind fun m => m[``Nat.rec]?) = none

/-- `NatRR` is kept between states with `StateOKMX` whose environments extend. Counterpart: none. -/
theorem natRR_keep (hinj : KernameInj decls) :
    ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → NatRR st fv →
      NatRR st' fv :=
  fun st st' fv hok hok' hx h => ⟨natR_keep hinj st st' fv hok hok' hx h.1, h.2⟩

/-- `NatRR` reads the registered constants only. Counterpart: none. -/
theorem natRR_congr : ∀ st st' fv, st'.constants = st.constants → NatRR st fv → NatRR st' fv :=
  fun st st' fv hc h => ⟨natR_congr st st' fv hc h.1, h.2⟩

/-- `NatRR` without fix variables. Counterpart: none. -/
theorem natRR_none : ∀ st st' fv, st'.constants = st.constants → st'.inductives = st.inductives →
    st'.gdecls = st.gdecls → NatRR st fv → NatRR st' none :=
  fun st st' fv hc hi hg h => ⟨natR_none st st' fv hc hi hg h.1, rfl⟩

/-- `NatRR` with the fix variable of one constant outside `NatIntX ∪ {Nat.rec}`. Counterpart:
none. -/
theorem natRR_fix : ∀ (c : Name) st st' fv (y : FVarId), ¬ NatIntX c → c ≠ ``Nat.rec →
    st'.constants = st.constants → st'.inductives = st.inductives → st'.gdecls = st.gdecls →
    NatRR st fv → NatRR st' (some (Erasure.AssocMap.ofList [(c, y)])) := by
  intro c st st' fv y hcX hcr hc hi hg h
  refine ⟨natR_fix c st st' fv y hcX hc hi hg h.1, ?_⟩
  show (Erasure.AssocMap.ofList [(c, y)])[``Nat.rec]? = none
  cases h' : (Erasure.AssocMap.ofList [(c, y)])[``Nat.rec]? with
  | none => rfl
  | some z =>
    obtain ⟨rfl, -⟩ := ofList_one h'
    exact absurd rfl hcr

/-- `declareNatMachineDeps` gives `NatRR`. Counterpart: none. -/
theorem natRR_declare (hG : CoreEnvM E B P decls view cfg) (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hirr : cfg.remove_irrel_constr_args = false) :
    ∀ u s ps', (declareNatMachineDeps (m := PureM)).runPure {} { «config» := cfg }
      ⟨decls, view⟩ {} = .ok ((u, s), ps') → NatRR s none :=
  fun u s ps' hd => ⟨natR_declare hG hinj hax hm hpa hirr u s ps' hd, rfl⟩

/-- `Nat.rec` is no fix variable under `NatRR`. Counterpart: none. -/
theorem natRR_rec : ∀ st fv, NatRR st fv → (fv.bind fun m => m[``Nat.rec]?) = none :=
  fun _ _ h => h.2

/-- **The open step's conclusion at `R := NatRR`, with `Nat.rec` spines**
(`erasePureD_travMR_natRAx` with the recursor step `stepsNR_recr_natRec` in place of a fragment
without recursor heads): the fragment's recursor heads are saturated `Nat.rec` spines with an
erasable motive (`hrecQ`) whose arguments have typed translations (`htypR`). Counterpart:
`erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem erasePureD_travMR_natRR (hG : CoreEnvM E B P decls view cfg)
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hnx : ∀ c, (c = ``Int.neg ∨ c = ``Nat.succ ∨ c = ``Nat.ble ∨ c = `_inhabitedExprDummy ∨
      c = ``Nat.rec) → ∀ ci, findDecl decls c = some ci →
      (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind) →
      c ≠ ``Nat.rec ∧
        (ci.value? (allowOpaque := true) = none ∨ axiomatized view cfg ci = true))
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
    (hcl : ClosedDecls decls) (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.name = ``Nat.rec ∧
      rv.all = [``Nat] ∧ ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true)
    (hrecQ : ∀ e c us rv (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      findDecl decls c = some (.recInfo rv) → Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      c = ``Nat.rec ∧
      rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ (Steps.spineArgs e).length ∧
      ∀ m, (Steps.spineArgs e)[rv.numParams]? = some m → motiveErasableB decls m = true)
    (htypR : ∀ e c us rv (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      findDecl decls c = some (.recInfo rv) → Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
        {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n},
      TrM E B lps Γ Δ e t → (∃ T, E[Γ] ⊢ t : T) →
      ∀ x ∈ Steps.spineArgs e, ∃ x', TrM E B lps Γ Δ x x' ∧ ∃ A, E[Γ] ⊢ x' : A)
    (hF : FragLAM Q) (hC : FragCasesNM cfg Q)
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
    (stepsNR_of_rest hG hD hm hQm hQl hQv hQb hQp hsplit (natRR_keep hinj) natRR_congr
      { plain := fun ih hae hpl => exprSpecNR_plain hG (natRR_keep hinj) hQapp hhead ih hae hpl
        ctor := fun ih hfn hci hca =>
          exprSpecNR_ctor hG (natRR_keep hinj) hQfv hQapp hQctor hnatC ih hfn hci hca
        cases := fun ih hc hci => stepsNR_cases_of_satR hG hQfvapp
          (fun ih hci j hj => hsat_of_ofN hG (natRR_keep hinj) (fun _ _ h => h.1) hF hQfvapp hC hNE hNv
            hO hinj hm hD hbd ih hci j hj) ih hc hci
        quot := fun ih hfn hci hca hqv hqs =>
          exprSpecNR_quot hG (natRR_keep hinj) hQfv hQapp ih hfn hci hca hqv hqs
        recr := fun ih hfn hci hca hrv => stepsNR_recr_natRec hG (natRR_keep hinj) natRR_rec hinj hax
          hcl hm hQapp hnb hNR hrecQ htypR ih hfn hci hca hrv
        mutDeclStep := fun ih => mutDeclStepNR_ax hG hM hD natRR_none natRR_fix hinj
          (fun st fv c h hc => natR_reg st fv c h.1 hc)
          (natR_ax hnx) hm hirr hrax hall hint hdum0 ih })
    hinj hax hm hpa hirr hbd hnpB hdd hq (natRR_declare hG hinj hax hm hpa hirr) he hty hkd hrun
    hns

end

end EraseProof.Machine.Iface6
