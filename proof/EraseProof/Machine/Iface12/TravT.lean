import EraseProof.Machine.Iface11.MutualV
import EraseProof.Machine.Iface12.RecT1Wire
import EraseProof.Machine.Iface12.RecMutIdxDispatch

/-!
# The condition on the recursor heads of a fragment

`HRecQTI view cfg decls Q`: every recursor head of a term in the fragment `Q`, on which the
erasability oracle answers `false`, is one of four kinds: `Nat.rec` with a checked motive, a recursor
in the simple shape (`RecSimple`), a recursor of a single inductive whose induction hypotheses are
about any fields (`RecSimpleT1`), or a recursor of a mutual block with or without indices
(`RecMutSI`). `HookT.lean` proves the recursor step of the traversal under this condition.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface12

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Trav
  EraseProof.Machine.Trav.M Steps StateLemmas TravFrame EraseProof.Machine.Iface5
  EraseProof.Machine.Iface9 EraseProof.Machine.Iface10 EraseProof.Machine.Iface11

/-- **The fragment condition on recursor heads with four alternatives**: a recursor head of the
fragment on which the oracle answers `false` is `Nat.rec` with an erasable motive (at a spine of any
length), a recursor in the simple shape (`RecSimple`), a recursor of a single inductive whose
induction hypotheses are about any fields (`RecSimpleT1`), or a recursor of a block with or
without indices in the simple shape (`RecMutSI`). Counterpart: none (the fragment condition of the
chain). -/
def HRecQTI (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo)
    (Q : Lean.Expr → Prop) : Prop :=
  ∀ e c us rv (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
    findDecl decls c = some (.recInfo rv) → Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
    (c = ``Nat.rec ∧
      (∀ m, (Steps.spineArgs e)[rv.numParams]? = some m → Iface14.motOKB decls m = true) ∧
      ((Steps.spineArgs e).length ≤ rv.numParams → Iface14.NatRecMotiveTy rv)) ∨
    RecSimple view cfg decls c rv ∨ Iface11.RecSimpleT1 view cfg decls c rv ∨
    RecMutSI view cfg decls c rv

/-- `HRecQR` gives `HRecQTI`. Counterpart: none. -/
theorem hRecQTI_of_hRecQR {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}
    {Q : Lean.Expr → Prop} (h : HRecQR view cfg decls Q) : HRecQTI view cfg decls Q :=
  fun e c us rv ls hq hfn hrv hor => (h e c us rv ls hq hfn hrv hor).elim .inl (fun h => .inr (.inl h))

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- **The field `recr` of the steps at `HRecQTI`**: `stepsNR_recr_natRecT` with `RecMutSI` heads
(`exprSpecNR_recMI`). Counterpart: none at `Nat.rec`; `Steps.visitRec_spec`
otherwise. -/
theorem stepsNR_recr_natRecTI (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRrec : ∀ st fv, R st fv → (fv.bind fun m => m[``Nat.rec]?) = none)
    (hinj : KernameInj decls) (hax : AxDeclOKM E B (evalEnvOf view cfg decls))
    (hcl : ClosedDecls decls) (hm : cfg.nat = .machine)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.name = ``Nat.rec ∧
      rv.all = [``Nat] ∧ ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true)
    (hrecQ : HRecQTI view cfg decls Q) (htm : MinorCheck.TravMinorsTyped E B decls)
    (htypR : ∀ e us rv (ls : List Erasure.Local), Q e → e.getAppFn = .const ``Nat.rec us →
      findDecl decls ``Nat.rec = some (.recInfo rv) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
        {Δ : MLCtx ζ lps.length n} {t : Metalean.Expr ζ lps.length n},
      E[Γ] ⊢ ok → TrM E B lps Γ Δ e t → (∃ T, E[Γ] ⊢ t : T) →
      ∀ x ∈ Steps.spineArgs e, ∃ x', TrM E B lps Γ Δ x x' ∧ ∃ A, E[Γ] ⊢ x' : A)
    {fuel : Nat} {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal}
    (ih : StepIHNR E B view cfg decls R Q fuel) (hfn : e.getAppFn = .const c us)
    (hci : casesInfo? decls c = none) (hca : ctorArity? decls c = none)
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
  rcases hrecQ e c us rv tc.locals hq hfn hrv hor with ⟨rfl, hmot, hty⟩ | hS | hS | hS
  · obtain ⟨hr, hall, ivs, cvs, hblk, hstay⟩ := hNR rv hrv
    exact Iface14.exprSpecNR_natRecG hG hRk hRrec hinj hax hcl hm hQfv hQapp ih hrv hnb hci hr hall
      hblk hstay hfn hmot hty (htypR _ us rv tc.locals hq hfn hrv hor) hq hfu he ht hctx hok hR hrun0
  · exact exprSpecNR_recS hG hRk hQfv hQapp ih hfn hci hca hrv hS hq hfu he ht hctx hok hR hrun0
  · exact Iface11.exprSpecNR_recT1 hG hRk hQfv hQapp ih hfn hci hca hrv hS htm hq hfu he ht hctx
      hok hR hrun0
  · exact exprSpecNR_recMI hG hRk hQfv hQapp ih hfn hci hca hrv hS hq hfu he ht hctx hok hR hrun0

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- **The open step's conclusion with the wider recursor heads**
(`erasePureD_travMR_natRZV` at `HRecQTI`, with the route-5 hook `htm` a premise of the program).
Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem erasePureD_travMR_natRZT (hG : CoreEnvM E B P decls view cfg)
    (hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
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
      {Δ : MLCtx ζ lps.length n} {k : Nat} {t : Metalean.Expr ζ lps.length n},
      machineMaxLiteral < k → Q (.lit (.natVal k)) →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
        Q (natLimbSplit k) ∧ ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hQfv : ∀ x, Q (.fvar x)) (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a)
    (hQfvapp : Iface14.FvCl Q)
    (hhead : ∀ e c us (ls : List Erasure.Local), Q e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec) ∧ ¬ SpecialHead B (.const c us) ∧
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧
        (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind))
    (hz0 : ∀ cv, findDecl decls ``Nat.zero = some (.ctorInfo cv) → cv.numParams + cv.numFields = 0)
    (hs1 : ∀ cv, findDecl decls ``Nat.succ = some (.ctorInfo cv) → cv.numParams + cv.numFields = 1)
    (hsucc : HSuccV E B Q)
    (hnatC : ∀ c cv, findDecl decls c = some (.ctorInfo cv) → cv.induct = ``Nat →
      c = ``Nat.zero ∨ c = ``Nat.succ)
    (hcl : ClosedDecls decls) (hnb : KnNotBlock (evalEnvOf view cfg decls) ``Nat.rec)
    (hNR : ∀ rv, findDecl decls ``Nat.rec = some (.recInfo rv) → rv.name = ``Nat.rec ∧
      rv.all = [``Nat] ∧ ∃ ivs cvs, (evalEnvOf view cfg decls).recBlock? rv = some (ivs, cvs) ∧
        recStaysConstant cfg.nat rv ivs cvs = true)
    (hrecQ : HRecQTI view cfg decls Q) (htm : MinorCheck.TravMinorsTyped E B decls) (htypR : HTypRN E B decls Q)
    (hF : FragLAM Q) (hC : FragCasesNV cfg Q)
    (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B) (hO : CasesNatOracleMW E B cfg decls Q)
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
    { mdataQ := hQm
      lamQ := hQl
      letE := fun ih => stepsNR_letE hG hD hQv hQb (natRA_keep hinj) ih
      lit := fun ih => stepsNR_litR hG hm natRA_ops hsplit ih
      proj := fun ih => stepsNR_proj hG hQp natRA_congr ih
      plain := fun ih hae hpl => exprSpecNR_plain hG (natRA_keep hinj) hQapp hhead ih hae hpl
      ctor := fun ih hfn hci hca =>
        stepsNR_ctorZSV hG (natRA_keep hinj)
          (fun st fv h => ⟨⟨_, h.1.1.1 ``Nat.add (by simp [natAxNames])⟩, h.2.1⟩) hQfv hQapp hm
          hnatC hz0 hs1 hsucc ih hfn hci hca
      cases := fun ih hc hci => stepsNR_cases_of_satG hG hQfvapp
        (fun ih hci j hj => hsat_of_ofNV hG (natRA_keep hinj) (fun _ _ h => h.1.1) hF hQfvapp.toC hC hNE
          hNv (fun _ => hO) hinj hm hD hbd ih hci j hj) ih hc hci
      quot := fun ih hfn hci hca hqv hqs =>
        exprSpecNR_quot hG (natRA_keep hinj) hQfv hQapp ih hfn hci hca hqv hqs
      recr := fun ih hfn hci hca hrv => stepsNR_recr_natRecTI hG (natRA_keep hinj)
        (fun _ _ h => h.1.2) hinj hax hcl hm hQfv hQapp hnb hNR hrecQ htm htypR ih hfn hci hca hrv
      mutDeclStep := fun ih => mutDeclStepNR_axA hG hM hD natRA_none natRA_fix hinj
        (fun st fv c h hc => natR_reg st fv c h.1.1 hc)
        (natR_ax hnx) hm hirr hrax hall hint hdum0 ih }
    hinj hax hm hpa hirr hbd hnpB hdd hq (natRA_declare hG hinj hax hm hpa hirr) he hty hkd hrun
    hns

end

end EraseProof.Machine.Iface12
