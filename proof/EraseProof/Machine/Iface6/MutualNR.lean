import EraseProof.Machine.Iface6.Acyclic
import EraseProof.Machine.Iface6.MutualValNR

/-!
# The side conditions of the registration frame

`frame_sides`: the assumptions `CoreEnvM` on the closure give three facts that the lemmas on
registered constants ask for. No constructor of the closure is `@[extern]` under `preferAxiom`, and
the blocks of the inductive types of the closure, in particular that of `Bool`, have distinct names.

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps TravFrame EraseProof.Machine.Iface5

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- The side conditions of the frame from `CoreEnvM`. -/
theorem frame_sides (hG : CoreEnvM E B P decls view cfg) :
    (∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false) ∧
    (∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup) ∧
    (∀ ci, findConst decls ``Bool = some ci → ci.inductiveVal!.all.Nodup) := by
  have hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup := fun n iv hc =>
    (RegisterInd.ProgEnv.ind_all hG.prog (Extend.findDecl_sub hG.sub hc)).1
  refine ⟨fun cn cv hc hcfg => ?_, hnd, fun ci h => ?_⟩
  · have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  · cases ci with
    | inductInfo iv => exact hnd _ _ h
    | _ => exact List.nodup_nil

/-- **The scope fact of the value run** from the program's order: erasing the value of a constant
outside `NatIntX` does not register the constant. -/
theorem stay_value_of_ordered (hG : CoreEnvM E B P decls view cfg) {Q : Lean.Expr → Prop}
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci) (hthm : IsThm ci = false) (hcr : c ≠ ``Nat.rec)
    (hcX : ¬ NatIntX c) (hnat : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum0 : findConst decls `_inhabitedExprDummy = none) {fuel : Nat} :
    ∀ v, ci.value? (allowOpaque := true) = some v →
      ∀ {sb st₂ : ErasureState} {tc' : TravCtx} {p₀ p₂ : PureState} {t : LBTerm},
      tc'.config = cfg →
      StateOKMX E B (evalEnvOf view cfg decls) sb → sb.constants[c]? = none →
      (visitExpr (m := PureM) fuel v).runPure sb tc' ⟨decls, view⟩ p₀ = .ok ((t, st₂), p₂) →
      st₂.constants[c]? = none := by
  intro v hv sb st₂ tc' p₀ p₂ t hc hok hnew hrun
  obtain ⟨hext, hnd, hbool⟩ := frame_sides hG
  have hN := axBranch_natIntX hrax hall (axBranch_of_none hdum0)
  have hX := not_reaches_natIntX hcX hN
  obtain ⟨T, hXT, hTc, hvT, hcT⟩ := hT_of_noReach hX (hv_of_ordered hG (hM.pre.toB hG.prog)
    (hN _ (.inl rfl)) hdum0 hci
    (hM.pre.single_of (findDecl_eq_some (hG.sub _ (findDecl_eq_some hci).1)).1) hthm hv)
  have hR := regIn_scopeTA (pc := ⟨decls, view⟩) (σ := evalEnvOf view cfg decls) hXT hTc hnat hint rfl
    hirr hext hnd hbool (fun n ci hci iv hiv => hG.idx n ci iv hci hiv) fuel v hvT
  exact stay_of_regScope (regScopeN_of_regIn hR) (fun h => h.elim hcT (not_natRegX_of hcX hcr))
    hc hok hnew hrun

/-- **The scope fact of the pre-definition run** from the program's order. -/
theorem stay_pre_of_ordered (hG : CoreEnvM E B P decls view cfg) {Q : Lean.Expr → Prop}
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci) (hcr : c ≠ ``Nat.rec)
    (hcX : ¬ NatIntX c) (hnat : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum0 : findConst decls `_inhabitedExprDummy = none) {fuel : Nat}
    {p : Lean.Expr} (hp : preDef? view cfg ci = some p) :
      ∀ {sb st₂ : ErasureState} {tc' : TravCtx} {p₀ p₂ : PureState} {t : LBTerm},
      (tc'.fixvars.bind fun m => m[c]?).isSome = true → tc'.config = cfg →
      StateOKMX E B (evalEnvOf view cfg decls) sb → sb.constants[c]? = none →
      (visitExpr (m := PureM) fuel p).runPure sb tc' ⟨decls, view⟩ p₀ = .ok ((t, st₂), p₂) →
      st₂.constants[c]? = none := by
  intro sb st₂ tc' p₀ p₂ t hfb hc hok hnew hrun
  obtain ⟨hext, hnd, hbool⟩ := frame_sides hG
  have hN := axBranch_natIntX hrax hall (axBranch_of_none hdum0)
  have hX := not_reaches_natIntX hcX hN
  have hpT : InT (fun d => (fun d => ¬ Reaches ⟨decls, view⟩ cfg d c) d ∨ d = c) p := by
    intro d hd
    by_cases hdc : d = c
    · exact .inr hdc
    · exact .inl (hp_of_ordered hG (hM.pre.toB hG.prog) (hN _ (.inl rfl)) hdum0 hci hp d hd
        (hM.pre.not_mem_all (findDecl_eq_some (hG.sub _ (findDecl_eq_some hci).1)).1 hp
          (findDecl_eq_some hci).2 hdc))
  have hR := regIn_preScope (pc := ⟨decls, view⟩) (σ := evalEnvOf view cfg decls) (c := c) hX
    tClosedA_notReach hnat hint rfl hirr hext hnd hbool (fun n ci hci iv hiv => hG.idx n ci iv hci hiv)
    fuel p hpT
  exact stay_of_regScope (C := fun tc => tc.config = cfg ∧ BindsFix c tc.fixvars)
    (regScopeN_of_regIn hR) (fun h => h.elim (fun h' => h' (.refl c)) (not_natRegX_of hcX hcr))
    ⟨hc, hfb⟩ hok hnew hrun

/-- **The field `mutDeclStep` of `StepsNR`** for a constant outside `NatIntX` other than
`Nat.rec`: `MutualSpecNR` at `fuel + 1` from `ExprSpecNR` at `fuel`, by the compiled
pre-definition the fixpoint branch, otherwise the value branch (`mutualSpecN_of` at the
restricted hypothesis), with the scope facts from the program's order. Counterpart:
`erase_global_deps` (`MR E/ErasureFunction.v:1602`). -/
theorem mutualSpecNR_of_ordered (hG : CoreEnvM E B P decls view cfg) {Q : Lean.Expr → Prop}
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (hRv : ∀ st st' fv, st'.constants = st.constants → st'.inductives = st.inductives →
      st'.gdecls = st.gdecls → R st fv → R st' none)
    (hRf : ∀ (c : Name) st st' fv y, ¬ NatIntX c → c ≠ ``Nat.rec →
      st'.constants = st.constants →
      st'.inductives = st.inductives → st'.gdecls = st.gdecls → R st fv →
      R st' (some (Erasure.AssocMap.ofList [(c, y)])))
    (hnat : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum0 : findConst decls `_inhabitedExprDummy = none) {fuel : Nat}
    (ih : ∀ e, ExprSpecNR E B view cfg decls R Q fuel e) {c : Name} (hcX : ¬ NatIntX c)
    (hcr : c ≠ ``Nat.rec) :
    MutualSpecNR E B view cfg decls R (fuel + 1) c := by
  intro st tc ps st' ps' hcfg hnt hcs ⟨ci, hci, hem⟩ hok hR hnew hrun
  have hthm : IsThm ci = false := by
    cases ci with
    | thmInfo v => exact absurd hci (hnt v)
    | _ => rfl
  rcases hpd : preDef? view cfg ci with _ | p
  · exact visitMutualNR_value hG hM.inj hci hem hnt hcr hpd hcs hD
      (fun ci' h x hx => hM.readQ ci' h (fun h => h) x hx) hRv ih
      (stay_value_of_ordered hG hM hci hthm hcr hcX hnat hirr hrax hall hint hdum0)
      hcfg hnt hcs ⟨ci, hci, hem⟩ hok hR hnew hrun
  · exact visitMutualNR_fix hG hM hD ih hcfg hcs hci hpd hok hnew hcr
      (stay_pre_of_ordered hG hM hci hcr hcX hnat hirr hrax hall hint hdum0 hpd)
      (fun st st' fv y => hRf c st st' fv y hcX hcr) hR hrun

end

end EraseProof.Machine.Iface6
