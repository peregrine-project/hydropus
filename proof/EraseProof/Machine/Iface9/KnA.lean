import EraseProof.Machine.Iface8.KnAllE
import EraseProof.Machine.Iface9.KnBlock

/-!
# `HMutE` from `MutEnvMRA`

Erasing the value or the compiled pre-definition of a constant does not register the constant
itself, because the program is ordered (`stay_value_regInP`, `stay_pre_regInP`; both assume
`PreDefsB`). `knI_visitMutual_block` is the case of a block of several definitions. So the value branch of `visitMutual` keeps `KnI`
(`knI_visitMutual_value_of_orderedP`), and `hMutE_ofA` derives `HMutE` from `MutEnvMRA` and facts
of the closure.

Counterpart: MetaRocq's `erase_global_deps` (`MR E/ErasureFunction.v:1602`) with MetaRocq's
`fresh_global` (`MR common/theories/EnvironmentTyping.v`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface9

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Iface7
  EraseProof.Machine.Iface8

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The value run does not register the constant**, from the program's order, at every start
state.
Counterpart: MetaRocq's `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem stay_value_regInP (hG : CoreEnvM E B P decls view cfg)
    (hpre : PreDefsB E B view cfg P) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci) (hpd : preDef? view cfg ci = none) (hthm : IsThm ci = false) (hcr : c ≠ ``Nat.rec)
    (hcX : ¬ EraseProof.Machine.Iface6.NatIntX c) (hnat : cfg.nat = .machine)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : EraseProof.Machine.Iface4.RealisedAxV view cfg decls)
    (hall : ∀ d, EraseProof.Machine.Iface6.NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum0 : findConst decls `_inhabitedExprDummy = none) {fuel : Nat} :
    ∀ v, ci.value? (allowOpaque := true) = some v →
      ∀ {sb st₂ : ErasureState} {tc' : TravCtx} {p₀ p₂ : PureState} {t : LBTerm},
      tc'.config = cfg → sb.constants[c]? = none →
      (visitExpr (m := PureM) fuel v).runPure sb tc' ⟨decls, view⟩ p₀ = .ok ((t, st₂), p₂) →
      st₂.constants[c]? = none := by
  intro v hv sb st₂ tc' p₀ p₂ t hc hnew hrun
  obtain ⟨hext, hnd, hbool⟩ := EraseProof.Machine.Iface6.frame_sides hG
  have hN := EraseProof.Machine.Iface6.axBranch_natIntX hrax hall
    (EraseProof.Machine.Iface6.axBranch_of_none hdum0)
  have hX := EraseProof.Machine.Iface6.not_reaches_natIntX hcX hN
  obtain ⟨T, hXT, hTc, hvT, hcT⟩ := EraseProof.Machine.Iface6.hT_of_noReach hX
    (EraseProof.Machine.Iface6.hv_of_ordered hG hpre (hN _ (.inl rfl)) hdum0 hci
      (NonRec.single_of_phase (hG.phase _ (findDecl_eq_some hci).1) hpd) hthm hv)
  have hR := EraseProof.Machine.Iface6.regIn_scopeTA (pc := ⟨decls, view⟩)
    (σ := evalEnvOf view cfg decls) hXT hTc hnat hint rfl hirr hext hnd hbool
    (fun n ci hci iv hiv => hG.idx n ci iv hci hiv) fuel v hvT
  cases h2 : st₂.constants[c]? with
  | none => rfl
  | some kn =>
    exact absurd (hR _ _ _ _ _ _ hc hrun c kn hnew h2)
      (fun h => h.elim hcT (EraseProof.Machine.Iface6.not_natRegX_of hcX hcr))

/-- **The value branch of `visitMutual` keeps `KnI`, from the program's order**
(`knI_visitMutual_value` with `stay_value_regInP`). Counterpart: MetaRocq's
`erase_constant_body` (`MR E/ErasureFunction.v:1309`) with `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem knI_visitMutual_value_of_orderedP (hG : CoreEnvM E B P decls view cfg)
    (hpre : PreDefsB E B view cfg P) (hinj : KernameInj decls)
    {fuel : Nat} {c : Name} {ci : ConstantInfo} (hci : findDecl decls c = some ci)
    {v₀ : Lean.Expr} (hv0 : ci.value? (allowOpaque := true) = some v₀)
    (hpd : preDef? view cfg ci = none) (hnb : KnNotBlock (evalEnvOf view cfg decls) c)
    (hthm : IsThm ci = false) (hcr : c ≠ ``Nat.rec)
    (hcX : ¬ EraseProof.Machine.Iface6.NatIntX c) (hnat : cfg.nat = .machine)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : EraseProof.Machine.Iface4.RealisedAxV view cfg decls)
    (hall : ∀ d, EraseProof.Machine.Iface6.NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum0 : findConst decls `_inhabitedExprDummy = none)
    (ih : ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg) (KnI (evalEnvOf view cfg decls))
      (visitExpr (m := PureM) fuel x))
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} (hcfg : tc.config = cfg)
    (hK : KnI (evalEnvOf view cfg decls) st) (hnew : st.constants[c]? = none)
    (hrun : (visitMutual (m := PureM) (fuel + 1) c).runPure st tc ⟨decls, view⟩ ps =
      .ok (((), st'), ps')) :
    KnI (evalEnvOf view cfg decls) st' :=
  knI_visitMutual_value hG hinj hci hv0 hpd hnb ih
    (stay_value_regInP hG hpre hci hpd hthm hcr hcX hnat hirr hrax hall hint hdum0 v₀ hv0)
    hcfg hK hnew hrun

/-- **The pre-definition run does not register the constant**, from the program's order, at
every start state. Counterpart: MetaRocq's
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem stay_pre_regInP (hG : CoreEnvM E B P decls view cfg)
    (hpre : PreDefsB E B view cfg P) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci) (hone : ci.all = [c]) (hcr : c ≠ ``Nat.rec)
    (hcX : ¬ NatIntX c) (hnat : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum0 : findConst decls `_inhabitedExprDummy = none) {fuel : Nat}
    {p : Lean.Expr} (hp : preDef? view cfg ci = some p) :
      ∀ {sb st₂ : ErasureState} {tc' : TravCtx} {p₀ p₂ : PureState} {t : LBTerm},
      (tc'.fixvars.bind fun m => m[c]?).isSome = true → tc'.config = cfg →
      sb.constants[c]? = none →
      (visitExpr (m := PureM) fuel p).runPure sb tc' ⟨decls, view⟩ p₀ = .ok ((t, st₂), p₂) →
      st₂.constants[c]? = none := by
  intro sb st₂ tc' p₀ p₂ t hfb hc hnew hrun
  obtain ⟨hext, hnd, hbool⟩ := frame_sides hG
  have hN := axBranch_natIntX hrax hall (axBranch_of_none hdum0)
  have hX := not_reaches_natIntX hcX hN
  have hpT : InT (fun d => (fun d => ¬ Reaches ⟨decls, view⟩ cfg d c) d ∨ d = c) p := by
    intro d hd
    by_cases hdc : d = c
    · exact .inr hdc
    · exact .inl (hp_of_ordered hG hpre (hN _ (.inl rfl)) hdum0 hci hp d hd
        (by rw [hone, List.mem_singleton]; exact hdc))
  have hR := regIn_preScope (pc := ⟨decls, view⟩) (σ := evalEnvOf view cfg decls) (c := c) hX
    tClosedA_notReach hnat hint rfl hirr hext hnd hbool (fun n ci hci iv hiv => hG.idx n ci iv hci hiv)
    fuel p hpT
  cases h2 : st₂.constants[c]? with
  | none => rfl
  | some kn =>
    exact absurd (hR _ _ _ _ _ _ ⟨hc, hfb⟩ hrun c kn hnew h2)
      (fun h => h.elim (fun h' => h' (.refl c)) (not_natRegX_of hcX hcr))

/-- **`HMutE` from `MutEnvMRA` and facts of the closure.** Counterpart: MetaRocq's
`erase_global_deps` (`MR E/ErasureFunction.v:1602`) with MetaRocq's `fresh_global`
(`MR common/theories/EnvironmentTyping.v`). -/
theorem hMutE_ofA (hG : CoreEnvM E B P decls view cfg) {Q : Lean.Expr → Prop}
    (hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q) (hinj : KernameInj decls)
    (hnat : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum0 : findConst decls `_inhabitedExprDummy = none)
    (hrecD : ∀ d, findDecl decls ``Nat.rec ≠ some (.defnInfo d)) :
    HMutE decls view cfg := by
  intro i ih c ci hci hem hthm hcr st tc ps st' ps' hcfg hK hnew hrun
  cases i with
  | zero =>
    rw [visitMutual] at hrun
    cases hrun
  | succ fuel =>
  have hnb : KnNotBlock (evalEnvOf view cfg decls) c :=
    knNotBlock_of_emits (σ := evalEnvOf view cfg decls) hG.bn hci hem
  have ihf : ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg) (KnI (evalEnvOf view cfg decls))
      (visitExpr (m := PureM) fuel x) := ih fuel (Nat.le_succ _)
  by_cases hax : AxBranch ⟨decls, view⟩ cfg c
  · exact InvIn.visitMutual_axiomK hinj hax
      (by show (findDecl decls c).isSome = true; rw [hci]; rfl) hnb
      (regAlone_of_axBranch rfl hax) st tc ps () st' ps' hcfg hK hrun
  · have hcX : ¬ NatIntX c := fun h =>
      hax (axBranch_natIntX hrax hall (axBranch_of_none hdum0) c h)
    rcases hpd : preDef? view cfg ci with _ | p
    · cases hv : ci.value? (allowOpaque := true) with
      | none => exact absurd (axBranch_of_noValue hci hem hv) hax
      | some v₀ =>
        exact knI_visitMutual_value_of_orderedP hG hM.pre hinj hci hv hpd hnb hthm hcr hcX hnat hirr
          hrax hall hint hdum0 ihf hcfg hK hnew hrun
    · obtain ⟨hm, hname⟩ := findDecl_eq_some hci
      obtain ⟨hself, -⟩ := hM.pre.pre _ (findDecl_eq_some (hG.sub _ hm)).1 _ hpd
      by_cases hlen : ci.all.length = 1
      · have hone : ci.all = [c] := by
          obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hlen
          rw [ha, List.mem_singleton] at hself
          rw [ha, ← hself, hname]
        exact knI_visitMutual_fix hG hinj hone hci hpd hnb ihf
          (stay_pre_regInP hG hM.pre hci hone hcr hcX hnat hirr hrax hall hint hdum0 hpd) hcfg hK hnew hrun
      · exact knI_visitMutual_block hG hM.pre hinj hnat hirr hrax hall hint hdum0 hrecD ihf hcfg hci hpd hlen hK hnew hrun

end

end EraseProof.Machine.Iface9
