import EraseProof.Machine.Iface8.KnFix

/-!
# The condition on `visitMutual` at the emitted constants

`KnI` is the invariant for distinct kernames (`Iface7/KnFrame.lean`). `HMutE decls view cfg` says
that `visitMutual` keeps `KnI` at the constants that the traversal registers through it: the
constants of the closure that emit a λ□ constant (`EmitsConst`), other than theorems and `Nat.rec`.
A theorem is a proof, which the oracle erases, and `visitRec` treats `Nat.rec`. The condition does
not speak of inductives, whose names may be block names. `Iface8/KnAllI.lean` has `HMutE` as a
premise.

`axBranch_of_noValue`: an emitted constant without a value takes the axiom branch of `visitMutual`.

Counterpart: MetaRocq's `erase_global_deps` (`MR E/ErasureFunction.v:1602`) with its `fresh_global`
(`MR common/theories/EnvironmentTyping.v`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface8

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps
  TravFrame EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Iface7

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The pre-definition run does not register the constant**, from the program's order, at
every start state (`stay_pre_of_ordered` by `regIn_preScope` alone). Counterpart:
`erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem stay_pre_regIn (hG : CoreEnvM E B P decls view cfg) {Q : Lean.Expr → Prop}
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
    · exact .inl (hp_of_ordered hG (hM.pre.toB hG.prog) (hN _ (.inl rfl)) hdum0 hci hp d hd
        (hM.pre.not_mem_all (findDecl_eq_some (hG.sub _ (findDecl_eq_some hci).1)).1 hp
          (findDecl_eq_some hci).2 hdc))
  have hR := regIn_preScope (pc := ⟨decls, view⟩) (σ := evalEnvOf view cfg decls) (c := c) hX
    tClosedA_notReach hnat hint rfl hirr hext hnd hbool (fun n ci hci iv hiv => hG.idx n ci iv hci hiv)
    fuel p hpT
  cases h2 : st₂.constants[c]? with
  | none => rfl
  | some kn =>
    exact absurd (hR _ _ _ _ _ _ ⟨hc, hfb⟩ hrun c kn hnew h2)
      (fun h => h.elim (fun h' => h' (.refl c)) (not_natRegX_of hcX hcr))

/-- **`visitMutual` keeps `KnI` at the emitted constants**: at every fuel `i` such that the runs of
`visitExpr` at the fuels up to `i` keep `KnI`, every run of `visitMutual i c` from a state with
`KnI` that does not register `c` ends in a state with `KnI`. Here `c` is a constant of the closure
that emits a λ□ constant, other than theorems and `Nat.rec`. Counterpart: none. -/
def HMutE (decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) : Prop :=
  ∀ i, (∀ j ≤ i, ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg)
      (KnI (evalEnvOf view cfg decls)) (visitExpr (m := PureM) j x)) →
    ∀ c ci, findDecl decls c = some ci → EmitsConst ci = true → IsThm ci = false →
    c ≠ ``Nat.rec →
    ∀ st tc ps st' ps', tc.config = cfg → KnI (evalEnvOf view cfg decls) st →
    st.constants[c]? = none →
    (visitMutual (m := PureM) i c).runPure st tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
    KnI (evalEnvOf view cfg decls) st'

/-- An emitted constant without a value is an axiom, which takes the axiom branch. -/
theorem axBranch_of_noValue {c : Name} {ci : ConstantInfo} (hci : findDecl decls c = some ci)
    (hem : EmitsConst ci = true) (hv : ci.value? (allowOpaque := true) = none) :
    AxBranch ⟨decls, view⟩ cfg c := by
  intro ci' ps ps' h
  rw [declInfo?_run] at h
  have h' : (findConst decls c).map (declInfoOf view cfg) = some ci' := by
    injection h with h
    injection h with h
  rw [show findConst decls c = findDecl decls c from rfl, hci] at h'
  cases h'
  cases ci with
  | axiomInfo a => exact ⟨rfl, .inl rfl⟩
  | defnInfo _ => cases hv
  | thmInfo _ => cases hv
  | opaqueInfo _ => cases hv
  | quotInfo _ => cases hem
  | inductInfo _ => cases hem
  | ctorInfo _ => cases hem
  | recInfo _ => cases hem

/-- **`HMutE` from the facts of the bundles.** Counterpart: `erase_global_deps`
(`MR E/ErasureFunction.v:1602`) with `fresh_global` (MetaRocq,
`MR common/theories/EnvironmentTyping.v`). -/
theorem hMutE_of (hG : CoreEnvM E B P decls view cfg) {Q : Lean.Expr → Prop}
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q) (hinj : KernameInj decls)
    (hnat : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum0 : findConst decls `_inhabitedExprDummy = none) :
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
        exact knI_visitMutual_value_of_ordered hG hM hinj hci hv hpd hnb hthm hcr hcX hnat hirr
          hrax hall hint hdum0 ihf hcfg hK hnew hrun
    · have hone : ci.all = [c] := by
        obtain ⟨hm, hn⟩ := findDecl_eq_some hci
        cases ci with
        | defnInfo d => exact hn ▸ hM.pre.single d (findDecl_eq_some (hG.sub _ hm)).1
        | _ => simp [preDef?] at hpd
      exact knI_visitMutual_fix hG hinj hone hci hpd hnb ihf
        (stay_pre_regIn hG hM hci hcr hcX hnat hirr hrax hall hint hdum0 hpd) hcfg hK hnew hrun

end

end EraseProof.Machine.Iface8
