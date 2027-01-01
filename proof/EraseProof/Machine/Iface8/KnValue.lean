import EraseProof.Machine.Iface4.MutualValN
import EraseProof.Machine.Iface6.MutualNR
import EraseProof.Machine.Iface8.HMutCex

/-!
# The value and fixpoint branches of `visitMutual` keep `KnI`

`knI_visitMutual_value`: `visitMutual (fuel + 1) c` at a declaration of the closure with a value
and no compiled pre-definition, that is no block name, keeps `KnI` from a state that does not
register `c`, when the runs of `visitExpr fuel` keep `KnI` (`ih`) and do not register `c` on the
value (`hstay`, the registration frame of `stay_value_of_ordered`, which needs no state
invariant: `regIn_scopeTA`). The walk is `visitMutualN_value` with `KnI` in place of
`StateOKMX`: the axiom branch by `InvIn.addAxiom`, the value branch by `KnI.pushReg`.

Counterpart: MetaRocq's `erase_constant_body` (`MR E/ErasureFunction.v:1309`), the `tFix` case of
MetaRocq's `erase` (`MR E/ErasureFunction.v:1022`) and MetaRocq's `fresh_global`
(`MR common/theories/EnvironmentTyping.v`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface8

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame EraseProof.Machine.Iface4 EraseProof.Machine.Iface7

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The value branch of `visitMutual` keeps `KnI`**. Counterpart: MetaRocq's `erase_constant_body`
(`MR E/ErasureFunction.v:1309`). -/
theorem knI_visitMutual_value (hG : CoreEnvM E B P decls view cfg) (hinj : KernameInj decls)
    {fuel : Nat} {c : Name} {ci : ConstantInfo} (hci : findDecl decls c = some ci)
    {v₀ : Lean.Expr} (hv0 : ci.value? (allowOpaque := true) = some v₀)
    (hpd : preDef? view cfg ci = none) (hnb : KnNotBlock (evalEnvOf view cfg decls) c)
    (ih : ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg) (KnI (evalEnvOf view cfg decls))
      (visitExpr (m := PureM) fuel x))
    (hstay : ∀ {sb st₂ : ErasureState} {tc' : TravCtx} {p₀ p₂ : PureState} {t : LBTerm},
      tc'.config = cfg → sb.constants[c]? = none →
      (visitExpr (m := PureM) fuel v₀).runPure sb tc' ⟨decls, view⟩ p₀ = .ok ((t, st₂), p₂) →
      st₂.constants[c]? = none)
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} (hcfg : tc.config = cfg)
    (hK : KnI (evalEnvOf view cfg decls) st) (hnew : st.constants[c]? = none)
    (hrun : (visitMutual (m := PureM) (fuel + 1) c).runPure st tc ⟨decls, view⟩ ps =
      .ok (((), st'), ps')) :
    KnI (evalEnvOf view cfg decls) st' := by
  have hdv : TravFrame.declView view cfg ci = ci := by
    unfold TravFrame.declView
    rw [hpd]
    cases ci <;> rfl
  have hciP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hci
  obtain ⟨hmP, hname⟩ := findDecl_eq_some hciP
  have hall : ci.all.length = 1 := by
    rw [(NonRec.ProgEnv.scoped hG.prog hmP
      (NonRec.single_of_phase (hG.phase _ (findDecl_eq_some hci).1) hpd) hv0).1]; rfl
  -- an axiom: `addAxiom` registers it
  have haxiom : ∀ {sd : ErasureState}, sd.constants = st.constants →
      sd.inductives = st.inductives → sd.gdecls = st.gdecls →
      (ci.value? (allowOpaque := true) = none ∨ axiomatized view cfg ci = true) →
      (addAxiom (m := PureM) c).runPure sd tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
      KnI (evalEnvOf view cfg decls) st' := by
    intro sd hcd hid hgd _ hrun
    exact InvIn.addAxiom (C := fun tc => tc.config = cfg) hinj (by show (findDecl decls c).isSome = true; rw [hci]; rfl) hnb
      (.of_eq hci hall) sd tc ps ()
      st' ps' hcfg (knI_reads _ st sd hcd hid hgd hK) hrun
  rw [visitMutual, runPure_read_bind, runPure_bind, show (liftM (Backend.declInfo? (m := PureM) tc.config c) :
      EraseT PureM _).runPure st tc ⟨decls, view⟩ ps = .ok ((some ci, st), ps) by
    show Except.ok (((findConst decls c).map (TravFrame.declView view tc.config), st), ps) = _
    rw [show findConst decls c = findDecl decls c from rfl, hci, hcfg]
    show Except.ok ((some (TravFrame.declView view cfg ci), st), ps) = _
    rw [hdv], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (getOrFail (m := PureM) (some ci)
    (toString "visitMutual: unknown constant " ++ toString c)).runPure st tc ⟨decls, view⟩ ps =
      .ok ((ci, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.inlineAttr? (m := PureM) c) : EraseT PureM _).runPure st
    tc ⟨decls, view⟩ ps = .ok ((view.inlineAttr? c, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.inlineAttr? (m := PureM) c) : EraseT PureM _).runPure st
    tc ⟨decls, view⟩ ps = .ok ((view.inlineAttr? c, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  simp only [hall, beq_self_eq_true, Bool.true_and, ↓reduceIte] at hrun
  generalize view.inlineAttr? c = ia at hrun
  rcases ia with _ | ⟨_ | _ | _ | _ | _⟩ <;> simp only [↓reduceIte, Bool.false_eq_true] at hrun
  -- the `@[inline]` bookkeeping before the value touches only `inlinings`
  all_goals first
    | (rw [runPure_bind] at hrun
       replace hrun := OracleWhnf.ok_of_bind hrun
       obtain ⟨⟨⟨_, sa⟩, pa⟩, h1, hrun⟩ := hrun
       obtain ⟨ca, ia, ga, hpa⟩ := KeepsCG.log (pc := ⟨decls, view⟩) _ _ _ _ _ _ _ h1
       subst pa
       dsimp only at hrun
       rw [runPure_bind] at hrun
       replace hrun := OracleWhnf.ok_of_bind hrun
       obtain ⟨⟨⟨_, sb⟩, pb⟩, h2, hrun⟩ := hrun
       obtain ⟨cb, ib, gb, hpb⟩ :=
         KeepsCG.modify (pc := ⟨decls, view⟩) (fun _ => ⟨rfl, rfl, rfl⟩) _ _ _ _ _ _ h2
       subst pb
       dsimp only at hrun
       have hcb : sb.constants = st.constants := cb.trans ca
       have hib : sb.inductives = st.inductives := ib.trans ia
       have hgb : sb.gdecls = st.gdecls := gb.trans ga
       clear ca ia ga cb ib gb h1 h2)
    | (obtain ⟨sb, hsb⟩ : ∃ sb, sb = st := ⟨st, rfl⟩
       rw [← hsb] at hrun
       have hcb : sb.constants = st.constants := by rw [hsb]
       have hib : sb.inductives = st.inductives := by rw [hsb]
       have hgb : sb.gdecls = st.gdecls := by rw [hsb]
       clear hsb)
  all_goals
    rw [runPure_bind, show (liftM (Backend.isExtern (m := PureM) c) : EraseT PureM Bool).runPure sb
      tc ⟨decls, view⟩ ps = .ok ((view.isExtern c, sb), ps) from rfl, ok_bind'] at hrun
    dsimp only at hrun
    rw [runPure_read_bind, hcfg] at hrun
  all_goals
    rcases hv : ci.value? (allowOpaque := true) with _ | v <;> cases hie : view.isExtern c <;>
      cases hext : cfg.1 <;> simp only [hv, hie, hext] at hrun
  all_goals try first
    | (rw [runPure_bind] at hrun
       replace hrun := OracleWhnf.ok_of_bind hrun
       obtain ⟨⟨⟨_, sd⟩, pd⟩, h1, hrun⟩ := hrun
       obtain ⟨cd, id, gd, hpd⟩ := KeepsCG.log (pc := ⟨decls, view⟩) _ _ _ _ _ _ _ h1
       subst pd
       dsimp only at hrun
       exact haxiom (cd.trans hcb) (id.trans hib) (gd.trans hgb)
         (by first
           | exact .inl hv
           | exact .inr (by simp [axiomatized, hall, hname, hie, hext] ; rfl)) hrun)
    | (rw [runPure_bind] at hrun
       replace hrun := OracleWhnf.ok_of_bind hrun
       obtain ⟨⟨⟨_, sb⟩, pd⟩, h1, hrun⟩ := hrun
       obtain ⟨cd, id, gd, hpd⟩ := KeepsCG.log (pc := ⟨decls, view⟩) _ _ _ _ _ _ _ h1
       subst pd
       dsimp only at hrun
       replace hcb := cd.trans hcb
       replace hib := id.trans hib
       replace hgb := gd.trans hgb
       clear cd id gd h1)
  -- a definition or an opaque: its value is erased in the empty context, then registered
  all_goals
    have hnr := isRecursiveDecl_false hG.prog hciP
      (NonRec.single_of_phase (hG.phase _ (findDecl_eq_some hci).1) hpd) hv
    have hval : ci.value! (allowOpaque := true) = v := by cases ci <;> cases hv <;> rfl
    have hno : name_occurs (m := PureM) c v = false := by
      rw [name_occurs_eq]
      unfold isRecursiveDecl at hnr
      simp only [Bool.or_eq_false_iff, hall, hval, hname] at hnr
      exact hnr.2
    simp only [Option.getD_some, hno, Bool.not_false, ↓reduceIte] at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨e0, s0⟩, p0⟩, hg0, hrun⟩ := OracleWhnf.ok_of_bind hrun
    cases hg0
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨t, st₂⟩, ps₂⟩, hW, hrun⟩ := OracleWhnf.ok_of_bind hrun
    rw [runPure_withReader, runPure_read_bind, runPure_bind] at hW
    obtain ⟨⟨⟨v₁, s₁⟩, p₁⟩, hp, hW⟩ := OracleWhnf.ok_of_bind hW
    cases hp
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨_, st₃⟩, ps₃⟩, hm, hrun⟩ := OracleWhnf.ok_of_bind hrun
    cases hm
    obtain ⟨hc', hi', hg', hps⟩ := (by
      repeat' first
        | with_reducible_and_instances first
          | exact KeepsCG.pure _
          | exact KeepsCG.get
          | exact KeepsCG.log _
          | exact KeepsCG.isInstance _
          | refine KeepsCG.modify fun _ => ⟨rfl, rfl, rfl⟩
          | refine KeepsCG.read_bind fun _ => ?_
          | refine KeepsCG.bind ?_ fun _ => ?_
          | refine KeepsCG.ite (fun _ => ?_) (fun _ => ?_) : KeepsCG ⟨decls, view⟩ _) _ _ _ _ _ _ hrun
    dsimp only at hW
    rw [hv0] at hv
    cases hv
    have hKb : KnI (evalEnvOf view cfg decls) sb := knI_reads _ st sb hcb hib hgb hK
    have hK₂ := ih _ sb _ ps t st₂ ps₂ (by exact hcfg) hKb hW
    have hnew₂ : st₂.constants[c]? = none := hstay (by exact hcfg) (by rw [hcb]; exact hnew) hW
    exact knI_reads _ _ st' hc' hi' hg' (hK₂.pushReg hinj (by show (findDecl decls c).isSome = true; rw [hci]; rfl) hnb
      (.of_eq hci hall) hnew₂ _)


/-- **The value run does not register the constant**, from the program's order, at every start
state (`stay_value_of_ordered` by `regIn_scopeTA` alone, without `StateOKMX`).
Counterpart: `erase_global_deps_fresh` (`MR E/ErasureFunctionProperties.v:1206`). -/
theorem stay_value_regIn (hG : CoreEnvM E B P decls view cfg) {Q : Lean.Expr → Prop}
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci) (hthm : IsThm ci = false) (hcr : c ≠ ``Nat.rec)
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
    (EraseProof.Machine.Iface6.hv_of_ordered hG (hM.pre.toB hG.prog) (hN _ (.inl rfl)) hdum0 hci
      (hM.pre.single_of (findDecl_eq_some (hG.sub _ (findDecl_eq_some hci).1)).1) hthm hv)
  have hR := EraseProof.Machine.Iface6.regIn_scopeTA (pc := ⟨decls, view⟩)
    (σ := evalEnvOf view cfg decls) hXT hTc hnat hint rfl hirr hext hnd hbool
    (fun n ci hci iv hiv => hG.idx n ci iv hci hiv) fuel v hvT
  cases h2 : st₂.constants[c]? with
  | none => rfl
  | some kn =>
    exact absurd (hR _ _ _ _ _ _ hc hrun c kn hnew h2)
      (fun h => h.elim hcT (EraseProof.Machine.Iface6.not_natRegX_of hcX hcr))

/-- **The value branch of `visitMutual` keeps `KnI`, from the program's order**
(`knI_visitMutual_value` with `stay_value_regIn`). Counterpart: `erase_constant_body`
(`MR E/ErasureFunction.v:1309`) with `erase_global_deps_fresh`
(`MR E/ErasureFunctionProperties.v:1206`). -/
theorem knI_visitMutual_value_of_ordered (hG : CoreEnvM E B P decls view cfg) {Q : Lean.Expr → Prop}
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q) (hinj : KernameInj decls)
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
    (stay_value_regIn hG hM hci hthm hcr hcX hnat hirr hrax hall hint hdum0 v₀ hv0)
    hcfg hK hnew hrun

end

end EraseProof.Machine.Iface8
