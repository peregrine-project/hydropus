import EraseProof.Machine.Iface6.StepsN
import EraseProof.Machine.Iface4.MutualValN
import EraseProof.Machine.Iface4.MutualFixN

/-!
# The value and fixpoint branches of `visitMutual` at the restricted hypothesis

`visitMutualNR_value`: the value branch of `visitMutual` with the induction hypothesis
`ExprSpecNR` (`Iface6/StepsN.lean`), concluding `MutualSpecNR`. The call of the hypothesis on the
value uses `FixUs` (the context has no fix variables) and `R` of the start state with no fix
variables.

Counterpart: `erase_constant_body` (`MR E/ErasureFunction.v:1309`) in the `ConstantDecl` step of
`erase_global_deps` (`MR E/ErasureFunction.v:1602`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps StateLemmas TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The value branch of `visitMutual` at the restricted hypothesis** `ExprSpecNR`: the value is erased in a context without
fix variables (so `FixUs` holds) from a state with the constants, inductives and λ□ environment of
the start state, which keeps `R` with no fix variables (`hRc`); the scope fact is `hstay` (given by
the registration scope, `regIn_scopeTA`). Counterpart: `erase_constant_body` (`MR E/ErasureFunction.v:1309`). -/
theorem visitMutualNR_value (hG : CoreEnvM E B P decls view cfg) (hinj : KernameInj decls)
    {fuel : Nat} {c : Name} {ci : ConstantInfo} (hci : findDecl decls c = some ci)
    (hem : EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)
    (hnt : ∀ v, findDecl decls c ≠ some (.thmInfo v)) (hcr : c ≠ ``Nat.rec)
    (hpd : preDef? view cfg ci = none) (hcs : casesInfo? decls c = none)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    {Q : Lean.Expr → Prop} (hQread : ∀ ci ∈ decls, ∀ x, ReadExpr decls ci x → Q x)
    {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (hRc : ∀ st st' fv, st'.constants = st.constants → st'.inductives = st.inductives →
      st'.gdecls = st.gdecls → R st fv → R st' none)
    (ih : ∀ e, ExprSpecNR E B view cfg decls R Q fuel e)
    (hstay : ∀ v, ci.value? (allowOpaque := true) = some v →
      ∀ {sb st₂ : ErasureState} {tc' : TravCtx} {p₀ p₂ : PureState} {t : LBTerm},
      tc'.config = cfg →
      StateOKMX E B (evalEnvOf view cfg decls) sb → sb.constants[c]? = none →
      (visitExpr (m := PureM) fuel v).runPure sb tc' ⟨decls, view⟩ p₀ = .ok ((t, st₂), p₂) →
      st₂.constants[c]? = none) :
    MutualSpecNR E B view cfg decls R (fuel + 1) c := by
  intro st tc ps st' ps' hcfg _ _ _ hok hR hnew hrun
  have hdv : TravFrame.declView view cfg ci = ci := by
    unfold TravFrame.declView
    rw [hpd]
    cases ci <;> rfl
  have hciP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hci
  obtain ⟨hmP, hname⟩ := findDecl_eq_some hciP
  have hnb : KnNotBlock (evalEnvOf view cfg decls) c := by
    rcases hem with hem | ⟨q, rfl, hk⟩
    · exact knNotBlock_of_emits hG.bn hci hem
    · exact quot_knNotBlock hG.prog hciP hk
  have hci' : ci ∈ decls := (findDecl_eq_some hci).1
  have hthm : IsThm ci = false := by
    cases ci with
    | thmInfo v => exact absurd hci (hnt v)
    | _ => rfl
  have hall : ci.all.length = 1 := by
    cases hv : ci.value? (allowOpaque := true) with
    | some v =>
      rw [(NonRec.ProgEnv.scoped hG.prog hmP (NonRec.single_of_phase (hG.phase _ hci') hpd) hv).1]; rfl
    | none =>
      rcases hem with hem | ⟨q, rfl, -⟩
      · cases ci <;> simp_all [ConstantInfo.value?, EmitsConst, ConstantInfo.all]
      · rfl
  -- an axiom: `addAxiom` registers it
  have haxiom : ∀ {sd : ErasureState}, sd.constants = st.constants →
      sd.inductives = st.inductives → sd.gdecls = st.gdecls →
      (ci.value? (allowOpaque := true) = none ∨ axiomatized view cfg ci = true) →
      (addAxiom (m := PureM) c).runPure sd tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
        ps.next ≤ ps'.next ∧ ∃ kn, st'.constants[c]? = some kn := by
    intro sd hcd hid hgd hax hrun
    obtain ⟨st'', hrun'', hc'', hok'', hext''⟩ :=
      addAxiom_okX (StateOKMX.congr hok hcd hid hgd) hinj hci hnb (by rw [hcd]; exact hnew) hcr hall hax
    rw [hrun''] at hrun
    cases hrun
    exact ⟨hok'', by rw [← hgd]; exact hext'', Nat.le_refl _,
      toKername c, by rw [hc'']; exact Erasure.AssocMap.getElem?_insert_self⟩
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
    have hax : axiomatized view cfg ci = false := by
      first
        | (simp [axiomatized, hall, hname, hie, hext]; done)
        | (simp [axiomatized, hall, hname, hie, hext]; rfl)
    have hnr := isRecursiveDecl_false hG.prog hciP (NonRec.single_of_phase (hG.phase _ hci') hpd) hv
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
    have hread := value_readM hci hv hthm hcs
    have hvcl : FVarsIn (fun _ => False) v := hD.closed ci hci' v (.inl hread)
    have hmfv : FrameM.MachineFreeM cfg v := hD.mf ci hci' v hread
    have hqv : Q v := hQread ci hci' v hread
    have hW' : (visitExpr (m := PureM) fuel v).runPure sb
        (⟨tc.lctx, List.nil, none, tc.config, c⟩ : TravCtx) ⟨decls, view⟩ ps =
          .ok ((t, st₂), ps₂) := by
      rw [← hW]
      exact (((FrameM.trav hD fuel).expr (S := fun _ => False) ⟨hvcl, hmfv⟩ sb ps
        (⟨tc.lctx, List.nil, none, tc.config, c⟩ : TravCtx)
        tc.locals List.nil hcfg (fun _ h => h.elim) (fun _ h => h.elim)).1).symm
    have hctx0 : CtxOK E B ci.levelParams (.nil : Metalean.Ctx ζ ci.levelParams.length 0 0) List.nil
        cfg (⟨tc.lctx, List.nil, none, tc.config, c⟩ : TravCtx) ps :=
      ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, (fun _ _ h => by cases h), hcfg⟩
    obtain ⟨e₀, T₀, htr, hty⟩ := ProgEnv.value_typed hG.prog hG.wf hmP hv hthm
    have hokb := StateOKMX.congr hok hcb hib hgb
    obtain ⟨her, hdeps, hok₂, hx₂, hn₂⟩ := ih v hqv (fun _ _ _ _ h => by cases h) htr ⟨T₀, hty⟩
      hctx0 hokb (hRc _ _ _ hcb hib hgb hR) hW'
    have hnew₂ : st₂.constants[c]? = none :=
      hstay v hv (tc' := ⟨tc.lctx, List.nil, none, tc.config, c⟩) hcfg hokb
        (by rw [hcb]; exact hnew) hW'
    have hd : ErasesDeclMR E B (evalEnvOf view cfg decls) ci ⟨some t⟩ := by
      unfold ErasesDeclMR
      rw [hv]
      exact .inr (.inl ⟨hax, hpd, t, rfl, her⟩)
    obtain ⟨hok₃, hext₃⟩ := Trav.M.StateOKMX.register hok₂ hinj hci hnb hnew₂ hcr (.of_eq hci hall) hd fun b hb => by
      cases hb
      refine ⟨hdeps, by simpa using ErasesM.closed htr her.toM, fun x => ?_⟩
      cases hx : hasFVar x t
      · rfl
      · exact (ErasesM.hasFVar_of her.toM (fun _ => False) (fun _ _ h => nomatch h)
          (KFV.of_fvarsIn hvcl) x hx).elim
    refine ⟨StateOKMX.congr hok₃ hc' hi' hg', ?_, hps ▸ hn₂, toKername c, ?_⟩
    · rw [hg', ← hgb]
      exact LenvExt.trans hx₂ hext₃
    · rw [hc']
      exact Erasure.AssocMap.getElem?_insert_self


/-- **The fixpoint branch of `visitMutual` at the restricted hypothesis** `ExprSpecNR`: the pre-definition's fix-variable occurrences are at the
definition's levels (`PreDefsOK`'s `ConstAt`), and the state predicate holds with the constant bound
as a fix variable (`hRc`). The premise `hstay` says that erasing the pre-definition, in a
traversal context of the configuration that binds the constant as a fix variable, does not register
the constant. (In a context without that fix variable a run on a recursive pre-definition
registers the constant through `visitConst`, so the premise is asked only of the contexts the
branch builds.) Counterpart: the `tFix` case of `erase` (`MR E/ErasureFunction.v:1022`). -/
theorem visitMutualNR_fix (hG : CoreEnvM E B P decls view cfg) {Q : Lean.Expr → Prop}
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (ih : ∀ e, ExprSpecNR E B view cfg decls R Q fuel e) {c : Name} {ci : ConstantInfo}
    {p : Lean.Expr} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState}
    (hcfg : tc.config = cfg)
    (hcs : casesInfo? decls c = none) (hci : findDecl decls c = some ci)
    (hp : preDef? view cfg ci = some p) (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (hnew : st.constants[c]? = none) (hcr : c ≠ ``Nat.rec)
    (hstay : ∀ {sb st₂ : ErasureState} {tc' : TravCtx} {p₀ p₂ : PureState} {t : LBTerm},
      (tc'.fixvars.bind fun m => m[c]?).isSome = true → tc'.config = cfg →
      StateOKMX E B (evalEnvOf view cfg decls) sb → sb.constants[c]? = none →
      (visitExpr (m := PureM) fuel p).runPure sb tc' ⟨decls, view⟩ p₀ = .ok ((t, st₂), p₂) →
      st₂.constants[c]? = none)
    (hRc : ∀ st st' fv y, st'.constants = st.constants → st'.inductives = st.inductives →
      st'.gdecls = st.gdecls → R st fv → R st' (some (Erasure.AssocMap.ofList [(c, y)])))
    (hR : R st tc.fixvars)
    (hrun : (visitMutual (m := PureM) (fuel + 1) c).runPure st tc ⟨decls, view⟩ ps =
      .ok (((), st'), ps')) :
    StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next ∧ ∃ kn, st'.constants[c]? = some kn := by
  obtain ⟨d, rfl⟩ : ∃ d, ci = .defnInfo d := by
    cases ci with
    | defnInfo d => exact ⟨d, rfl⟩
    | _ => simp [preDef?] at hp
  have hciP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hci
  obtain ⟨hmP, hname⟩ := findDecl_eq_some hciP
  have hci' : ConstantInfo.defnInfo d ∈ decls := (findDecl_eq_some hci).1
  have hnb : KnNotBlock (evalEnvOf view cfg decls) c := knNotBlock_of_emits hG.bn hci rfl
  have hall : d.all = [c] := by
    rw [← hname]; exact hM.pre.single _ hmP
  have hocclam : nameOccurs d.name p = true ∧ p.isLambda = true := by
    simp only [preDef?] at hp
    split at hp
    · split at hp
      · rename_i hcond
        cases hp
        simp only [Bool.and_eq_true] at hcond
        have h1 := hcond.1.2
        rw [hall] at h1
        simpa using And.intro h1 hcond.2
      · cases hp
    · cases hp
  obtain ⟨hocc, hlam⟩ := hocclam
  have hlen : (ConstantInfo.defnInfo d).all.length = 1 := by
    rw [show (ConstantInfo.defnInfo d).all = d.all from rfl, hall]; rfl
  have hcsN : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩
      (ConstantInfo.defnInfo d).name).isNone := by simp [EvalEnv.casesOn?, hname, hcs]
  obtain ⟨-, hpcl, hpq, hpmf⟩ := hM.preRead _ hci' (fun h => h) p hp hcsN
  obtain ⟨P₁, P₀, hsplit⟩ := List.append_of_mem hmP
  obtain ⟨-, hcat, pM, TM, hptr, -, hpty⟩ := hM.pre P₁ _ P₀ p hsplit hp
  obtain ⟨η, hBc, -⟩ := ProgEnv.lookup_def hG.prog hciP
  obtain ⟨-, -, -, tf, -, htf, -⟩ := ProgEnv.lookup hG.prog hG.wf hciP
  have hdv : TravFrame.declView view cfg (.defnInfo d) = .defnInfo { d with value := p } := by
    unfold TravFrame.declView
    rw [hp]
  -- an axiom: `addAxiom` registers it
  have haxiom : ∀ {sd : ErasureState}, sd.constants = st.constants →
      sd.inductives = st.inductives → sd.gdecls = st.gdecls →
      axiomatized view cfg (.defnInfo d) = true →
      (addAxiom (m := PureM) c).runPure sd tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
        ps.next ≤ ps'.next ∧ ∃ kn, st'.constants[c]? = some kn := by
    intro sd hcd hid hgd hax hrun
    obtain ⟨st'', hrun'', hc'', hok'', hext''⟩ :=
      addAxiom_okX (StateOKMX.congr hok hcd hid hgd) hM.inj hci hnb (by rw [hcd]; exact hnew) hcr hlen
        (.inr hax)
    rw [hrun''] at hrun
    cases hrun
    exact ⟨hok'', by rw [← hgd]; exact hext'', Nat.le_refl _,
      toKername c, by rw [hc'']; exact Erasure.AssocMap.getElem?_insert_self⟩
  rw [visitMutual, runPure_read_bind, runPure_bind, show (liftM (Backend.declInfo? (m := PureM)
      tc.config c) : EraseT PureM _).runPure st tc ⟨decls, view⟩ ps =
        .ok ((some (.defnInfo { d with value := p }), st), ps) by
    show Except.ok (((findConst decls c).map (TravFrame.declView view tc.config), st), ps) = _
    rw [show findConst decls c = findDecl decls c from rfl, hci, hcfg]
    show Except.ok ((some (TravFrame.declView view cfg (.defnInfo d)), st), ps) = _
    rw [hdv], ok_bind'] at hrun
  generalize hci₁ : ConstantInfo.defnInfo { d with value := p } = ci₁ at hrun
  have hall₁ : ci₁.all = [c] := by rw [← hci₁]; exact hall
  have hname₁ : ci₁.name = c := by rw [← hci₁]; exact hname
  have hv₁ : ci₁.value? (allowOpaque := true) = some p := by rw [← hci₁]; rfl
  have hv₁' : ci₁.value! (allowOpaque := true) = p := by rw [← hci₁]; rfl
  have hlen₁ : ci₁.all.length = 1 := by rw [hall₁]; rfl
  dsimp only at hrun
  rw [runPure_bind, show (getOrFail (m := PureM) (some ci₁)
    (toString "visitMutual: unknown constant " ++ toString c)).runPure st tc ⟨decls, view⟩ ps =
      .ok ((ci₁, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.inlineAttr? (m := PureM) c) : EraseT PureM _).runPure
    st tc ⟨decls, view⟩ ps = .ok ((view.inlineAttr? c, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.inlineAttr? (m := PureM) c) : EraseT PureM _).runPure
    st tc ⟨decls, view⟩ ps = .ok ((view.inlineAttr? c, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  simp only [hlen₁, beq_self_eq_true, Bool.true_and, ↓reduceIte] at hrun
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
    rw [runPure_bind, show (liftM (Backend.isExtern (m := PureM) c) : EraseT PureM Bool).runPure
      sb tc ⟨decls, view⟩ ps = .ok ((view.isExtern c, sb), ps) from rfl, ok_bind'] at hrun
    dsimp only at hrun
    rw [runPure_read_bind, hcfg] at hrun
  all_goals
    cases hie : view.isExtern c <;> cases hext : cfg.1 <;> simp only [hv₁, hie, hext] at hrun
  all_goals try first
    | (rw [runPure_bind] at hrun
       replace hrun := OracleWhnf.ok_of_bind hrun
       obtain ⟨⟨⟨_, sd⟩, pd⟩, h1, hrun⟩ := hrun
       obtain ⟨cd, id, gd, hpd⟩ := KeepsCG.log (pc := ⟨decls, view⟩) _ _ _ _ _ _ _ h1
       subst pd
       dsimp only at hrun
       exact haxiom (cd.trans hcb) (id.trans hib) (gd.trans hgb)
         (by rw [axiomatized, hlen, hname, hie, hext]; decide) hrun)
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
  -- the fixpoint: one fix variable, the pre-definition erased under it, then registered
  all_goals
    have hax : axiomatized view cfg (.defnInfo d) = false := by
      rw [axiomatized, hlen, hname, hie, hext]; decide
    have hno : name_occurs (m := PureM) c p = true := by rw [name_occurs_eq, ← hname]; exact hocc
    simp only [Option.getD_some, hno, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
    rw [hall₁] at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨ids, s0⟩, p0⟩, hids, hrun⟩ := OracleWhnf.ok_of_bind hrun
    change Except.ok (([pureFVar ps.next], sb), (⟨ps.next + 1⟩ : PureState)) = _ at hids
    cases hids
    dsimp only at hrun
    rw [runPure_withReader, runPure_bind] at hrun
    obtain ⟨⟨⟨defs, st₃⟩, ps₃⟩, hdefs, hrun⟩ := OracleWhnf.ok_of_bind hrun
    rw [List.mapM_cons, List.mapM_nil, runPure_bind] at hdefs
    obtain ⟨⟨⟨df, s1⟩, p1⟩, hdf, hdefs⟩ := OracleWhnf.ok_of_bind hdefs
    change Except.ok (([df], s1), p1) = _ at hdefs
    cases hdefs
    rw [ite_eq_left (by rw [hname₁]; exact beq_self_eq_true c), runPure_bind] at hdf
    obtain ⟨⟨⟨ci₂, s2⟩, p2⟩, hci₂, hdf⟩ := OracleWhnf.ok_of_bind hdf
    cases hci₂
    dsimp only at hdf
    rw [runPure_bind] at hdf
    obtain ⟨⟨⟨t, st₂⟩, ps₂⟩, hW, hdf⟩ := OracleWhnf.ok_of_bind hdf
    rw [runPure_withReader, runPure_read_bind, runPure_bind] at hW
    obtain ⟨⟨⟨v₁, s₁⟩, p₁⟩, hpr, hW⟩ := OracleWhnf.ok_of_bind hW
    cases hpr
    rw [hv₁'] at hW
    rw [runPure_bind, etaFixBody_of_isLambda (by rw [hv₁']; exact hlam), ok_bind'] at hdf
    change (mkDef (m := PureM) c (List.cons c List.nil) t).runPure st₂ _ ⟨decls, view⟩ ps₂ = _ at hdf
    rw [mkDef_one rfl] at hdf
    simp only [Except.ok.injEq, Prod.mk.injEq] at hdf
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hdf
    dsimp only at hrun
    rw [runPure_bind] at hrun
    obtain ⟨⟨⟨u0, s6⟩, p6⟩, hloop, hrun⟩ := OracleWhnf.ok_of_bind hrun
    have hend : st' = s6 ∧ ps' = p6 := by cases hrun; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hend
    rw [show (List.map (remove_unsafe_rec (m := PureM)) (List.cons c List.nil)).zipIdx = [(c, 0)] from rfl,
      List.forIn_cons, runPure_bind] at hloop
    obtain ⟨⟨⟨r0, s4⟩, p4⟩, hbody, hloop⟩ := OracleWhnf.ok_of_bind hloop
    dsimp only at hbody
    rw [runPure_bind] at hbody
    obtain ⟨⟨⟨_, s5⟩, p5⟩, hm, hbody⟩ := OracleWhnf.ok_of_bind hbody
    cases hm
    obtain ⟨hc', hi', hg', hps⟩ := (by
      repeat' first
        | with_reducible_and_instances first
          | exact KeepsCG.pure _
          | exact KeepsCG.get
          | refine KeepsCG.modify fun _ => ⟨rfl, rfl, rfl⟩
          | refine KeepsCG.bind ?_ fun _ => ?_ : KeepsCG ⟨decls, view⟩ _) _ _ _ _ _ _ hbody
    have hend : st' = s4 ∧ ps' = p4 := by
      cases r0 <;> dsimp only at hloop <;> (try rw [List.forIn_nil] at hloop) <;> cases hloop <;>
        exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hend
    -- the pre-definition erased in the empty context, the fix variable a fix-variable local
    have hctx0 : CtxOK E B (ConstantInfo.defnInfo d).levelParams
        (.nil : Metalean.Ctx ζ (ConstantInfo.defnInfo d).levelParams.length 0 0)
        (List.cons (some (pureFVar ps.next), MLDecl.vfix tf) List.nil) cfg
        (⟨tc.lctx, List.nil, some (Erasure.AssocMap.ofList [(c, pureFVar ps.next)]), tc.config, c⟩ : TravCtx) ⟨ps.next + 1⟩ := by
      refine ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun k hk => ?_, fun c' y hy => ?_, hcfg⟩
      · have hne : (pureFVar ps.next == pureFVar k) = false := by
          rcases Bool.eq_false_or_eq_true (pureFVar ps.next == pureFVar k) with h' | h'
          · have := pureFVar_inj ((fvarId_beq_iff _ _).mp h')
            dsimp only at hk; omega
          · exact h'
        simp [MLCtx.findF, hne]
      · obtain ⟨hc'', hy'⟩ := ofList_one hy
        rw [hc'', hy']
        refine ⟨fun b hb => ?_, tf, ?_, ?_⟩
        · rw [hBc] at hb; cases hb; rfl
        · rw [← hname]; exact htf.mono ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
        · simp [MLCtx.findFix, MLDecl.fixVal?]
    have hW' : (visitExpr (m := PureM) fuel p).runPure sb
        (⟨tc.lctx, List.nil, some (Erasure.AssocMap.ofList [(c, pureFVar ps.next)]), tc.config, c⟩ : TravCtx) ⟨decls, view⟩ ⟨ps.next + 1⟩ = .ok ((t, st₂), ps₂) := by
      rw [← hW]
      exact (((FrameM.trav hD fuel).expr (S := fun _ => False) ⟨hpcl, hpmf⟩ sb ⟨ps.next + 1⟩
        ⟨tc.lctx, [], some (Erasure.AssocMap.ofList [(c, pureFVar ps.next)]), tc.config, c⟩
        tc.locals List.nil hcfg (fun _ h => h.elim) (fun _ h => h.elim)).1).symm
    have hokb := StateOKMX.congr hok hcb hib hgb
    have htrp : TrM E B (ConstantInfo.defnInfo d).levelParams Metalean.Ctx.nil
        (List.cons (some (pureFVar ps.next), MLDecl.vfix tf) List.nil) p pM :=
      hptr.mono ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
    have hcat' : ConstAt c ((ConstantInfo.defnInfo d).levelParams.map .param) p := by
      obtain ⟨P₁, P₀, hsp⟩ := List.append_of_mem hmP
      have := (hM.pre _ _ _ _ hsp hp).2.1
      rwa [hname] at this
    have hfix : FixUs (⟨tc.lctx, List.nil, some (Erasure.AssocMap.ofList [(c, pureFVar ps.next)]),
        tc.config, c⟩ : TravCtx) (ConstantInfo.defnInfo d).levelParams p := by
      intro d' us y ho hy
      obtain ⟨hd', -⟩ := ofList_one hy
      subst hd'
      exact ConstAt.occursAt hcat' ho
    obtain ⟨her, hdeps, hok₂, hx₂, hn₂⟩ := ih p hpq hfix htrp ⟨TM, hpty⟩ hctx0 hokb
      (hRc _ _ _ _ hcb hib hgb hR) hW'
    have hfb : ((some (Erasure.AssocMap.ofList [(c, pureFVar ps.next)]) :
        Option (Erasure.AssocMap Name FVarId)).bind fun m => m[c]?).isSome = true := by
      simp [Erasure.AssocMap.ofList]
    have hnew₂ : st₂.constants[c]? = none :=
      hstay (tc' := ⟨tc.lctx, List.nil, some (Erasure.AssocMap.ofList [(c, pureFVar ps.next)]),
        tc.config, c⟩) hfb hcfg hokb (by rw [hcb]; exact hnew) hW'
    have hcl0 : closedn 0 t = true := by
      have := ErasesM.closed htrp her.toM
      rwa [countP_none hctx0.nobv] at this
    have hcl1 := closedn_toBvar (pureFVar ps.next) t 0 hcl0
    have hfv1 : ∀ y, hasFVar y (toBvar (pureFVar ps.next) 0 t) = false := by
      intro y
      cases hy : hasFVar y (toBvar (pureFVar ps.next) 0 t)
      · rfl
      · obtain ⟨h1, h2⟩ := hasFVar_toBvar _ y t 0 hy
        refine (h2 (ErasesM.hasFVar_of her.toM (· = pureFVar ps.next) (fun y' t' h => ?_)
          (KFV.of_fvarsIn (fvarsIn_mono (fun _ h => h.elim) hpcl)) y h1)).elim
        simp only [MLCtx.findFix] at h
        split at h
        · exact ((fvarId_beq_iff _ _).mp ‹_›).symm
        · cases h
    have hd : ErasesDeclMR E B (evalEnvOf view cfg decls) (.defnInfo d)
        ⟨some (.fix [⟨fixDefName c, toBvar (pureFVar ps.next) 0 t, 0⟩] 0)⟩ := by
      unfold ErasesDeclMR
      rw [show (ConstantInfo.defnInfo d).value? (allowOpaque := true) = some d.value from rfl]
      exact .inr (.inr ⟨hax, erasesDeclMR_fix1 (by rw [hname]; exact hci) hp (by rw [hname]) hcat ⟨pM, hptr⟩ htf her hcl1 hfv1⟩)
    obtain ⟨hok₃, hext₃⟩ := Trav.M.StateOKMX.register hok₂ hM.inj hci hnb hnew₂ hcr (.of_eq hci hlen) hd
      fun b hb => by
      cases hb
      refine ⟨.fix fun d' hd' => ?_, ?_, fun y => ?_⟩
      · simp only [List.mem_singleton] at hd'
        subst hd'
        exact ErasesDepsMR.toBvar hdeps 0
      · simpa [closedn, closednD] using hcl1
      · simpa [hasFVar, hasFVarD] using hfv1 y
    refine ⟨StateOKMX.congr hok₃ hc' hi' hg', ?_, hps ▸ Nat.le_trans (Nat.le_succ _) hn₂,
      toKername c, ?_⟩
    · rw [hg', ← hgb]
      exact LenvExt.trans hx₂ hext₃
    · rw [hc']
      exact Erasure.AssocMap.getElem?_insert_self

end

end EraseProof.Machine.Iface6
