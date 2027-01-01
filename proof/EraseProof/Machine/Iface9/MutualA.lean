import EraseProof.Machine.Iface6.CtorZSNR
import EraseProof.Machine.Iface9.MutualBlockA

/-!
# The step of the traversal at a declaration, from `MutEnvMRA`

`visitMutual` erases one declaration of the closure. An axiomatized declaration takes the axiom
branch (`visitMutualN_axiomP`), so the value and fixpoint branches see a constant that is not
axiomatized. `MutEnvMRA` exempts exactly the axiomatized names, hence its conditions apply there.

* `visitMutualNR_valueA`, `visitMutualNR_fixA`: the value branch and the fixpoint branch, with the
  condition on the value or pre-definition that is read as a premise;
* `stay_value_of_orderedP`, `stay_pre_of_orderedP`: erasing the value or the pre-definition of a
  constant does not register the constant, from the order of the program and `PreDefsB`;
* `mutualSpecNR_of_orderedA`, `mutDeclStepNR_axA`: the step at a declaration, from `MutEnvMRA`.

Counterpart: MetaRocq's `erase_global_deps` (`MR E/ErasureFunction.v:1602`) and the case of a
constant without body of MetaRocq's `erase_constant_body` (`MR E/ErasureFunction.v:1309`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface9

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Trav
  EraseProof.Machine.Trav.M Steps StateLemmas TravFrame EraseProof.Machine.Iface5

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The value branch of `visitMutual` with the fragment read at the constant only**: the
fragment is asked of the values of `ci`, not of every declaration of the
closure. Counterpart: MetaRocq's `erase_constant_body` (`MR E/ErasureFunction.v:1309`). -/
theorem visitMutualNR_valueA (hG : CoreEnvM E B P decls view cfg) (hinj : KernameInj decls)
    {fuel : Nat} {c : Name} {ci : ConstantInfo} (hci : findDecl decls c = some ci)
    (hem : EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)
    (hnt : ∀ v, findDecl decls c ≠ some (.thmInfo v)) (hcr : c ≠ ``Nat.rec)
    (hpd : preDef? view cfg ci = none) (hcs : casesInfo? decls c = none)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    {Q : Lean.Expr → Prop} (hQread : ∀ x, ReadExpr decls ci x → Q x)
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
    have hqv : Q v := hQread v hread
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

/-- **The fixpoint branch of `visitMutual` with the fragment read at the constant only**: the
premise `hread` is the read of the pre-definition of `c`. Counterpart: the case of a fixpoint
(MetaRocq's `tFix`) of MetaRocq's `erase` (`MR E/ErasureFunction.v:1022`). -/
theorem visitMutualNR_fixA (hG : CoreEnvM E B P decls view cfg) {Q : Lean.Expr → Prop}
    (hinj : KernameInj decls) (hpre : PreDefsB E B view cfg P)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (ih : ∀ e, ExprSpecNR E B view cfg decls R Q fuel e) {c : Name} {ci : ConstantInfo}
    {p : Lean.Expr} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState}
    (hcfg : tc.config = cfg)
    (hci : findDecl decls c = some ci) (hone : ci.all = [c])
    (hp : preDef? view cfg ci = some p)
    (hread : FVarsIn (fun _ => False) p ∧ Q p ∧ FrameM.MachineFreeM cfg p)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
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
  have hnb : KnNotBlock (evalEnvOf view cfg decls) c := knNotBlock_of_emits hG.bn hci rfl
  have hall : d.all = [c] := hone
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
  obtain ⟨hpcl, hpq, hpmf⟩ := hread
  obtain ⟨hself, -, P₁, P₀, -, -, -, hcatA, pM, TM, hptr, -, hpty⟩ := hpre.pre _ hmP p hp
  have hcat := hcatA _ hself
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
      addAxiom_okX (StateOKMX.congr hok hcd hid hgd) hinj hci hnb (by rw [hcd]; exact hnew) hcr hlen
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
      have := hcat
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
    obtain ⟨hok₃, hext₃⟩ := Trav.M.StateOKMX.register hok₂ hinj hci hnb hnew₂ hcr (.of_eq hci hlen) hd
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

/-- **The scope fact of the value run** from the program's order and `PreDefsB`: erasing the value of a constant
outside `NatIntX`, without a compiled pre-definition, does not register the constant. -/
theorem stay_value_of_orderedP (hG : CoreEnvM E B P decls view cfg)
    (hpre : PreDefsB E B view cfg P) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci) (hpd : preDef? view cfg ci = none) (hthm : IsThm ci = false) (hcr : c ≠ ``Nat.rec)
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
  obtain ⟨T, hXT, hTc, hvT, hcT⟩ := hT_of_noReach hX (hv_of_ordered hG hpre
    (hN _ (.inl rfl)) hdum0 hci
    (NonRec.single_of_phase (hG.phase _ (findDecl_eq_some hci).1) hpd) hthm hv)
  have hR := regIn_scopeTA (pc := ⟨decls, view⟩) (σ := evalEnvOf view cfg decls) hXT hTc hnat hint rfl
    hirr hext hnd hbool (fun n ci hci iv hiv => hG.idx n ci iv hci hiv) fuel v hvT
  exact stay_of_regScope (regScopeN_of_regIn hR) (fun h => h.elim hcT (not_natRegX_of hcX hcr))
    hc hok hnew hrun

/-- **The scope fact of the pre-definition run** from the program's order and
`PreDefsB`, for a definition that is alone in its block. -/
theorem stay_pre_of_orderedP (hG : CoreEnvM E B P decls view cfg)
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
    · exact .inl (hp_of_ordered hG hpre (hN _ (.inl rfl)) hdum0 hci hp d hd
        (by rw [hone, List.mem_singleton]; exact hdc))
  have hR := regIn_preScope (pc := ⟨decls, view⟩) (σ := evalEnvOf view cfg decls) (c := c) hX
    tClosedA_notReach hnat hint rfl hirr hext hnd hbool (fun n ci hci iv hiv => hG.idx n ci iv hci hiv)
    fuel p hpT
  exact stay_of_regScope (C := fun tc => tc.config = cfg ∧ BindsFix c tc.fixvars)
    (regScopeN_of_regIn hR) (fun h => h.elim (fun h' => h' (.refl c)) (not_natRegX_of hcX hcr))
    ⟨hc, hfb⟩ hok hnew hrun

/-- **The field `mutDeclStep` of `StepsNR` at `MutEnvMRA`** for a constant outside `NatIntX` other
than `Nat.rec`. The exemption is taken per branch of `visitMutual`: an
axiomatized declaration takes the axiom branch (`visitMutualN_axiomP`, with or without
a compiled pre-definition); otherwise the name is not exempt (`AxNames`), and the value and
fixpoint branches read `MutEnvMRA.readQ` and `MutEnvMRA.preRead` at it (`visitMutualNR_valueA`,
`visitMutualNR_fixA`; `visitMutualNR_blockA` for a block of several definitions). Counterpart: MetaRocq's `erase_global_deps` (`MR E/ErasureFunction.v:1602`). -/
theorem mutualSpecNR_of_orderedA (hG : CoreEnvM E B P decls view cfg) {Q : Lean.Expr → Prop}
    (hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (hRv : ∀ st st' fv, st'.constants = st.constants → st'.inductives = st.inductives →
      st'.gdecls = st.gdecls → R st fv → R st' none)
    (hRf : ∀ (m : Erasure.AssocMap Name FVarId) st st' fv,
      (∀ c, (m[c]?).isSome = true → ¬ NatIntX c ∧ c ≠ ``Nat.rec) → st'.constants = st.constants →
      st'.inductives = st.inductives → st'.gdecls = st.gdecls → R st fv → R st' (some m))
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st → StateOKMX E B (evalEnvOf view cfg decls) st' →
      LenvExt st.gdecls st'.gdecls → R st fv → R st' fv)
    (hnat : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum0 : findConst decls `_inhabitedExprDummy = none)
    (hrecD : ∀ d, findDecl decls ``Nat.rec ≠ some (.defnInfo d)) {fuel : Nat}
    (ih : ∀ e, ExprSpecNR E B view cfg decls R Q fuel e) {c : Name} (hcX : ¬ NatIntX c)
    (hcr : c ≠ ``Nat.rec) :
    MutualSpecNR E B view cfg decls R (fuel + 1) c := by
  intro st tc ps st' ps' hcfg hnt hcs ⟨ci, hci, hem⟩ hok hR hnew hrun
  have hthm : IsThm ci = false := by
    cases ci with
    | thmInfo v => exact absurd hci (hnt v)
    | _ => rfl
  cases hax : axiomatized view cfg ci with
  | true => exact visitMutualN_axiomP hG hM.inj hci hem hnt hcr (.inr hax) hcfg hok hnew hrun
  | false =>
    have hname : ci.name = c := (findDecl_eq_some hci).2
    have hci' : ci ∈ decls := (findDecl_eq_some hci).1
    have hnax : ¬ EraseProof.Machine.Iface8.AxNames view cfg decls ci.name := by
      rintro ⟨ci', hci'', hax'⟩
      rw [hname, hci] at hci''
      cases hci''
      rw [hax] at hax'
      cases hax'
    rcases hpd : preDef? view cfg ci with _ | p
    · exact visitMutualNR_valueA hG hM.inj hci hem hnt hcr hpd hcs hD (fun x hx => hM.readQ ci hci' hnax x hx (.inl hpd)) hRv ih
        (stay_value_of_orderedP hG hM.pre hci hpd hthm hcr hcX hnat hirr hrax hall hint hdum0)
        hcfg hnt hcs ⟨ci, hci, hem⟩ hok hR hnew hrun
    · have hcsN : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone := by
        simp [EvalEnv.casesOn?, hname, hcs]
      obtain ⟨-, hread⟩ := hM.preRead ci hci' hnax p hpd hcsN
      obtain ⟨hself, -⟩ := hM.pre.pre _ (findDecl_eq_some (hG.sub _ hci')).1 _ hpd
      by_cases hlen : ci.all.length = 1
      · have hone : ci.all = [c] := by
          obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hlen
          rw [ha, List.mem_singleton] at hself
          rw [ha, ← hself, hname]
        exact visitMutualNR_fixA hG hM.inj hM.pre hD ih hcfg hci hone hpd hread hok hnew hcr
          (stay_pre_of_orderedP hG hM.pre hci hone hcr hcX hnat hirr hrax hall hint hdum0 hpd)
          (fun st st' fv y => hRf _ st st' fv fun d hd => by
            obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hd
            obtain ⟨rfl, -⟩ := ofList_one hz
            exact ⟨hcX, hcr⟩) hR hrun
      · exact visitMutualNR_blockA hG hM hD ih hRf hRk hnat hirr hrax hall hint hdum0 hrecD hcfg hci hpd hlen hok hR hnew hrun

/-- **The step at a declaration for every constant, from `MutEnvMRA`**
(`mutualSpecNR_of_orderedA`). Counterpart: MetaRocq's `erase_global_deps`
(`MR E/ErasureFunction.v:1602`); the case of a constant without body of MetaRocq's
`erase_constant_body` (`MR E/ErasureFunction.v:1309`). -/
theorem mutDeclStepNR_axA {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (hG : CoreEnvM E B P decls view cfg)
    (hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hRv : ∀ st st' fv, st'.constants = st.constants → st'.inductives = st.inductives →
      st'.gdecls = st.gdecls → R st fv → R st' none)
    (hRf : ∀ (m : Erasure.AssocMap Name FVarId) st st' fv,
      (∀ c, (m[c]?).isSome = true → ¬ NatIntX c ∧ c ≠ ``Nat.rec) → st'.constants = st.constants →
      st'.inductives = st.inductives → st'.gdecls = st.gdecls → R st fv → R st' (some m))
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st → StateOKMX E B (evalEnvOf view cfg decls) st' →
      LenvExt st.gdecls st'.gdecls → R st fv → R st' fv)
    (hinj : KernameInj decls)
    (hXreg : ∀ st fv c, R st fv → c ∈ natAxNames → st.constants[c]? ≠ none)
    (hXax : ∀ c, NatIntX c ∨ c = ``Nat.rec → c ∉ natAxNames → ∀ ci, findDecl decls c = some ci →
      (EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind) →
      c ≠ ``Nat.rec ∧
        (ci.value? (allowOpaque := true) = none ∨ axiomatized view cfg ci = true))
    (hnat : cfg.nat = .machine) (hirr : cfg.remove_irrel_constr_args = false)
    (hrax : RealisedAxV view cfg decls)
    (hall : ∀ d, NatIntX d → d ≠ ``Int.neg → d ≠ `_inhabitedExprDummy →
      ∀ ci, findConst decls d = some ci → ci.all.length = 1)
    (hint : cfg.intCtors = true)
    (hdum0 : findConst decls `_inhabitedExprDummy = none)
    {fuel : Nat} {c : Name} (ih : StepIHNR E B view cfg decls R Q fuel) :
    MutualSpecNR E B view cfg decls R (fuel + 1) c := by
  by_cases h : NatIntX c ∨ c = ``Nat.rec
  · by_cases hm : c ∈ natAxNames
    · intro st tc ps st' ps' _ _ _ _ _ hR hnew _
      exact absurd hnew (hXreg st tc.fixvars c hR hm)
    · intro st tc ps st' ps' hcfg hnt _ ⟨ci, hci, hem⟩ hok _ hnew hrun
      obtain ⟨hcr, hax0⟩ := hXax c h hm ci hci hem
      exact visitMutualN_axiomP hG hinj hci hem hnt hcr hax0 hcfg hok hnew hrun
  · exact mutualSpecNR_of_orderedA hG hM hD hRv hRf hRk hnat hirr hrax hall hint hdum0
      (fun d hd => (hXax ``Nat.rec (.inr rfl) (by simp [natAxNames]) _ hd (.inl rfl)).1 rfl) (ih.expr fuel le_rfl) (fun h' => h (.inl h')) (fun h' => h (.inr h'))

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- **The open step's conclusion at `MutEnvMRA`** (`erasePureD_travMR_natRZ` with `hM`
at the axiomatized declarations exempt, `MutEnvMRA`, in place of `MutEnvMR` at `X := ∅`, which
is false on every `.machine` closure, A22; the field `mutDeclStep` by `mutDeclStepNR_axA`). The
proof is `Iface6`'s. Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem erasePureD_travMR_natRZA (hG : CoreEnvM E B P decls view cfg)
    (hM : EraseProof.Machine.Iface8.MutEnvMRA E B P decls view cfg Q) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hnx : ∀ c, (c = ``Nat.succ ∨ c = ``Nat.ble ∨ c = `_inhabitedExprDummy ∨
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
    (hz0 : ∀ cv, findDecl decls ``Nat.zero = some (.ctorInfo cv) → cv.numParams + cv.numFields = 0)
    (hs1 : ∀ cv, findDecl decls ``Nat.succ = some (.ctorInfo cv) → cv.numParams + cv.numFields = 1)
    (hsucc : ∀ e us, Q e → e.getAppFn = .const ``Nat.succ us →
      (Steps.spineArgs e).length = 1 ∧ ∀ {lps : List Name} {n : Nat}
        {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}, E[Γ] ⊢ ok →
        (Q (.lit (.natVal 1)) ∧
          ∃ l', TrM E B lps Γ Δ (.lit (.natVal 1)) l' ∧ ∃ A, E[Γ] ⊢ l' : A) ∧
        ¬ ErasableS E B lps Γ Δ (.lit (.natVal 1)))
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
    (hint : cfg.intCtors = true)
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
        stepsNR_ctorZS hG (natRA_keep hinj)
          (fun st fv h => ⟨⟨_, h.1.1.1 ``Nat.add (by simp [natAxNames])⟩, h.2.1⟩) hQfv hQapp hm
          hnatC hz0 hs1 hsucc ih hfn hci hca
      cases := fun ih hc hci => stepsNR_cases_of_satR hG hQfvapp
        (fun ih hci j hj => hsat_of_ofN hG (natRA_keep hinj) (fun _ _ h => h.1.1) hF hQfvapp hC hNE
          hNv hO hinj hm hD hbd ih hci j hj) ih hc hci
      quot := fun ih hfn hci hca hqv hqs =>
        exprSpecNR_quot hG (natRA_keep hinj) hQfv hQapp ih hfn hci hca hqv hqs
      recr := fun ih hfn hci hca hrv => stepsNR_recr_natRec hG (natRA_keep hinj)
        (fun _ _ h => h.1.2) hinj hax hcl hm hQapp hnb hNR hrecQ htypR ih hfn hci hca hrv
      mutDeclStep := fun ih => mutDeclStepNR_axA hG hM hD natRA_none natRA_fixM (natRA_keep hinj) hinj
        (fun st fv c h hc => natR_reg st fv c h.1.1 hc)
        (natR_ax hnx) hm hirr hrax hall hint hdum0 ih }
    hinj hax hm hpa hirr hbd hnpB hdd hq (natRA_declare hG hinj hax hm hpa hirr) he hty hkd hrun
    hns

end

end EraseProof.Machine.Iface9
