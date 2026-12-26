import EraseProof.Machine.Iface4.MutualValN

/-!
# The fixpoint branch of `visitMutual` over `StateOKMX`, modulo the scope

`visitMutualN_fix`: a definition with a compiled pre-definition is erased as a λ□ fixpoint (its
body erased under the fix variable, `ExprSpecN` on the pre-definition) and registered with it, over
`StateOKMX`, at the corrected relation. That erasing the pre-definition does not register the
constant is the premise `hstay`, asked of start states with `StateOKMX` only.

Counterpart: the `tFix` case of `erase` (`MR E/ErasureFunction.v:1022`) in `erase_constant_body`
(`MR E/ErasureFunction.v:1309`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **`visitMutual` on a definition with a compiled pre-definition, over `StateOKMX`, modulo the
scope** (at the corrected relation): from `ExprSpecN` at
`fuel` on the pre-definition and the premise `hstay` that erasing it, in a traversal context of
the configuration that binds the constant as a fix variable, does not register the constant, the
conclusion of
`MutualSpecN`. (In a context without that fix variable a run on a recursive pre-definition
registers the constant through `visitConst`, so the premise is asked only of the contexts the
branch builds.) Counterpart: the `tFix` case of `erase`
(`MR E/ErasureFunction.v:1022`). -/
theorem visitMutualN_fix (hG : CoreEnvM E B P decls view cfg) {Q : Lean.Expr → Prop}
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    (ih : ∀ e, Q e → ExprSpecN E B view cfg decls fuel e) {c : Name} {ci : ConstantInfo}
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
    rw [← hname]; exact (NonRec.ProgEnv.scoped hG.prog hmP (v := d.value) rfl).1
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
      addAxiom_okX (StateOKMX.congr hok hcd hid hgd) hM.inj hci hnb (by rw [hcd]; exact hnew) hcr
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
    obtain ⟨her, hdeps, hok₂, hx₂, hn₂⟩ := ih p hpq htrp ⟨TM, hpty⟩ hctx0 hokb hW'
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
      exact .inr (.inr ⟨hax, p, pureFVar ps.next, t, tf, hp, by rw [hname], hcat, ⟨pM, hptr⟩, htf,
        her, hcl1, hfv1⟩)
    obtain ⟨hok₃, hext₃⟩ := Trav.M.StateOKMX.register hok₂ hM.inj hci hnb hnew₂ hcr hd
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


/-- **`MutualSpecN` at a constant, modulo the scope** (over `StateOKMX`): by the compiled pre-definition, the fixpoint branch (`visitMutualN_fix`), otherwise
the axiom or value branch (`visitMutualN_value`); `hstay` is the scope fact for the value and the
pre-definition, in the contexts of the configuration. Counterpart: `erase_global_deps` (`MR E/ErasureFunction.v:1602`). -/
theorem mutualSpecN_of (hG : CoreEnvM E B P decls view cfg) {Q : Lean.Expr → Prop}
    (hM : MutEnvMR E B P decls view cfg (fun _ => False) Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) {fuel : Nat}
    (ih : ∀ e, Q e → ExprSpecN E B view cfg decls fuel e) {c : Name} {ci : ConstantInfo}
    (hci : findDecl decls c = some ci)
    (hem : EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)
    (hnt : ∀ v, findDecl decls c ≠ some (.thmInfo v)) (hcr : c ≠ ``Nat.rec)
    (hcs : casesInfo? decls c = none)
    (hstay : ∀ e, (ci.value? (allowOpaque := true) = some e ∨ preDef? view cfg ci = some e) →
      ∀ {sb st₂ : ErasureState} {tc' : TravCtx} {p₀ p₂ : PureState} {t : LBTerm},
      tc'.config = cfg →
      StateOKMX E B (evalEnvOf view cfg decls) sb → sb.constants[c]? = none →
      (visitExpr (m := PureM) fuel e).runPure sb tc' ⟨decls, view⟩ p₀ = .ok ((t, st₂), p₂) →
      st₂.constants[c]? = none) :
    MutualSpecN E B view cfg decls (fuel + 1) c := by
  intro st tc ps st' ps' hcfg hok hnew hrun
  rcases hpd : preDef? view cfg ci with _ | p
  · exact visitMutualN_value hG hM.inj hci hem hnt hcr hpd hcs hD
      (fun ci' h x hx => hM.readQ ci' h (fun h => h) x hx) ih
      (fun v hv => hstay v (.inl hv)) hcfg hok hnew hrun
  · exact visitMutualN_fix hG hM hD ih hcfg hcs hci hpd hok hnew hcr
      (fun _ hc hb hn hr => hstay p (.inr hpd) hc hb hn hr) hrun

end

end EraseProof.Machine.Iface4
