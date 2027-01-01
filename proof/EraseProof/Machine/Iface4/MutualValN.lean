import EraseProof.Machine.Iface4.MutualN
import EraseProof.Machine.Iface4.LamN

/-!
# The value branch of `visitMutual` over `StateOKMX`, modulo the scope

`visitMutualN_value` is the value branch of `visitMutual` over `StateOKMX`, at the corrected
relation: a definition or opaque without a compiled pre-definition whose value is not remapped is
erased in the empty context (`ExprSpecN` on its value) and registered with its erasure. That the
erasure of the value does not register the constant is the premise `hstay`, asked of start states
with `StateOKMX` only.

Counterpart: `erase_constant_body` (`MR E/ErasureFunction.v:1309`) in the `ConstantDecl` step of
`erase_global_deps` (`MR E/ErasureFunction.v:1602`).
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

/-- **`visitMutual` on a definition or opaque with a value, over `StateOKMX`, modulo the scope**
(the value branch at the corrected relation): from
`ExprSpecN` at `fuel` on the values of the closure, and the premise `hstay` that erasing the value,
in a traversal context of the configuration, does not register the constant,
`MutualSpecN` at `fuel + 1`. The axiom branch is
`visitMutualN_axiom`'s. Counterpart: `erase_constant_body` (`MR E/ErasureFunction.v:1309`). -/
theorem visitMutualN_value (hG : CoreEnvM E B P decls view cfg) (hinj : KernameInj decls)
    {fuel : Nat} {c : Name} {ci : ConstantInfo} (hci : findDecl decls c = some ci)
    (hem : EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)
    (hnt : ∀ v, findDecl decls c ≠ some (.thmInfo v)) (hcr : c ≠ ``Nat.rec)
    (hpd : preDef? view cfg ci = none) (hcs : casesInfo? decls c = none)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    {Q : Lean.Expr → Prop} (hQread : ∀ ci ∈ decls, ∀ x, ReadExpr decls ci x → Q x)
    (ih : ∀ e, Q e → ExprSpecN E B view cfg decls fuel e)
    (hstay : ∀ v, ci.value? (allowOpaque := true) = some v →
      ∀ {sb st₂ : ErasureState} {tc' : TravCtx} {p₀ p₂ : PureState} {t : LBTerm},
      tc'.config = cfg →
      StateOKMX E B (evalEnvOf view cfg decls) sb → sb.constants[c]? = none →
      (visitExpr (m := PureM) fuel v).runPure sb tc' ⟨decls, view⟩ p₀ = .ok ((t, st₂), p₂) →
      st₂.constants[c]? = none) :
    MutualSpecN E B view cfg decls (fuel + 1) c := by
  intro st tc ps st' ps' hcfg hok hnew hrun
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
    obtain ⟨her, hdeps, hok₂, hx₂, hn₂⟩ := ih v hqv htr ⟨T₀, hty⟩ hctx0 hokb hW'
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

end

end EraseProof.Machine.Iface4
