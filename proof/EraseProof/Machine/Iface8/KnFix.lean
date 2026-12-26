import EraseProof.Machine.Iface4.MutualFixN
import EraseProof.Machine.Iface8.KnValue

/-!
# The fixpoint branch of `visitMutual` keeps `KnI`

`knI_visitMutual_fix`: `visitMutual (fuel + 1) c` at a definition of the closure with a compiled
pre-definition `p` (`Erasure.preDef?`), that is no block name, keeps `KnI` from a state that does
not register `c`, when the runs of `visitExpr fuel` keep `KnI` (`ih`) and do not register `c` on
`p` in a context that binds `c` as a fix variable (`hstay`). Under `CoreEnvM` the block of a
definition is `[c]` (`NonRec.ProgEnv.scoped`), so the loop registers one member.

Counterpart: the `tFix` case of `erase` (`MR E/ErasureFunction.v:1022`) in `erase_constant_body`
(`MR E/ErasureFunction.v:1309`), with `fresh_global` (MetaRocq,
`MR common/theories/EnvironmentTyping.v`).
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

/-- **The fixpoint branch of `visitMutual` keeps `KnI`**. Counterpart: the `tFix` case of
`erase` (`MR E/ErasureFunction.v:1022`). -/
theorem knI_visitMutual_fix (hG : CoreEnvM E B P decls view cfg) (hinj : KernameInj decls)
    {fuel : Nat} {c : Name} {ci : ConstantInfo} {p : Lean.Expr}
    (hci : findDecl decls c = some ci) (hp : preDef? view cfg ci = some p)
    (hnb : KnNotBlock (evalEnvOf view cfg decls) c)
    (ih : ∀ x, InvIn ⟨decls, view⟩ (fun tc => tc.config = cfg) (KnI (evalEnvOf view cfg decls))
      (visitExpr (m := PureM) fuel x))
    (hstay : ∀ {sb st₂ : ErasureState} {tc' : TravCtx} {p₀ p₂ : PureState} {t : LBTerm},
      (tc'.fixvars.bind fun m => m[c]?).isSome = true → tc'.config = cfg →
      sb.constants[c]? = none →
      (visitExpr (m := PureM) fuel p).runPure sb tc' ⟨decls, view⟩ p₀ = .ok ((t, st₂), p₂) →
      st₂.constants[c]? = none)
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} (hcfg : tc.config = cfg)
    (hK : KnI (evalEnvOf view cfg decls) st) (hnew : st.constants[c]? = none)
    (hrun : (visitMutual (m := PureM) (fuel + 1) c).runPure st tc ⟨decls, view⟩ ps =
      .ok (((), st'), ps')) :
    KnI (evalEnvOf view cfg decls) st' := by
  obtain ⟨d, rfl⟩ : ∃ d, ci = .defnInfo d := by
    cases ci with
    | defnInfo d => exact ⟨d, rfl⟩
    | _ => simp [preDef?] at hp
  have hciP := SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hci
  obtain ⟨hmP, hname⟩ := findDecl_eq_some hciP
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
  have hdv : TravFrame.declView view cfg (.defnInfo d) = .defnInfo { d with value := p } := by
    unfold TravFrame.declView
    rw [hp]
  -- an axiom: `addAxiom` registers it
  have haxiom : ∀ {sd : ErasureState}, sd.constants = st.constants →
      sd.inductives = st.inductives → sd.gdecls = st.gdecls →
      axiomatized view cfg (.defnInfo d) = true →
      (addAxiom (m := PureM) c).runPure sd tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
      KnI (evalEnvOf view cfg decls) st' := by
    intro sd hcd hid hgd _ hrun
    exact InvIn.addAxiom (C := fun tc => tc.config = cfg) hinj
      (by show (findDecl decls c).isSome = true; rw [hci]; rfl) hnb sd tc ps ()
      st' ps' hcfg (knI_reads _ st sd hcd hid hgd hK) hrun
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
    have hKb : KnI (evalEnvOf view cfg decls) sb := knI_reads _ st sb hcb hib hgb hK
    have hK₂ := ih _ sb _ _ t st₂ ps₂ (by exact hcfg) hKb hW
    have hnew₂ : st₂.constants[c]? = none :=
      hstay (by simp [Erasure.AssocMap.ofList, show remove_unsafe_rec (m := PureM) c = c from rfl])
        (by exact hcfg) (by rw [hcb]; exact hnew) hW
    exact knI_reads _ _ _ hc' hi' hg'
      (hK₂.pushReg hinj (by show (findDecl decls c).isSome = true; rw [hci]; rfl) hnb hnew₂ _)

end

end EraseProof.Machine.Iface8
