import EraseProof.Machine.Iface4.MutualN

/-!
# `visitMutual` on a remapped constant with a compiled pre-definition

`visitMutualN_axiom` assumes no compiled pre-definition (`preDef? … = none`), and the
premise `hnx` of the assembly inherits it; on the closure of `k1ops 2` it fails at `Nat.ble`
(`not_hnx_ops`). `visitMutualN_axiomP` drops it: with a pre-definition the constant is a
definition, its remapping (`axiomatized`) makes it `@[extern]` under `preferAxiom`, and
`visitMutual` takes the axiom branch on the pre-definition's view (`declView`) as well.

Counterpart: the `None` case of MetaRocq's `erase_constant_body` (`MR E/ErasureFunction.v:1309`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame EraseProof.Machine.Iface4

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **`visitMutual` on an axiom or a remapped constant, with or without a compiled
pre-definition**: `MutualSpecN` at a constant of the closure other than a theorem and `Nat.rec`
that has no value or is remapped. Counterpart: the `None` case of MetaRocq's
`erase_constant_body` (`MR E/ErasureFunction.v:1309`). -/
theorem visitMutualN_axiomP (hG : CoreEnvM E B P decls view cfg) (hinj : KernameInj decls)
    {fuel : Nat} {c : Name} {ci : ConstantInfo} (hci : findDecl decls c = some ci)
    (hem : EmitsConst ci = true ∨ ∃ q, ci = .quotInfo q ∧ q.kind = .ind)
    (hnt : ∀ v, findDecl decls c ≠ some (.thmInfo v)) (hcr : c ≠ ``Nat.rec)
    (hax0 : ci.value? (allowOpaque := true) = none ∨ axiomatized view cfg ci = true) :
    MutualSpecN E B view cfg decls (fuel + 1) c := by
  by_cases hp0 : preDef? view cfg ci = none
  · exact visitMutualN_axiom hG hinj hci hem hnt hcr hp0 hax0
  obtain ⟨pre, hp⟩ := Option.ne_none_iff_exists'.1 hp0
  obtain ⟨d, hd⟩ : ∃ d, ci = .defnInfo d := by
    cases ci with
    | defnInfo d => exact ⟨d, rfl⟩
    | _ => simp [preDef?] at hp
  have haxT : axiomatized view cfg ci = true := by
    rcases hax0 with h | h
    · rw [hd] at h
      cases h
    · exact h
  intro st tc ps st' ps' hcfg hok hnew hrun
  have hdv : TravFrame.declView view cfg ci = .defnInfo { d with value := pre } := by
    subst hd
    unfold TravFrame.declView
    rw [hp]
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
    | some v => rw [(NonRec.ProgEnv.scoped hG.prog hmP hv).1]; rfl
    | none =>
      rw [hd] at hv
      cases hv
  -- an axiom: `addAxiom` registers it
  have haxiom : ∀ {sd : ErasureState}, sd.constants = st.constants →
      sd.inductives = st.inductives → sd.gdecls = st.gdecls →
      (ci.value? (allowOpaque := true) = none ∨ axiomatized view cfg ci = true) →
      (addAxiom (m := PureM) c).runPure sd tc ⟨decls, view⟩ ps = .ok (((), st'), ps') →
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
        ps.next ≤ ps'.next ∧ ∃ kn, st'.constants[c]? = some kn := by
    intro sd hcd hid hgd hax hrun
    obtain ⟨st'', hrun'', hc'', hok'', hext''⟩ :=
      addAxiom_okX (StateOKMX.congr hok hcd hid hgd) hinj hci hnb (by rw [hcd]; exact hnew) hcr hax
    rw [hrun''] at hrun
    cases hrun
    exact ⟨hok'', by rw [← hgd]; exact hext'', Nat.le_refl _,
      toKername c, by rw [hc'']; exact Erasure.AssocMap.getElem?_insert_self⟩
  have hall' : (ConstantInfo.defnInfo { d with value := pre }).all.length = 1 := by
    rw [hd] at hall
    exact hall
  have hv' : (ConstantInfo.defnInfo { d with value := pre }).value? (allowOpaque := true) =
      some pre := rfl
  generalize ConstantInfo.defnInfo { d with value := pre } = ci' at hdv hall' hv'
  rw [visitMutual, runPure_read_bind, runPure_bind, show (liftM (Backend.declInfo? (m := PureM) tc.config c) :
      EraseT PureM _).runPure st tc ⟨decls, view⟩ ps =
        .ok ((some ci', st), ps) by
    show Except.ok (((findConst decls c).map (TravFrame.declView view tc.config), st), ps) = _
    rw [show findConst decls c = findDecl decls c from rfl, hci, hcfg]
    show Except.ok ((some (TravFrame.declView view cfg ci), st), ps) = _
    rw [hdv], ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (getOrFail (m := PureM) (some ci')
    (toString "visitMutual: unknown constant " ++ toString c)).runPure st tc ⟨decls, view⟩ ps =
      .ok ((ci', st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.inlineAttr? (m := PureM) c) : EraseT PureM _).runPure st
    tc ⟨decls, view⟩ ps = .ok ((view.inlineAttr? c, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_bind, show (liftM (Backend.inlineAttr? (m := PureM) c) : EraseT PureM _).runPure st
    tc ⟨decls, view⟩ ps = .ok ((view.inlineAttr? c, st), ps) from rfl, ok_bind'] at hrun
  dsimp only at hrun
  have hie : view.isExtern c = true := by
    simp only [axiomatized, Bool.and_eq_true] at haxT
    rw [← hname]
    exact haxT.1.2
  have hext : cfg.1 = .preferAxiom := by
    simp only [axiomatized, Bool.and_eq_true] at haxT
    have h2 := haxT.2
    cases hx : cfg.extern
    · rw [hx] at h2
      cases h2
    · rfl
  simp only [hall', beq_self_eq_true, Bool.true_and, ↓reduceIte] at hrun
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
    simp only [hv', hie, hext] at hrun
  all_goals
    rw [runPure_bind] at hrun
    replace hrun := OracleWhnf.ok_of_bind hrun
    obtain ⟨⟨⟨_, sd⟩, pd⟩, h1, hrun⟩ := hrun
    obtain ⟨cd, id, gd, hpd⟩ := KeepsCG.log (pc := ⟨decls, view⟩) _ _ _ _ _ _ _ h1
    subst pd
    dsimp only at hrun
    exact haxiom (cd.trans hcb) (id.trans hib) (gd.trans hgb) (.inr haxT) hrun

end

end EraseProof.Machine.Iface6
