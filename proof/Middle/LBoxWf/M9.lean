import Middle.LBoxWf.M8
import Middle.LBoxNat.Composite

/-!
# M9, constructor parameters (`dpProgK natKeep`): `WfLB` and the simulation

`dpProgK K` removes the parameters of the constructors of the blocks outside `K` from constructor
applications, `case` and projections (relation `DPK`, `dpProgK_rel`), and sets the parameter count
of those inductives to `0` (`noParsK`, `DPKEnv.ind`). `DPK` keeps guardedness and saturation
(`DPK.wfix`, `DPK.satU`: a constructor spine is guarded and saturated when its arguments are).
`AxResOK` survives because `natKeep` keeps the blocks of `Bool` and `Decidable`, and the parameter
count of a block outside `K` only decreases (`resOK_dp`). The simulation is `dpK_evalR`
at an arbitrary value, with the identity on encodings (`RArg.dpk_eq`).

Counterpart: MetaRocq's `ERemoveParams` (MetaRocq's function `strip`), with MetaRocq's
`wellformed` as pre- and postcondition (MetaRocq's `strip_wellformed`).
-/

open Lean EraseProof AsmNat
open LcnfProof.LBEnv LcnfProof.PassB LcnfProof.PassB.N
open Middle.LBoxNat Pipeline.Spec

namespace Middle.LBoxWf

/-! ## Constructor spines -/

theorem wfix_mkApps : ∀ (as : List LBTerm) (F : LBTerm),
    G0.wfix (mkApps F as) = (G0.wfix F && G0.wfixL as)
  | [], F => by simp [mkApps, G0.wfixL]
  | a :: as, F => by
    simp only [mkApps, wfix_mkApps as, G0.wfix, G0.wfixL, Bool.and_assoc]

theorem satU_mkApps : ∀ (as : List LBTerm) (F : LBTerm), (∀ c, F ≠ .const c) →
    satU F = satHU F →
    satU (mkApps F as) = (satU F && satUL as) ∧ satHU (mkApps F as) = (satU F && satUL as)
  | [], F, _, e => by simp [mkApps, satUL, e]
  | a :: as, F, hF, e => by
    have hF' : ∀ c, LBTerm.app F a ≠ .const c := fun c h => by cases h
    have e' : satU (.app F a) = satHU (.app F a) := by rw [satHU_app_ne hF]; rfl
    obtain ⟨h1, h2⟩ := satU_mkApps as (.app F a) hF' e'
    simp only [mkApps, h1, h2, satUL]
    have : satU (.app F a) = (satU F && satU a) := by
      show (satHU F && satU a) = _; rw [e]
    rw [this, Bool.and_assoc]
    exact ⟨rfl, rfl⟩

theorem satU_ctorSpine (i : InductiveId) (c : Nat) (as : List LBTerm) :
    satU (mkApps (.construct i c List.nil) as) = satUL as ∧
      satHU (mkApps (.construct i c List.nil) as) = satUL as := by
  have := satU_mkApps as (.construct i c List.nil) (fun _ h => by cases h) rfl
  simpa [satU, satUL] using this

theorem satUL_append : ∀ (ps as : List LBTerm), satUL (ps ++ as) = (satUL ps && satUL as)
  | [], as => by simp [satUL]
  | p :: ps, as => by simp only [List.cons_append, satUL, satUL_append ps as, Bool.and_assoc]

theorem wfixL_append : ∀ (ps as : List LBTerm), G0.wfixL (ps ++ as) = (G0.wfixL ps && G0.wfixL as)
  | [], as => by simp [G0.wfixL]
  | p :: ps, as => by simp only [List.cons_append, G0.wfixL, wfixL_append ps as, Bool.and_assoc]

/-! ## `DPK` keeps guardedness and saturation -/

section
variable {K : Keep} {lenv lenv' : GlobalDeclarations}

theorem DPK.lams : ∀ (r : Nat) {b b' : LBTerm}, DPK K lenv lenv' b b' →
    G0.lamsAtLeast r b = true → G0.lamsAtLeast r b' = true
  | r, b, b', hs, h => by
    cases b with
    | lambda na b0 =>
      obtain ⟨b0', rfl, hs'⟩ := dp_lambda_inv hs
      cases r with
      | zero => rfl
      | succ r => simp only [G0.lamsAtLeast] at h ⊢; exact DPK.lams r hs' h
    | _ => cases r <;> simp [G0.lamsAtLeast] at h

mutual
theorem DPK.wfix {t t' : LBTerm} : DPK K lenv lenv' t t' → G0.wfix t = true → G0.wfix t' = true
  | .box, h | .bvar _, h | .fvar _, h | .const _, h | .prim _, h => h
  | .lambda hb, h => by simp only [G0.wfix] at h ⊢; exact DPK.wfix hb h
  | .letIn hb hc, h => by
    simp only [G0.wfix, Bool.and_eq_true] at h ⊢; exact ⟨DPK.wfix hb h.1, DPK.wfix hc h.2⟩
  | .app hf ha, h => by
    simp only [G0.wfix, Bool.and_eq_true] at h ⊢; exact ⟨DPK.wfix hf h.1, DPK.wfix ha h.2⟩
  | .ctorApp (ps := ps) (as := as) _ has, h => by
    rw [wfix_mkApps, wfixL_append] at h
    rw [wfix_mkApps]
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, DPKL.wfix has h.2.2⟩
  | .caseP _ hd hbs, h => by
    simp only [G0.wfix, Bool.and_eq_true] at h ⊢; exact ⟨DPK.wfix hd h.1, DPKB.wfix hbs h.2⟩
  | .projP _ hd, h => by simp only [G0.wfix] at h ⊢; exact DPK.wfix hd h
  | .fix hds, h => by simp only [G0.wfix] at h ⊢; exact DPKD.wfix hds h
theorem DPKL.wfix {as as' : List LBTerm} : DPKL K lenv lenv' as as' → G0.wfixL as = true →
    G0.wfixL as' = true
  | .nil, h => h
  | .cons ha has, h => by
    simp only [G0.wfixL, Bool.and_eq_true] at h ⊢; exact ⟨DPK.wfix ha h.1, DPKL.wfix has h.2⟩
theorem DPKB.wfix {bs bs' : List (List BinderName × LBTerm)} : DPKB K lenv lenv' bs bs' →
    G0.wfixB bs = true → G0.wfixB bs' = true
  | .nil, h => h
  | .cons hb hbs, h => by
    simp only [G0.wfixB, Bool.and_eq_true] at h ⊢; exact ⟨DPK.wfix hb h.1, DPKB.wfix hbs h.2⟩
theorem DPKD.wfix {ds ds' : List (@FixDef LBTerm)} : DPKD K lenv lenv' ds ds' →
    G0.wfixD ds = true → G0.wfixD ds' = true
  | .nil, h => h
  | @DPKD.cons _ _ _ _ _ _ r _ _ hb hds, h => by
    simp only [G0.wfixD, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    refine ⟨⟨?_, DPK.wfix hb h.1.2⟩, DPKD.wfix hds h.2⟩
    rcases h.1.1 with h0 | h0
    · exact .inl h0
    · exact .inr (DPK.lams r hb h0)
end

mutual
theorem DPK.satU {t t' : LBTerm} : DPK K lenv lenv' t t' → satU t = true → satU t' = true
  | .box, h | .bvar _, h | .fvar _, h | .const _, h | .prim _, h => h
  | .lambda hb, h => by simp only [LBoxWf.satU] at h ⊢; exact DPK.satU hb h
  | .letIn hb hc, h => by
    simp only [LBoxWf.satU, Bool.and_eq_true] at h ⊢; exact ⟨DPK.satU hb h.1, DPK.satU hc h.2⟩
  | .app hf ha, h => by
    simp only [LBoxWf.satU, Bool.and_eq_true] at h ⊢; exact ⟨DPK.satHU hf h.1, DPK.satU ha h.2⟩
  | .ctorApp (i := i) (c := c) (ps := ps) (as := as) _ has, h => by
    rw [(satU_ctorSpine i c _).1, satUL_append, Bool.and_eq_true] at h
    rw [(satU_ctorSpine i c _).1]
    exact DPKL.satU has h.2
  | .caseP _ hd hbs, h => by
    simp only [LBoxWf.satU, Bool.and_eq_true] at h ⊢; exact ⟨DPK.satU hd h.1, DPKB.satU hbs h.2⟩
  | .projP _ hd, h => by simp only [LBoxWf.satU] at h ⊢; exact DPK.satU hd h
  | .fix hds, h => by simp only [LBoxWf.satU] at h ⊢; exact DPKD.satU hds h
theorem DPK.satHU {t t' : LBTerm} : DPK K lenv lenv' t t' → satHU t = true → satHU t' = true
  | .box, h | .bvar _, h | .fvar _, h | .const _, h | .prim _, h => h
  | .lambda hb, h => by simp only [LBoxWf.satHU] at h ⊢; exact DPK.satU hb h
  | .letIn hb hc, h => by
    simp only [LBoxWf.satHU, Bool.and_eq_true] at h ⊢; exact ⟨DPK.satU hb h.1, DPK.satU hc h.2⟩
  | @DPK.app _ _ _ f f' a a' hf ha, h => by
    by_cases hc : ∃ c, f = .const c
    · obtain ⟨c, hfc⟩ := hc
      have h' : LBoxWf.satHU (.app (.const c) a) = true := by rw [← hfc]; exact h
      have hf0 : DPK K lenv lenv' (.const c) f' := by rw [← hfc]; exact hf
      rw [dp_const_inv hf0]
      simp only [LBoxWf.satHU, Bool.and_eq_true] at h' ⊢
      exact ⟨h'.1, DPK.satU ha h'.2⟩
    · have hf' : ∀ c, f ≠ .const c := fun c e => hc ⟨c, e⟩
      rw [satHU_app_ne hf', Bool.and_eq_true] at h
      exact satHU_app (DPK.satHU hf h.1) (DPK.satU ha h.2)
  | .ctorApp (i := i) (c := c) (ps := ps) (as := as) _ has, h => by
    rw [(satU_ctorSpine i c _).2, satUL_append, Bool.and_eq_true] at h
    rw [(satU_ctorSpine i c _).2]
    exact DPKL.satU has h.2
  | .caseP _ hd hbs, h => by
    simp only [LBoxWf.satHU, Bool.and_eq_true] at h ⊢; exact ⟨DPK.satU hd h.1, DPKB.satU hbs h.2⟩
  | .projP _ hd, h => by simp only [LBoxWf.satHU] at h ⊢; exact DPK.satU hd h
  | .fix hds, h => by simp only [LBoxWf.satHU] at h ⊢; exact DPKD.satU hds h
theorem DPKL.satU {as as' : List LBTerm} : DPKL K lenv lenv' as as' → satUL as = true →
    satUL as' = true
  | .nil, h => h
  | .cons ha has, h => by
    simp only [satUL, Bool.and_eq_true] at h ⊢; exact ⟨DPK.satU ha h.1, DPKL.satU has h.2⟩
theorem DPKB.satU {bs bs' : List (List BinderName × LBTerm)} : DPKB K lenv lenv' bs bs' →
    satUB bs = true → satUB bs' = true
  | .nil, h => h
  | .cons hb hbs, h => by
    simp only [satUB, Bool.and_eq_true] at h ⊢; exact ⟨DPK.satU hb h.1, DPKB.satU hbs h.2⟩
theorem DPKD.satU {ds ds' : List (@FixDef LBTerm)} : DPKD K lenv lenv' ds ds' →
    satUD ds = true → satUD ds' = true
  | .nil, h => h
  | .cons hb hds, h => by
    simp only [satUD, Bool.and_eq_true] at h ⊢; exact ⟨DPK.satU hb h.1, DPKD.satU hds h.2⟩
end

end

/-! ## Lookups in the output -/

theorem dpProgK_lookup {K : Keep} {p q : GlobalDeclarations × LBTerm} (hq : dpProgK K p = some q)
    {c : Kername} {cb' : ConstantBody} (hl : lookupConst q.1 c = some cb') :
    ∃ cb, lookupConst p.1 c = some cb ∧
      ((cb.cst_body = none ∧ cb'.cst_body = none) ∨
        ∃ b b', cb.cst_body = some b ∧ cb'.cst_body = some b' ∧ DPK K p.1 q.1 b b') := by
  obtain ⟨L, t⟩ := p
  simp only [dpProgK, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hq
  obtain ⟨env', he, t', -, rfl⟩ := hq
  have hf := mapMK_forall₂ he
  unfold lookupConst at hl ⊢
  rw [findK?_forall₂ c hf] at hl
  cases e : L.find? (·.1 == c) with
  | none => rw [e] at hl; cases hl
  | some d =>
    rw [e] at hl
    obtain ⟨kn, d⟩ := d
    cases d with
    | inductiveDecl mib => simp [dpDeclK] at hl
    | constantDecl cb =>
      obtain ⟨b⟩ := cb
      cases b with
      | none =>
        simp only [Option.bind_some, dpDeclK, Option.some.injEq] at hl
        cases hl
        exact ⟨⟨none⟩, rfl, .inl ⟨rfl, rfl⟩⟩
      | some b =>
        cases hb' : dp0K K L b with
        | none => simp [dpDeclK, hb'] at hl
        | some b' =>
          simp only [Option.bind_some, dpDeclK, hb', Option.map_some, Option.some.injEq] at hl
          cases hl
          exact ⟨⟨some b⟩, rfl, .inr ⟨b, b', rfl, rfl, dp0K_spec hb'⟩⟩

/-! ## `ResOK` under the removal of parameters -/

theorem natKeep_bool : natKeep boolInd.mutualBlockName = true :=
  keepsRes_natKeep boolInd (by show (natRInd boolInd || false) = true; simp [natRInd])

theorem natKeep_dec : natKeep decInd.mutualBlockName = true :=
  keepsRes_natKeep decInd (by show (natRInd decInd || false) = true; simp [natRInd])

theorem resOK_dp {L L' : GlobalDeclarations} (hE : DPKEnv natKeep L L') :
    ∀ r : NatRes, ResOK L r → ResOK L' r := by
  have hb : ∀ c, lookupCtor L' boolInd c = lookupCtor L boolInd c := fun c => by
    rw [hE.ctor]
    cases lookupCtor L boolInd c with
    | none => rfl
    | some x => simp [noParsK, natKeep_bool]
  have hd : ∀ c, lookupCtor L' decInd c = lookupCtor L decInd c := fun c => by
    rw [hE.ctor]
    cases lookupCtor L decInd c with
    | none => rfl
    | some x => simp [noParsK, natKeep_dec]
  intro r h
  cases r <;> simp only [ResOK, hb, hd] at h ⊢ <;> exact h

/-! ## M9 -/

/-- **M9 preserves `WfLB`.** -/
theorem wfLB_dpProgK {p q : GlobalDeclarations × LBTerm} (h : WfLB p)
    (hq : dpProgK natKeep p = some q) : WfLB q := by
  have hnl := h.noLimbs
  simp only [noLimbsProg, Bool.and_eq_true] at hnl
  have hr := dpProgK_rel hq
  have hE := dpProgK_env hq
  have hB : ∀ kn cb' b', lookupConst q.1 kn = some cb' → cb'.cst_body = some b' →
      ∃ b, (∃ cb, lookupConst p.1 kn = some cb ∧ cb.cst_body = some b) ∧
        DPK natKeep p.1 q.1 b b' := by
    intro kn cb' b' hl hb'
    obtain ⟨cb, hl', hc⟩ := dpProgK_lookup hq hl
    rcases hc with ⟨-, e⟩ | ⟨b, b'', e1, e2, hd⟩
    · rw [hb'] at e; cases e
    · rw [hb'] at e2; cases e2
      exact ⟨b, ⟨cb, hl', e1⟩, hd⟩
  have hcl : NaturalModel.LBEvalFuel.BodiesClosed q.1 := fun kn cb' b' hl hb' => by
    obtain ⟨b, ⟨cb, hl', e⟩, hd⟩ := hB kn cb' b' hl hb'
    exact DPK.closedn hd 0 (h.bodies kn cb b hl' e)
  have hn : noLimbsProg q = true := by
    have h0 := hq
    obtain ⟨L, t⟩ := p
    simp only [dpProgK, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h0
    obtain ⟨env', he, t', ht, rfl⟩ := h0
    have hf := mapMK_forall₂ he
    simp only [noLimbsProg, envNoLimbsB_eq, Bool.and_eq_true] at hnl ⊢
    exact ⟨DPK.noLimbs hr hnl.1,
      allBodies_forall₂ (fun b b' e hb => DPK.noLimbs (dp0K_spec (lenv' := env') e) hb) hf hnl.2⟩
  have hnE : EnvNoLimbs q.1 := by
    simp only [noLimbsProg, Bool.and_eq_true] at hn; exact envNoLimbs_of_B hn.2
  have hax : G0.N.AxResOK q.1 := by
    intro c op hl hop xs hxs
    obtain ⟨cb, hl', hc⟩ := dpProgK_lookup hq hl
    rcases hc with ⟨e1, -⟩ | ⟨b, b', -, e2, -⟩
    · obtain ⟨bb⟩ := cb
      simp only at e1
      subst e1
      exact resOK_dp hE _ (h.axRes c op hl' hop xs hxs)
    · cases e2
  have hnt := hn
  simp only [noLimbsProg, Bool.and_eq_true] at hnt
  refine ⟨DPK.closedn hr 0 h.closed, hcl, DPK.wfix hr h.wfix, ?_,
    satT_of_satU _ (DPK.satU hr (satU_of_satT _ h.sat)) hnt.1, ?_, ?_, hax,
    Middle.SatLBInst.rgoodS_of_axResOK hax, hn,
    LcnfProof.PassB5.inputCheck_of_closed (DPK.closedn hr 0 h.closed) hcl⟩
  · intro kn cb' b' hl hb'
    obtain ⟨b, ⟨cb, hl', e⟩, hd⟩ := hB kn cb' b' hl hb'
    exact DPK.wfix hd (h.lenvWfix kn cb b hl' e)
  · intro kn cb' b' hl hb'
    obtain ⟨b, ⟨cb, hl', e⟩, hd⟩ := hB kn cb' b' hl hb'
    exact satT_of_satU _ (DPK.satU hd (satU_of_satT _ (h.satL kn cb b hl' e)))
      (hnE kn cb' b' hl hb')
  · intro c hop d hl
    obtain ⟨cb, hl', hc⟩ := dpProgK_lookup hq hl
    rcases hc with ⟨-, e⟩ | ⟨b, b', e1, -, -⟩
    · exact e
    · rw [h.axNoBody c hop cb hl'] at e1; cases e1

/-- **M9, the simulation** at an arbitrary value, equal on encodings. -/
theorem dpProgK_sim {p q : GlobalDeclarations × LBTerm} {w : LBTerm} (h : WfLB p)
    (hq : dpProgK natKeep p = some q) (hv : LBEvalS RNatS defaultFlags p.1 p.2 w) :
    ∃ w', LBEvalS RNatS defaultFlags q.1 q.2 w' ∧ ∀ n, w = enc n → w' = enc n := by
  obtain ⟨w', ew, sw, -⟩ := dpK_evalR keepsRes_natKeep h.bodies (dpProgK_env hq)
    (dpProgK_axSame hq) hv h.closed (dpProgK_rel hq)
  refine ⟨w', ew, fun n hn => ?_⟩
  subst hn
  exact (rarg_enc (I := fun _ => false) n).dpk_eq (fun _ h => by cases h) sw

/-- **M9** (`M9_statement`, pinned in `proof/Pipeline/Spec/iface.pin`). -/
theorem m9 : M9_statement :=
  ⟨fun _ _ hp hq => wfLB_dpProgK hp hq, fun _ _ _ hp hq hv => dpProgK_sim hp hq hv⟩

end Middle.LBoxWf
