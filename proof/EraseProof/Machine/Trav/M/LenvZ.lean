import EraseProof.Machine.Trav.M.AxNoBody
import EraseProof.Machine.Trav.M.DeclareM

/-!
# `MachineLenv` of `erasePureD`'s output at `.machine`

`erasePureD_casesEnv_fragZ`, `erasePureD_machineLenv_fragZ`: the part `cases` of `MachineLenv`
and `MachineLenv` itself on the fragment of `erasePureD_erasesM_fragZ`, with the
invariant of the traversal's state on the constants in the bodies of the λ□ environment.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame Machine Machine.Trav

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- **`MachineLenv.cases` for `erasePureD`'s output** at `.machine`, on the fragment of
`erasePureD_erasesM_fragZ`, under `extern := .preferAxiom`, with `Bool` declared as in Lean
(`BoolDecl`) and not a proposition: the axioms `Nat.beq`, `Nat.sub` (`erasePureD_axioms_fragZ`)
and `Bool`'s block, which the declarations register (`declare_boolM`) and the traversal
keeps. -/
theorem erasePureD_casesEnv_fragZ
    (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls) (hM : MutEnvM E B P decls view cfg Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) (hm : cfg.nat = .machine) (hF : FragZM decls Q)
    (hC : FragCasesM Q) (hL : FragLetM decls cfg Q)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hpa : cfg.extern = .preferAxiom)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    {lps : List Name} {e : Lean.Expr} {lenv : GlobalDeclarations} {tb : Option LBTerm}
    {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv tb, inl)) :
    CasesEnvS defaultFlags lenv := by
  have hax4 := erasePureD_axioms_fragZ hG hdc hM hD hm hF hC hL hsplit hax hpa hirr hsc hcE hQ he hty hrun
  have h := stepsM_ofZ hG hdc hM hD hm hF hC hL hsplit
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hd, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hctx : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.length 0 0) List.nil cfg
      { «config» := cfg } ps₁ :=
    ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, fun _ _ h => (nomatch h), rfl⟩
  have hok₁ := (declare_okM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
      hG.sub hM.inj rfl hG.irr hG.phase hG.bn hax StateOKM.empty ⟨_, _, hd⟩).1
  obtain ⟨-, -, hgr⟩ := (stepIHM_of_stepsM h hG travFuel).expr travFuel (Nat.le_refl _) e
    hctx hsc (fun d _ hd => ⟨fun _ => ConstsIn.nameOccurs hcE hd.nameOccurs, fun h => (nomatch h)⟩)
    hQ hok₁ he hty hvis
  have hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false := fun cn cv hc hcfg => by
    have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  have hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup := fun n iv h =>
    (RegisterInd.ProgEnv.ind_all hG.prog (Extend.findDecl_sub hG.sub h)).1
  obtain ⟨bs, hbs, hg⟩ := declare_run (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hm hpa hirr
    hext hnd ⟨_, _, hd⟩
  have hEI₁ := declare_boolM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf hG.sub
    hM.inj rfl hG.irr hG.phase hG.bn hax StateOKM.empty hm ⟨_, _, hd⟩
  exact ⟨rfl, hax4 _ (by simp [natAxNames]), hax4 _ (by simp [natAxNames]),
    casesEnvS_bool_of hG.prog hG.sub hbd hnpB (StateLemmas.ErasesInd.ext hgr.ext hEI₁)⟩

/-- **Every stored body of a state satisfying the state invariant has erased dependencies**: the entry found by
a lookup belongs to a registered constant (a block's entry is an inductive declaration, which a
constant lookup does not return). -/
theorem StateOKM.body_deps {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {st : ErasureState} (hok : StateOKM E B σ st) {kn : Kername} {cb : ConstantBody} {b : LBTerm}
    (hl : lookupConst st.gdecls kn = some cb) (hb : cb.cst_body = some b) :
    ErasesDepsM E B σ st.gdecls b := by
  have hf := hl
  unfold lookupConst at hf
  split at hf
  · rename_i k cb' hfind
    cases hf
    have hmem := List.mem_of_find?_eq_some hfind
    have hk : (k == kn) = true := by simpa using List.find?_some hfind
    rcases hok.entries _ hmem with ⟨c, hc⟩ | ⟨T, r, hT, hname⟩
    · obtain ⟨-, ci, cb'', -, -, hl', -, hdeps⟩ := hok.registered c _ hc
      have hk' := StateLemmas.kername_eq_of_beq hk
      subst hk'
      rw [hl] at hl'
      cases hl'
      exact hdeps b hb
    · obtain ⟨hid, ⟨iv, hiv, hall⟩, -⟩ := hok.inductives T r hT
      unfold IndIdOf at hid
      rw [hiv] at hid
      obtain ⟨j, hj, hjr⟩ := Option.map_eq_some_iff.1 hid
      have hjv : iv.all[j]? = some T := by
        obtain ⟨hlt, heq, -⟩ := List.idxOf?_eq_some_iff.mp hj
        rw [List.getElem?_eq_getElem hlt]
        simpa using heq
      obtain ⟨-, mib, ob, -, hli, -⟩ := hall j T hjv
      have hk' := StateLemmas.kername_eq_of_beq hk
      simp only at hk' hname
      unfold lookupInd at hli
      rw [← hjr] at hname
      simp only at hname
      rw [hname, hk', hfind] at hli
      cases hli
  · cases hf

/-- **`MachineLenv` of `erasePureD`'s output** at `.machine`, on the fragment of
`erasePureD_erasesM_fragZ`, under `extern := .preferAxiom`, with `Bool` and `Decidable` in the
closure as in Lean: the axioms `Nat.add`,
`Nat.shiftLeft`, the declarations of `Nat.casesOn`'s erasure, the dependencies of the realizer's
results and of a stored `Nat.rec`, and `RGoodS`. -/
theorem erasePureD_machineLenv_fragZ
    (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls) (hM : MutEnvM E B P decls view cfg Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) (hm : cfg.nat = .machine) (hF : FragZM decls Q)
    (hC : FragCasesM Q) (hL : FragLetM decls cfg Q)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hpa : cfg.extern = .preferAxiom)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hdec : ∃ iv, findDecl decls ``Decidable = some (.inductInfo iv))
    (hdd : DecDeclM (evalEnvOf view cfg decls))
    {lps : List Name} {e : Lean.Expr} {lenv : GlobalDeclarations} {tb : Option LBTerm}
    {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv tb, inl)) :
    MachineLenv E B (evalEnvOf view cfg decls) lenv := by
  have hce := erasePureD_casesEnv_fragZ hG hdc hM hD hm hF hC hL hsplit hax hpa hirr hbd hnpB hsc hcE hQ
    he hty hrun
  have hax4 := erasePureD_axioms_fragZ hG hdc hM hD hm hF hC hL hsplit hax hpa hirr hsc hcE hQ he hty hrun
  have h := stepsM_ofZ hG hdc hM hD hm hF hC hL hsplit
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hd, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hctx : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.length 0 0) List.nil cfg
      { «config» := cfg } ps₁ :=
    ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, fun _ _ h => (nomatch h), rfl⟩
  have hok₁ := (declare_okM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
      hG.sub hM.inj rfl hG.irr hG.phase hG.bn hax StateOKM.empty ⟨_, _, hd⟩).1
  obtain ⟨-, -, hgr⟩ := (stepIHM_of_stepsM h hG travFuel).expr travFuel (Nat.le_refl _) e
    hctx hsc (fun d _ hd => ⟨fun _ => ConstsIn.nameOccurs hcE hd.nameOccurs, fun h => (nomatch h)⟩)
    hQ hok₁ he hty hvis
  have hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false := fun cn cv hc hcfg => by
    have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  have hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup := fun n iv h =>
    (RegisterInd.ProgEnv.ind_all hG.prog (Extend.findDecl_sub hG.sub h)).1
  obtain ⟨bs, hbs, hg⟩ := declare_run (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hm hpa hirr
    hext hnd ⟨_, _, hd⟩
  have hEI₁ := declare_boolM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf hG.sub
    hM.inj rfl hG.irr hG.phase hG.bn hax StateOKM.empty hm ⟨_, _, hd⟩
  obtain ⟨ivD, hivD⟩ := hdec
  have hED₁ := declare_decM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf hG.sub
    hM.inj rfl hG.irr hG.phase hG.bn hax StateOKM.empty hm hivD ⟨_, _, hd⟩
  have hEB := StateLemmas.ErasesInd.ext hgr.ext hEI₁
  have hED := StateLemmas.ErasesInd.ext hgr.ext hED₁
  refine ⟨hax4 _ (by simp [natAxNames]), hax4 _ (by simp [natAxNames]), hce,
    ⟨resDeps_res hbd hEB hdd hED, fun b hl => StateOKM.body_deps hgr.inv hl rfl⟩, ?_⟩
  exact Middle.SatLBInst.rgoodS_of_axResOK (axResOK_of_parts
    (boolPart_of (casesEnvS_bool_of hG.prog hG.sub hbd hnpB hEB)) (decPart_of hG.prog hG.sub hdd hED))

/-- **`WfLB.axRes` of `erasePureD`'s output** at `.machine` on the fragment of
`erasePureD_erasesM_fragZ`. -/
theorem erasePureD_axResOK_fragZ
    (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls) (hM : MutEnvM E B P decls view cfg Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) (hm : cfg.nat = .machine) (hF : FragZM decls Q)
    (hC : FragCasesM Q) (hL : FragLetM decls cfg Q)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hpa : cfg.extern = .preferAxiom)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hdec : ∃ iv, findDecl decls ``Decidable = some (.inductInfo iv))
    (hdd : DecDeclM (evalEnvOf view cfg decls))
    {lps : List Name} {e : Lean.Expr} {lenv : GlobalDeclarations} {tb : Option LBTerm}
    {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv tb, inl)) :
    LcnfProof.LBEnv.G0.N.AxResOK lenv := by
  have h := stepsM_ofZ hG hdc hM hD hm hF hC hL hsplit
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hd, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hctx : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.length 0 0) List.nil cfg
      { «config» := cfg } ps₁ :=
    ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, fun _ _ h => (nomatch h), rfl⟩
  have hok₁ := (declare_okM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
      hG.sub hM.inj rfl hG.irr hG.phase hG.bn hax StateOKM.empty ⟨_, _, hd⟩).1
  obtain ⟨-, -, hgr⟩ := (stepIHM_of_stepsM h hG travFuel).expr travFuel (Nat.le_refl _) e
    hctx hsc (fun d _ hd => ⟨fun _ => ConstsIn.nameOccurs hcE hd.nameOccurs, fun h => (nomatch h)⟩)
    hQ hok₁ he hty hvis
  have hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false := fun cn cv hc hcfg => by
    have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  have hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup := fun n iv h =>
    (RegisterInd.ProgEnv.ind_all hG.prog (Extend.findDecl_sub hG.sub h)).1
  obtain ⟨bs, hbs, hg⟩ := declare_run (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hm hpa hirr
    hext hnd ⟨_, _, hd⟩
  have hEI₁ := declare_boolM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf hG.sub
    hM.inj rfl hG.irr hG.phase hG.bn hax StateOKM.empty hm ⟨_, _, hd⟩
  obtain ⟨ivD, hivD⟩ := hdec
  have hED₁ := declare_decM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf hG.sub
    hM.inj rfl hG.irr hG.phase hG.bn hax StateOKM.empty hm hivD ⟨_, _, hd⟩
  have hEB := StateLemmas.ErasesInd.ext hgr.ext hEI₁
  have hED := StateLemmas.ErasesInd.ext hgr.ext hED₁
  exact axResOK_of_parts
    (boolPart_of (casesEnvS_bool_of hG.prog hG.sub hbd hnpB hEB)) (decPart_of hG.prog hG.sub hdd hED)

/-- **`erasePureD_erasesM_statement'` on the fragment, every conjunct but six fields of `WfLB`**:
`ErasesM`, `ErasesDepsM`, `LenvClosed`, `MachineLenv`, and of `WfLB` the fields `closed`,
`bodies`, `axNoBody`, `axRes`, `rgood` (the latter inside `MachineLenv`). -/
theorem erasePureD_fragZ_all
    (hG : CoreEnvM E B P decls view cfg) (hdc : DepClosed decls) (hM : MutEnvM E B P decls view cfg Q)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) (hm : cfg.nat = .machine) (hF : FragZM decls Q)
    (hC : FragCasesM Q) (hL : FragLetM decls cfg Q)
    (hsplit : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
      {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
      (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
      (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
        ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hpa : cfg.extern = .preferAxiom)
    (hirr : cfg.remove_irrel_constr_args = false)
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hdec : ∃ iv, findDecl decls ``Decidable = some (.inductInfo iv))
    (hdd : DecDeclM (evalEnvOf view cfg decls)) (hN : NatOpsAxM (evalEnvOf view cfg decls))
    {lps : List Name} {e : Lean.Expr} {p : Program} {inl : List Kername}
    {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesM E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv ∧
      MachineLenv E B (evalEnvOf view cfg decls) lenv ∧ closedn 0 tb = true ∧
      NaturalModel.LBEvalFuel.BodiesClosed lenv ∧ LcnfProof.LBEnv.G0.N.AxNoBody lenv ∧
      LcnfProof.LBEnv.G0.N.AxResOK lenv := by
  obtain ⟨lenv, tb, rfl, her, hdeps, hcl⟩ :=
    erasePureD_erasesM_fragZ hG hdc hM hD hm hF hC hL hsplit hax hsc hcE hQ he hty hrun
  exact ⟨lenv, tb, rfl, her, hdeps, hcl,
    erasePureD_machineLenv_fragZ hG hdc hM hD hm hF hC hL hsplit hax hpa hirr hbd hnpB hdec hdd hsc hcE hQ
      he hty hrun,
    by simpa using ErasesM.closed he her, fun kn cb b h1 h2 => (hcl kn cb b h1 h2).1,
    erasePureD_axNoBody_fragZ hG hdc hM hD hm hF hC hL hsplit hax hN hsc hcE hQ he hty hrun,
    erasePureD_axResOK_fragZ hG hdc hM hD hm hF hC hL hsplit hax hpa hirr hbd hnpB hdec hdd hsc hcE hQ
      he hty hrun⟩

end

end EraseProof.Machine.Trav.M
