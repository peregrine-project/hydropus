import EraseProof.Machine.Iface4.CasesNatW
import EraseProof.Machine.Trav.M.FragSNWf

/-!
# `MachineLenv` and `WfLB` on the fragment with `Nat.casesOn` under `CasesNatOracleMW`

`CondSMNW` collects the conditions on a program and a fragment with `Nat.zero`, `Nat.succ` and
`Nat.casesOn` spines; one of them is `CasesNatOracleMW` (the oracle's answers under the locals of a
well-formed context, `Iface4/SuccOracleL.lean`). `erasePureD_fragSN_wfW`: under these conditions the
conclusion of `erasePureD_erasesM_statement'` holds, except the fields `sat`, `satL`, `noLimbs` of
`WfLB`. `CondSMN.toW`: the conditions `CondSMN` of `Trav/M/FragSNWf.lean` give `CondSMNW`.

Counterpart: MetaRocq's `erase_global_decls_wf` / `erase_correct`'s environment part
(`MR E/ErasureFunctionProperties.v`); `WfLB` has none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame Machine Machine.Trav
open EraseProof.Machine.Iface4

/-- **The conditions of `erasePureD_erasesM_fragSNW`** on the closure, the configuration and the
fragment test (its premises, bundled: decidable checks and facts of the program, and the open
structure `CasesNatOracleMW`). -/
structure CondSMNW {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ)
    (P decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (Q : Lean.Expr → Prop) :
    Prop where
  env : CoreEnvM E B P decls view cfg
  /-- Dependency closure of the closure's declarations (`CoreEnvM` has only `DepClosedA`): the
  scope lemmas read every value of the closure. -/
  deps : DepClosed decls
  mutEnv : MutEnvMR E B P decls view cfg NatAx Q
  frame : FrameM.DeclsOK ⟨decls, view⟩ cfg
  machine : cfg.nat = .machine
  preferAxiom : cfg.extern = .preferAxiom
  irr : cfg.remove_irrel_constr_args = false
  frag : FragSM decls Q
  cases : FragCasesNM cfg Q
  natCases : NatCasesEnvM decls
  oracle : CasesNatOracleMW E B cfg decls Q
  boolDecl : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls)
  letE : FragLetM decls cfg Q
  nat : NatEnvM E B
  split : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {S : Name → Prop} {tc : TravCtx} {k : Nat}
    {t : Metalean.Expr ζ lps.length n}, machineMaxLiteral < k →
    TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
    (∀ d us, OccursAt d us (.lit (.natVal k)) → InScope tc lps S d us) → Q (.lit (.natVal k)) →
    (∀ d us, OccursAt d us (natLimbSplit k) → InScope tc lps S d us) ∧ Q (natLimbSplit k) ∧
      ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧ ∃ T, E[Γ] ⊢ t' : T
  ax : AxDeclOKM E B (evalEnvOf view cfg decls)

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- `erasePureD_erasesM_fragSNW` from the bundled conditions. -/
theorem CondSMNW.erases (h : CondSMNW E B P decls view cfg Q) {lps : List Name} {e : Lean.Expr}
    {p : Program} {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesM E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv :=
  erasePureD_erasesM_fragSNW h.env h.deps h.mutEnv h.frame h.machine h.preferAxiom h.irr h.frag h.cases h.letE
    h.nat h.natCases h.oracle h.boolDecl h.split h.ax hsc hcE hQ he hty hrun

/-- **The states of `erasePureD`'s run on the fragment**: the state after
`declareNatMachineDeps` and the traversal's final state, related by `GrowsM`; the output's λ□
environment is the final state's. -/
theorem erasePureD_finalState_fragSNW (h : CondSMNW E B P decls view cfg Q) {lps : List Name}
    {e : Lean.Expr} {lenv : GlobalDeclarations} {tb : Option LBTerm} {inl : List Kername}
    {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv tb, inl)) :
    ∃ (u : Unit) (st₁ : ErasureState) (ps₁ : PureState) (st' : ErasureState) (ps' : PureState),
      (declareNatMachineDeps (m := PureM)).runPure {} { «config» := cfg } ⟨decls, view⟩ {} =
        .ok ((u, st₁), ps₁) ∧
      GrowsM E B (evalEnvOf view cfg decls) (fun d => (findDecl decls d).isSome) st₁ st' ps₁ ps' ∧
      st'.gdecls = lenv := by
  have hS := stepsMI_ofSNW h.env h.deps h.mutEnv h.frame h.machine h.frag h.cases h.letE h.nat h.natCases
    h.oracle h.boolDecl h.split
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hd, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hctx : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.length 0 0) List.nil cfg
      { «config» := cfg } ps₁ :=
    ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, fun _ _ h => (nomatch h), rfl⟩
  have hok₁ := (declare_okM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) h.env.prog h.env.wf
      h.env.sub h.mutEnv.inj rfl h.env.irr h.env.phase h.env.bn h.ax StateOKM.empty ⟨_, _, hd⟩).1
  have hI₁ := natDepsReg_declare h.env h.mutEnv.inj h.machine h.preferAxiom h.irr h.ax hd
  obtain ⟨-, -, hgr⟩ := (stepIHMI_of_stepsMI hS h.env travFuel).expr travFuel (Nat.le_refl _) e
    hctx (ScopeOK.toX hsc)
    (fun d _ hd => ⟨fun _ => ConstsIn.nameOccurs hcE hd.nameOccurs, fun h => (nomatch h)⟩)
    hQ hok₁ hI₁ (fun _ _ h => by cases h) he hty hvis
  exact ⟨u, st₁, ps₁, st', ps', hd, hgr, rfl⟩

/-- The λ□ environment after `declareNatMachineDeps` holds the operations as axioms without
body (`declare_run`, `lookup_natAx`), under the conditions. -/
theorem CondSMNW.declare_lookup (h : CondSMNW E B P decls view cfg Q) {u : Unit} {s : ErasureState}
    {ps' : PureState}
    (hd : (declareNatMachineDeps (m := PureM)).runPure {} { «config» := cfg } ⟨decls, view⟩ {} =
      .ok ((u, s), ps')) :
    ∀ n ∈ natAxNames, lookupConst s.gdecls (toKername n) = some ⟨none⟩ := by
  have hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false := fun cn cv hc hcfg => by
    have hph := h.env.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  have hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup := fun n iv hc =>
    (RegisterInd.ProgEnv.ind_all h.env.prog (Extend.findDecl_sub h.env.sub hc)).1
  obtain ⟨bs, hbs, hg⟩ := Machine.declare_run (tc := { «config» := cfg }) (pc := ⟨decls, view⟩)
    h.machine h.preferAxiom h.irr hext hnd ⟨_, _, hd⟩
  exact fun n hn => by rw [hg]; exact lookup_natAx hbs hn

/-- **The operations' axioms stay in `erasePureD`'s output** on the fragment. -/
theorem erasePureD_axioms_fragSNW (h : CondSMNW E B P decls view cfg Q) {lps : List Name}
    {e : Lean.Expr} {lenv : GlobalDeclarations} {tb : Option LBTerm} {inl : List Kername}
    {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv tb, inl)) :
    ∀ n ∈ natAxNames, lookupConst lenv (toKername n) = some ⟨none⟩ := by
  obtain ⟨u, st₁, ps₁, st', ps', hd, hgr, rfl⟩ :=
    erasePureD_finalState_fragSNW h hsc hcE hQ he hty hrun
  exact fun n hn => lookupConst_of_lenvExt hgr.ext (h.declare_lookup hd n hn)

/-- **`MachineLenv.cases` for `erasePureD`'s output** on the fragment. -/
theorem erasePureD_casesEnv_fragSNW (h : CondSMNW E B P decls view cfg Q)
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    {lps : List Name} {e : Lean.Expr} {lenv : GlobalDeclarations} {tb : Option LBTerm}
    {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv tb, inl)) :
    CasesEnvS defaultFlags lenv := by
  have hax4 := erasePureD_axioms_fragSNW h hsc hcE hQ he hty hrun
  obtain ⟨u, st₁, ps₁, st', ps', hd, hgr, rfl⟩ :=
    erasePureD_finalState_fragSNW h hsc hcE hQ he hty hrun
  have hEI₁ := declare_boolM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) h.env.prog h.env.wf
    h.env.sub h.mutEnv.inj rfl h.env.irr h.env.phase h.env.bn h.ax StateOKM.empty h.machine ⟨_, _, hd⟩
  exact ⟨rfl, hax4 _ (by simp [natAxNames]), hax4 _ (by simp [natAxNames]),
    casesEnvS_bool_of h.env.prog h.env.sub hbd hnpB (StateLemmas.ErasesInd.ext hgr.ext hEI₁)⟩

/-- **`MachineLenv` of `erasePureD`'s output** on the fragment, with `Bool` and `Decidable` in
the closure as in Lean. -/
theorem erasePureD_machineLenv_fragSNW (h : CondSMNW E B P decls view cfg Q)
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
  have hce := erasePureD_casesEnv_fragSNW h hbd hnpB hsc hcE hQ he hty hrun
  have hax4 := erasePureD_axioms_fragSNW h hsc hcE hQ he hty hrun
  obtain ⟨u, st₁, ps₁, st', ps', hd, hgr, rfl⟩ :=
    erasePureD_finalState_fragSNW h hsc hcE hQ he hty hrun
  have hEI₁ := declare_boolM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) h.env.prog h.env.wf
    h.env.sub h.mutEnv.inj rfl h.env.irr h.env.phase h.env.bn h.ax StateOKM.empty h.machine ⟨_, _, hd⟩
  obtain ⟨ivD, hivD⟩ := hdec
  have hED₁ := declare_decM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) h.env.prog h.env.wf
    h.env.sub h.mutEnv.inj rfl h.env.irr h.env.phase h.env.bn h.ax StateOKM.empty h.machine hivD
    ⟨_, _, hd⟩
  have hEB := StateLemmas.ErasesInd.ext hgr.ext hEI₁
  have hED := StateLemmas.ErasesInd.ext hgr.ext hED₁
  refine ⟨hax4 _ (by simp [natAxNames]), hax4 _ (by simp [natAxNames]), hce,
    ⟨resDeps_res hbd hEB hdd hED, fun b hl => StateOKM.body_deps hgr.inv hl rfl⟩, ?_⟩
  exact Middle.SatLBInst.rgoodS_of_axResOK (axResOK_of_parts
    (boolPart_of (casesEnvS_bool_of h.env.prog h.env.sub hbd hnpB hEB))
    (decPart_of h.env.prog h.env.sub hdd hED))

/-- **`WfLB.axRes` of `erasePureD`'s output** on the fragment. -/
theorem erasePureD_axResOK_fragSNW (h : CondSMNW E B P decls view cfg Q)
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
  obtain ⟨u, st₁, ps₁, st', ps', hd, hgr, rfl⟩ :=
    erasePureD_finalState_fragSNW h hsc hcE hQ he hty hrun
  have hEI₁ := declare_boolM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) h.env.prog h.env.wf
    h.env.sub h.mutEnv.inj rfl h.env.irr h.env.phase h.env.bn h.ax StateOKM.empty h.machine ⟨_, _, hd⟩
  obtain ⟨ivD, hivD⟩ := hdec
  have hED₁ := declare_decM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) h.env.prog h.env.wf
    h.env.sub h.mutEnv.inj rfl h.env.irr h.env.phase h.env.bn h.ax StateOKM.empty h.machine hivD
    ⟨_, _, hd⟩
  have hEB := StateLemmas.ErasesInd.ext hgr.ext hEI₁
  have hED := StateLemmas.ErasesInd.ext hgr.ext hED₁
  exact axResOK_of_parts (boolPart_of (casesEnvS_bool_of h.env.prog h.env.sub hbd hnpB hEB))
    (decPart_of h.env.prog h.env.sub hdd hED)

/-- **`WfLB.axNoBody` of `erasePureD`'s output** on the fragment. -/
theorem erasePureD_axNoBody_fragSNW (h : CondSMNW E B P decls view cfg Q)
    (hN : NatOpsAxM (evalEnvOf view cfg decls))
    {lps : List Name} {e : Lean.Expr} {lenv : GlobalDeclarations} {tb : Option LBTerm}
    {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv tb, inl)) :
    LcnfProof.LBEnv.G0.N.AxNoBody lenv := by
  obtain ⟨u, st₁, ps₁, st', ps', hd, hgr, rfl⟩ :=
    erasePureD_finalState_fragSNW h hsc hcE hQ he hty hrun
  exact axNoBody_of_stateOKM hgr.inv hN

/-- **`WfLB.wfix` and `WfLB.lenvWfix` of `erasePureD`'s output** on the fragment. -/
theorem erasePureD_wfix_fragSNW (h : CondSMNW E B P decls view cfg Q)
    {lps : List Name} {e : Lean.Expr} {lenv : GlobalDeclarations} {tb : LBTerm}
    {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv (some tb), inl)) :
    LcnfProof.LBEnv.G0.wfix tb = true ∧ LcnfProof.LBEnv.G0.LenvWfix lenv := by
  obtain ⟨lenv', tb', hp, her, -, -⟩ := h.erases hsc hcE hQ he hty hrun
  cases hp
  obtain ⟨u, st₁, ps₁, st', ps', hd, hgr, hst⟩ :=
    erasePureD_finalState_fragSNW h hsc hcE hQ he hty hrun
  rw [← hst]
  exact ⟨ErasesM.wfix0 her, lenvWfix0_of_stateOKM hgr.inv⟩

/-- **`WfLB.input` of `erasePureD`'s output** on the fragment. -/
theorem erasePureD_input_fragSNW (h : CondSMNW E B P decls view cfg Q)
    {lps : List Name} {e : Lean.Expr} {lenv : GlobalDeclarations} {tb : LBTerm}
    {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv (some tb), inl)) :
    LcnfProof.PassB.N.inputCheck lenv tb = true := by
  obtain ⟨lenv', tb', hp, her, -, hcl⟩ := h.erases hsc hcE hQ he hty hrun
  cases hp
  rw [inputCheckN_eq]
  exact LcnfProof.PassB5.inputCheck_of_closed (by simpa using ErasesM.closed he her)
    (fun kn cb b h1 h2 => (hcl kn cb b h1 h2).1)

/-- **`erasePureD_erasesM_statement'` on the fragment with `Nat.casesOn` spines, every conjunct
but three fields of `WfLB`** (`sat`, `satL`, `noLimbs`), under the open structure
`CasesNatOracleMW` (in `CondSMNW`): for a closure with the conditions `CondSMNW`, `Bool` and
`Decidable` as in Lean, the operations' declarations axiomatized (`NatOpsAxM`). -/
theorem erasePureD_fragSN_wfW (h : CondSMNW E B P decls view cfg Q)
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
      LcnfProof.PassB.N.inputCheck lenv tb = true ∧ LcnfProof.LBEnv.G0.wfix tb = true ∧
      LcnfProof.LBEnv.G0.LenvWfix lenv ∧ LcnfProof.LBEnv.G0.N.AxResOK lenv := by
  obtain ⟨lenv, tb, rfl, her, hdeps, hcl⟩ := h.erases hsc hcE hQ he hty hrun
  obtain ⟨hw, hlw⟩ := erasePureD_wfix_fragSNW h hsc hcE hQ he hty hrun
  exact ⟨lenv, tb, rfl, her, hdeps, hcl,
    erasePureD_machineLenv_fragSNW h hbd hnpB hdec hdd hsc hcE hQ he hty hrun,
    by simpa using ErasesM.closed he her, fun kn cb b h1 h2 => (hcl kn cb b h1 h2).1,
    erasePureD_axNoBody_fragSNW h hN hsc hcE hQ he hty hrun,
    erasePureD_input_fragSNW h hsc hcE hQ he hty hrun, hw, hlw,
    erasePureD_axResOK_fragSNW h hbd hnpB hdec hdd hsc hcE hQ he hty hrun⟩

end

end EraseProof.Machine.Trav.M

namespace EraseProof.Machine.Trav.M

/-- The conditions `CondSMN` give the conditions `CondSMNW`. -/
theorem CondSMN.toW {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
    (h : CondSMN E B P decls view cfg Q) : CondSMNW E B P decls view cfg Q :=
  { h with oracle := h.oracle.toW }

end EraseProof.Machine.Trav.M
