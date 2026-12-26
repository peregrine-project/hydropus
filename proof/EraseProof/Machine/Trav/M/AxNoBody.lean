import EraseProof.Machine.Trav.M.FragZ
import EraseProof.Machine.Trav.M.WfClosed

/-!
# `WfLB.axNoBody` of `erasePureD`'s output at `.machine`

`axNoBody_of_stateOKM`: in a state with the invariant of the traversal's state, every λ□ constant whose kername
is a realised operation (`natOpOf`) has no body, when the closure's declarations with such a
kername have no value or are axiomatized (`NatOpsAxM`, a decidable check on the closure): the
first entry of the kername is a registered constant's, whose body erases its declaration
(`ErasesDeclM`), or a block's, which `lookupConst` does not return.
`erasePureD_axNoBody_fragZ`: the field `axNoBody` of `WfLB` for `erasePureD`'s output on the
fragment of `erasePureD_erasesM_fragZ`, from the invariant of the final state.

Counterpart: none (the realised operations of the `.machine` encoding).
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM ErasesDeclM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame Machine

/-- The closure's declarations whose kernames are realised operations have no λ□ body: no value,
or axiomatized. -/
def NatOpsAxM (σ : EvalEnv) : Prop :=
  ∀ n ci, findDecl σ.decls n = some ci →
    (LcnfProof.PassB.N.natOpOf (toKername n)).isSome = true →
    ci.value? (allowOpaque := true) = none ∨ σ.axiomatized ci = true

/-- `NatOpsAxM` holds on the empty closure. -/
theorem natOpsAxM_nil {σ : EvalEnv} (h : σ.decls = List.nil) : NatOpsAxM σ := by
  intro n ci hci
  rw [h] at hci
  cases hci

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}

/-- **The realised operations have no body** in a state with the invariant. -/
theorem axNoBody_of_stateOKM {st : ErasureState} (hok : StateOKM E B σ st) (hN : NatOpsAxM σ) :
    LcnfProof.LBEnv.G0.N.AxNoBody st.gdecls := by
  intro c hc d hd
  unfold lookupConst at hd
  split at hd
  · rename_i kn cb hf
    cases hd
    have hmem := List.mem_of_find?_eq_some hf
    have hkn : kn = c := by
      have := List.find?_some hf
      simpa using this
    subst hkn
    rcases hok.entries _ hmem with ⟨c', hc'⟩ | ⟨T, r, hT, hbn⟩
    · obtain ⟨hk, ci, cb', hci, -, hl, hdecl, -⟩ := hok.registered c' _ hc'
      have hcb : cb' = d := by
        unfold lookupConst at hl
        rw [hf] at hl
        cases hl
        rfl
      subst hcb
      have hop : (LcnfProof.PassB.N.natOpOf (toKername c')).isSome = true := by
        rw [← hk]; exact hc
      unfold ErasesDeclM at hdecl
      rcases hN c' ci hci hop with hv | hax
      · rw [hv] at hdecl; exact hdecl
      · split at hdecl
        · exact hdecl
        · rcases hdecl with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
          · exact h
          · rw [hax] at h; cases h
          · rw [hax] at h; cases h
    · exfalso
      obtain ⟨hid, ⟨iv, hiv, hall⟩, -⟩ := hok.inductives T r hT
      unfold IndIdOf at hid
      rw [hiv] at hid
      obtain ⟨j, hj, hjr⟩ := Option.map_eq_some_iff.1 hid
      have hjT : iv.all[j]? = some T := by
        have := List.idxOf?_eq_some_iff.1 hj
        exact List.getElem?_eq_some_iff.2 ⟨this.1, this.2.1⟩
      obtain ⟨-, mib, ob, -, hli, -⟩ := hall j T hjT
      unfold lookupInd at hli
      have hb : blockKername iv = r.1.mutualBlockName := by rw [← hjr]
      rw [show (⟨blockKername iv, j⟩ : InductiveId).mutualBlockName = blockKername iv from rfl, hb,
        hbn, hf] at hli
      cases hli
  · cases hd

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop}

/-- **The final state of `erasePureD` at `.machine` has the invariant**, from `StepsM` and the
invariant after `declareNatMachineDeps` (the proof of `erasePureD_erasesM_of_stepsM`, keeping
the end state). -/
theorem erasePureD_stateM_of_stepsM (h : StepsM E B decls view cfg Q)
    (hG : CoreEnvM E B P decls view cfg) {lps : List Name} {e : Lean.Expr}
    {lenv : GlobalDeclarations} {tb : Option LBTerm} {inl : List Kername}
    {t : Metalean.Expr ζ lps.length 0}
    (hdecl : ∀ u s ps', (declareNatMachineDeps (m := PureM)).runPure {} { «config» := cfg }
      ⟨decls, view⟩ {} = .ok ((u, s), ps') → StateOKM E B (evalEnvOf view cfg decls) s)
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv tb, inl)) :
    ∃ st, StateOKM E B (evalEnvOf view cfg decls) st ∧ st.gdecls = lenv := by
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hd, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hctx : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.length 0 0) List.nil cfg
      { «config» := cfg } ps₁ :=
    ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, fun _ _ h => (nomatch h), rfl⟩
  obtain ⟨-, -, hgr⟩ := (stepIHM_of_stepsM h hG travFuel).expr travFuel (Nat.le_refl _) e
    hctx hsc (fun d _ hd => ⟨fun _ => ConstsIn.nameOccurs hcE hd.nameOccurs, fun h => (nomatch h)⟩)
    hQ (hdecl _ _ _ hd) he hty hvis
  exact ⟨_, hgr.inv, rfl⟩

/-- **`WfLB.axNoBody` of `erasePureD`'s output at `.machine`**, on the fragment of
`erasePureD_erasesM_fragZ`, when the closure's declarations named as realised operations have no
value or are axiomatized (`NatOpsAxM`). -/
theorem erasePureD_axNoBody_fragZ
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
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hN : NatOpsAxM (evalEnvOf view cfg decls))
    {lps : List Name} {e : Lean.Expr} {lenv : GlobalDeclarations} {tb : Option LBTerm}
    {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv tb, inl)) :
    LcnfProof.LBEnv.G0.N.AxNoBody lenv := by
  obtain ⟨st, hok, rfl⟩ := erasePureD_stateM_of_stepsM (stepsM_ofZ hG hdc hM hD hm hF hC hL hsplit) hG
    (fun _ _ _ hd => (declare_okM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
      hG.sub hM.inj rfl hG.irr hG.phase hG.bn hax StateOKM.empty ⟨_, _, hd⟩).1)
    hsc hcE hQ he hty hrun
  exact axNoBody_of_stateOKM hok hN

/-- **The operations' axioms of `declareNatMachineDeps` stay in `erasePureD`'s output** at
`.machine` (the parts `add`, `shl` of `MachineLenv`), on the fragment of
`erasePureD_erasesM_fragZ`, under `extern := .preferAxiom`: the declarations put their axioms
without body in the λ□ environment (`declare_run`, `lookup_natAx`) and the traversal keeps every
lookup (`lookupConst_of_lenvExt`). -/
theorem erasePureD_axioms_fragZ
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
    {lps : List Name} {e : Lean.Expr} {lenv : GlobalDeclarations} {tb : Option LBTerm}
    {inl : List Kername} {t : Metalean.Expr ζ lps.length 0}
    (hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome))
    (hcE : ConstsIn (fun c => (findDecl decls c).isSome) e) (hQ : Q e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv tb, inl)) :
    ∀ n ∈ natAxNames, lookupConst lenv (toKername n) = some ⟨none⟩ := by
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
  intro n hn
  have hl : lookupConst st₁.gdecls (toKername n) = some ⟨none⟩ := by
    rw [hg]; exact lookup_natAx hbs hn
  exact lookupConst_of_lenvExt hgr.ext hl

end

end EraseProof.Machine.Trav.M
