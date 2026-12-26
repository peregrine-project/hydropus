import EraseProof.Machine.Trav.Declare

/-!
# `erasePureD` at `.machine` on programs that pass the fragment test

`erasePureD_erasesM_plain`: the erasure statement of `erasePureD` (`erasePureD_erasesM_statement'`
without its `WfLB` and `MachineLenv` conjuncts) for programs that pass the fragment test of the
`.peano` proof (`collectDeps`, on a `MachineFree` closure: no literal, no
`Nat.zero`, `Nat.succ`, `Nat.casesOn`), at `nat := .machine`, when the closure declares the four
operations as λ□ axioms (`AxDeclOK`), has no recursor of `Nat` and passes the closure conditions
of the translation (`NatPlainHyp`, `ValuesPlain`). The proof runs the `.peano` proof's induction
(at any `nat` setting) from the state after `declareNatMachineDeps` (`declare_ok`) and
translates its erasure and dependency derivations into `ErasesM`, `ErasesDepsM`.

Counterpart: `erase_correct`, its erasure part (`MR E/ErasureFunctionProperties.v:172`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {P : Lean.Expr → Prop}

/-- The values of the closure's declarations that the erasure relation on declarations erases as values (not axiomatized,
no compiled pre-definition) satisfy `P`. -/
def ValuesOK (σ : EvalEnv) (P : Lean.Expr → Prop) : Prop :=
  ∀ c ci v, findDecl σ.decls c = some ci → ci.value? (allowOpaque := true) = some v →
    σ.axiomatized ci = false → σ.recPre? ci = none → P v

/-- The compiled pre-definitions of the closure satisfy `P`. -/
def PresOK (σ : EvalEnv) (P : Lean.Expr → Prop) : Prop :=
  ∀ c ci pre, findDecl σ.decls c = some ci → σ.recPre? ci = some pre → P pre

theorem ErasesDecl.toM_of (H : ToMHyp σ P) (hv : ValuesOK σ P) (hp : PresOK σ P) {c : Name}
    {ci : ConstantInfo} {cb : ConstantBody} (hc : findDecl σ.decls c = some ci)
    (h : ErasesDecl E B σ ci cb) : ErasesDeclM E B σ ci cb := by
  unfold ErasesDecl at h
  unfold ErasesDeclM
  split at h
  · rename_i hv'
    simp only [hv']
    exact h
  · rename_i v hv'
    simp only [hv']
    rcases h with h | ⟨h1, h2, b', h3, h4⟩ | ⟨h1, pre, x, b, t, h2, h3, h4, h5, h6, h7, h8, h9⟩
    · exact .inl h
    · exact .inr (.inl ⟨h1, h2, b', h3, Erases.toM_of H h4 (hv c ci v hc hv' h1 h2)⟩)
    · exact .inr (.inr ⟨h1, pre, x, b, t, h2, h3, h4, h5, h6,
        Erases.toM_of H h7 (hp c ci pre hc h2), h8, h9⟩)

/-- **The dependencies of the `.peano` relation give `ErasesDepsM`** under the closure conditions
of `P`. -/
theorem ErasesDeps.toM_of (H : ToMHyp σ P) (hv : ValuesOK σ P) (hp : PresOK σ P)
    {lenv : GlobalDeclarations} {t : LBTerm}
    (h : ErasesDeps E B σ lenv t) : ErasesDepsM E B σ lenv t := by
  induction h with
  | box => exact .box
  | bvar => exact .bvar
  | fvar => exact .fvar
  | lambda _ ih => exact .lambda ih
  | letIn _ _ ih1 ih2 => exact .letIn ih1 ih2
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | const h1 h2 h3 _ ih => exact .const h1 h2 (ErasesDecl.toM_of H hv hp h1 h3) ih
  | construct h1 h2 _ ih => exact .construct h1 h2 ih
  | case h1 h2 _ _ ih1 ih2 => exact .case h1 h2 ih1 ih2
  | proj h1 h2 _ ih => exact .proj h1 h2 ih
  | fix _ ih => exact .fix ih

open Steps in
/-- **`erasePureD` at `.machine` on the fragment of the `.peano` proof**: a program that passes
the fragment test `collectDeps`, whose closure declares the four operations as λ□ axioms and
passes the closure conditions of the translation, is erased by `erasePureD` to an untyped
program whose main term erases the input (`ErasesM`) with erased dependencies (`ErasesDepsM`) in
a closed λ□ environment. -/
theorem erasePureD_erasesM_plain {P decls : List ConstantInfo} {lps : List Name} {e : Lean.Expr}
    {view : EnvView} {cfg : ErasureConfig} {p : Program} {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsOK E B view cfg P) {t : Metalean.Expr ζ lps.length 0}
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hcol : collectDeps view cfg e = .ok decls)
    (hax : AxDeclOK E B (evalEnvOf view cfg decls))
    (hN : NatPlainHyp (evalEnvOf view cfg decls) cfg)
    (hv : ValuesOK (evalEnvOf view cfg decls) (NatPlainM cfg))
    (hrun : erasePureD view cfg decls e = .ok (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesM E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv := by
  have hG := coreEnv_of_collectDeps henv hwf hview hpre he hcol
  obtain ⟨-, -, -, -, -, hcE, -, ⟨hrfE, -⟩, -, -, -⟩ := collectDeps_spec henv hview hpre he hcol
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hdecl, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hok₁ := (declare_ok (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) henv hwf hG.sub
    hG.inj rfl hG.irr hG.phase hG.bn hax StateOK.empty ⟨_, _, hdecl⟩).1
  have hctx : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.length 0 0) List.nil cfg { «config» := cfg } ps₁ :=
    ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, fun _ _ h => (nomatch h), rfl⟩
  have hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome) := fun c hc => by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hc
    refine ⟨ci, hci, fun v hv hthm hcs d hd => ?_⟩
    rw [TravFrame.declView_value] at hv
    rcases hq : preDef? view cfg ci with _ | q
    · rw [hq] at hv
      exact ConstsIn.nameOccurs (hG.value_consts hci hv hthm hcs).1 hd
    · rw [hq] at hv
      cases hv
      have hcsn : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone := by
        simp [EvalEnv.casesOn?, (findDecl_eq_some hci).2, hcs]
      exact ConstsIn.nameOccurs (hG.preRead ci (findDecl_eq_some hci).1 _ hq hcsn).1 hd
  obtain ⟨her, hdeps, hgr⟩ :=
    (stepIH_of_stepsB stepsB_all hG travFuel).expr travFuel (Nat.le_refl _) e hctx
    hsc (fun d _ hd => ⟨fun _ => ConstsIn.nameOccurs hcE hd.nameOccurs, fun h => (nomatch h)⟩)
    (collectDeps_machineFree henv hview hpre he hcol).1
    (collectDeps_natPlain henv hview hpre he hcol).1 hrfE hok₁ he hty hvis
  have hP : NatPlainM cfg e :=
    ⟨(collectDeps_natPlain henv hview hpre he hcol).1, (collectDeps_machineFree henv hview hpre he hcol).1⟩
  have hpres : PresOK (evalEnvOf view cfg decls) (NatPlainM cfg) :=
    fun c ci pre hc hp => hN.pre c ci pre hc hp
  exact ⟨_, _, rfl, Erases.toM_natPlain hN her hP,
    ErasesDeps.toM_of hN.toMHyp hv hpres hdeps, hgr.inv.closed⟩

open Steps in
/-- **The four axioms are in `erasePureD`'s λ□ environment** on the fragment of the `.peano` proof
(the conjuncts `MachineLenv.add`, `MachineLenv.shl` and the axioms `Nat.beq`, `Nat.sub` of
`MachineLenv.cases`), under `extern := .preferAxiom` with `Bool` in the closure: the declarations
put them at the bottom of the environment (`declare_run`, `lookup_natAx`) and the traversal keeps
every lookup (`lookupConst_of_lenvExt`). -/
theorem erasePureD_axioms_plain {P decls : List ConstantInfo} {lps : List Name} {e : Lean.Expr}
    {view : EnvView} {cfg : ErasureConfig} {lenv : GlobalDeclarations} {tb : Option LBTerm}
    {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsOK E B view cfg P) {t : Metalean.Expr ζ lps.length 0}
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hcol : collectDeps view cfg e = .ok decls) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hax : AxDeclOK E B (evalEnvOf view cfg decls))
    (hbool : ∃ iv, findDecl decls ``Bool = some (.inductInfo iv))
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv tb, inl)) :
    ∀ n ∈ natAxNames, lookupConst lenv (toKername n) = some ⟨none⟩ := by
  have hG := coreEnv_of_collectDeps henv hwf hview hpre he hcol
  obtain ⟨-, -, -, -, -, hcE, -, ⟨hrfE, -⟩, -, -, -⟩ := collectDeps_spec henv hview hpre he hcol
  obtain ⟨ivB, hivB⟩ := hbool
  have hirr : cfg.remove_irrel_constr_args = false :=
    hG.irr ivB ⟨_, (findDecl_eq_some hivB).1, rfl⟩
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hdecl, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hok₁ := (declare_ok (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) henv hwf hG.sub
    hG.inj rfl hG.irr hG.phase hG.bn hax StateOK.empty ⟨_, _, hdecl⟩).1
  have hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false := fun cn cv hc hcfg => by
    have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  have hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup := fun n iv h =>
    (RegisterInd.ProgEnv.ind_all henv (Extend.findDecl_sub hG.sub h)).1
  obtain ⟨bs, hbs, hg⟩ := declare_run (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hm hpa hirr
    hext hnd ⟨_, _, hdecl⟩
  have hctx : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.length 0 0) List.nil cfg { «config» := cfg } ps₁ :=
    ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, fun _ _ h => (nomatch h), rfl⟩
  have hsc : ScopeOK view cfg decls (fun d => (findDecl decls d).isSome) := fun c hc => by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hc
    refine ⟨ci, hci, fun v hv hthm hcs d hd => ?_⟩
    rw [TravFrame.declView_value] at hv
    rcases hq : preDef? view cfg ci with _ | q
    · rw [hq] at hv
      exact ConstsIn.nameOccurs (hG.value_consts hci hv hthm hcs).1 hd
    · rw [hq] at hv
      cases hv
      have hcsn : (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ ci.name).isNone := by
        simp [EvalEnv.casesOn?, (findDecl_eq_some hci).2, hcs]
      exact ConstsIn.nameOccurs (hG.preRead ci (findDecl_eq_some hci).1 _ hq hcsn).1 hd
  intro n hn
  have hl : lookupConst st₁.gdecls (toKername n) = some ⟨none⟩ := by
    rw [hg]; exact lookup_natAx hbs hn
  exact travKeeps_core hG hctx hsc
    (fun d _ hd => ⟨fun _ => ConstsIn.nameOccurs hcE hd.nameOccurs, fun h => (nomatch h)⟩)
    (collectDeps_machineFree henv hview hpre he hcol).1
    (collectDeps_natPlain henv hview hpre he hcol).1 hrfE hok₁ he hty hvis hl

end EraseProof.Machine.Trav
