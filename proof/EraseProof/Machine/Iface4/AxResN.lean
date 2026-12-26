import EraseProof.Machine.Trav.M.FragSNWf
import EraseProof.Machine.Iface4.StateXDecl
import EraseProof.Machine.Iface4.LamN
import EraseProof.Machine.Iface4.EntriesL

/-!
# Erased dependencies in a state of the traversal

Let `st` be a state of the traversal with the invariant `StateOKMX`, and `lenv` its λ□ environment.

* `StateOKMX.body_deps`: every stored body of `lenv` has erased dependencies (`ErasesDepsMR`).
* `StateOKMX.const_deps`: every λ□ constant with an entry in `lenv` has erased dependencies.
* `entriesLMR_of_stateOKMX`: `lenv` satisfies `EntriesLMR`.

The last two assume that the kername of `Nat.rec` differs from the kernames of the other registered
constants.

Counterpart: MetaRocq's `erase_global_erases_deps` (`MR E/ErasureFunctionProperties.v:172`).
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

/-- **`AxResOK` of every extension of the declared λ□ environment**: at `.machine`, with `Bool`
declared as in Lean and not a proposition, and `Decidable` in the closure, every `lenv` that
extends the λ□ environment after `declareNatMachineDeps` satisfies `AxResOK`.
Counterpart: none. -/
theorem axResOK_of_declareN (hG : CoreEnvM E B P decls view cfg) (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hm : cfg.nat = .machine)
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hdec : ∃ iv, findDecl decls ``Decidable = some (.inductInfo iv))
    (hdd : DecDeclM (evalEnvOf view cfg decls)) {u : Unit} {st₁ : ErasureState}
    {ps₁ : PureState}
    (hd : (declareNatMachineDeps (m := PureM)).runPure {} { «config» := cfg } ⟨decls, view⟩ {} =
      .ok ((u, st₁), ps₁))
    {lenv : GlobalDeclarations} (hx : LenvExt st₁.gdecls lenv) :
    LcnfProof.LBEnv.G0.N.AxResOK lenv := by
  have hEI₁ := declare_boolM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
    hG.sub hinj rfl hG.irr hG.phase hG.bn hax StateOKM.empty hm ⟨_, _, hd⟩
  obtain ⟨ivD, hivD⟩ := hdec
  have hED₁ := declare_decM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
    hG.sub hinj rfl hG.irr hG.phase hG.bn hax StateOKM.empty hm hivD ⟨_, _, hd⟩
  have hEB := StateLemmas.ErasesInd.ext hx hEI₁
  have hED := StateLemmas.ErasesInd.ext hx hED₁
  exact axResOK_of_parts (boolPart_of (casesEnvS_bool_of hG.prog hG.sub hbd hnpB hEB))
    (decPart_of hG.prog hG.sub hdd hED)


/-- **`erasePureD` from the traversal's specification over `StateOKMX`**: if `visitExpr` at
`travFuel` satisfies `ExprSpecN` on the main term `e` (the induction of the traversal), then
`erasePureD`'s output is untyped, its main term erases `e` (`ErasesMR`) with erased dependencies,
and its λ□ environment is closed and satisfies `AxResOK`: the conjuncts of `TravMRStatement` but
`MachineLenv` and `EntriesMR`. Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`) with
`erase_global_erases_deps` (`MR E/ErasureFunctionProperties.v:172`). -/
theorem erasePureD_of_exprSpecN (hG : CoreEnvM E B P decls view cfg) (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hm : cfg.nat = .machine)
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hdec : ∃ iv, findDecl decls ``Decidable = some (.inductInfo iv))
    (hdd : DecDeclM (evalEnvOf view cfg decls))
    {lps : List Name} {e : Lean.Expr} {t : Metalean.Expr ζ lps.length 0}
    (hspec : ExprSpecN E B view cfg decls travFuel e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    {p : Program} {inl : List Kername} (hrun : erasePureD view cfg decls e = .ok (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv ∧
      LcnfProof.LBEnv.G0.N.AxResOK lenv := by
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hd, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hctx : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.length 0 0) List.nil cfg
      { «config» := cfg } ps₁ :=
    ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, fun _ _ h => (nomatch h), rfl⟩
  have hok₁ := (declare_okX (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
      hG.sub hinj rfl hG.irr hG.phase hG.bn hax StateOKMX.empty ⟨_, _, hd⟩).1
  obtain ⟨her, hdeps, hok', hx, -⟩ := hspec he hty hctx hok₁ hvis
  exact ⟨st'.gdecls, r, rfl, her, hdeps, hok'.closed,
    axResOK_of_declareN hG hinj hax hm hbd hnpB hdec hdd hd hx⟩

end


section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}

/-- **A stored body has erased dependencies** in a state with `StateOKMX`.
Counterpart: MetaRocq's `erase_global_erases_deps`
(`MR E/ErasureFunctionProperties.v:172`). -/
theorem StateOKMX.body_deps {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {st : ErasureState} (hok : StateOKMX E B σ st) {kn : Kername} {cb : ConstantBody} {b : LBTerm}
    (hl : lookupConst st.gdecls kn = some cb) (hb : cb.cst_body = some b) :
    ErasesDepsMR E B σ st.gdecls b := by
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


/-- **A constant that `lookupConst` finds in a state with `StateOKMX` is related by
`ErasesDepsMR`**, when the
registered constants other than `Nat.rec` have kernames other than `Nat.rec`'s (`hkn`).
Counterpart: MetaRocq's `erase_global_erases_deps` (`MR E/ErasureFunctionProperties.v:172`). -/
theorem StateOKMX.const_deps
    {st : ErasureState} (hok : StateOKMX E B σ st) {kn : Kername} {cb : ConstantBody}
    (hl : lookupConst st.gdecls kn = some cb)
    (hkn : ∀ c, st.constants[c]? = some kn → c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec) :
    ErasesDepsMR E B σ st.gdecls (.const kn) := by
  have hf := hl
  unfold lookupConst at hf
  split at hf
  · rename_i k cb' hfind
    cases hf
    have hmem := List.mem_of_find?_eq_some hfind
    have hk : (k == kn) = true := by simpa using List.find?_some hfind
    rcases hok.entries _ hmem with ⟨c, hc⟩ | ⟨T, r, hT, hname⟩
    · obtain ⟨hkc, ci, cb'', hf', -, hl', hd, hdeps⟩ := hok.registered c _ hc
      have hk' := StateLemmas.kername_eq_of_beq hk
      subst hk'
      have hkn' := hkn c hc
      simp only at hkc
      rw [hkc] at hl' ⊢
      rcases hd with ⟨hne, hd⟩ | ⟨rfl, hd⟩
      · exact .const hf' hl' hd hdeps (hkn' hne)
      · exact hd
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

/-- **The lookup form from `StateOKMX`** (`EntriesLMR` of the state's λ□ environment), under the
kername premise of `StateOKMX.const_deps`. Counterpart: none. -/
theorem entriesLMR_of_stateOKMX {st : ErasureState} (hok : StateOKMX E B σ st)
    (hkn : ∀ c kn, st.constants[c]? = some kn → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec) :
    EntriesLMR E B σ st.gdecls :=
  fun kn _ _ hl _ => StateOKMX.const_deps hok hl (fun c hc => hkn c kn hc)

end

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **`erasePureD` from the traversal's specification over `StateOKMX`, with `MachineLenv`**:
`erasePureD_of_exprSpecN` with the λ□ part of the environment hypotheses (`MachineLenv`), under
`extern := .preferAxiom`: the operations' axioms, `Bool`'s block (`CasesEnvS`), the results'
dependencies (`ResDeps`) and `RGoodS`, from the declared state and the run's extension of its λ□
environment. With `EntriesMR`, these are the conjuncts of `TravMRStatement`. Counterpart:
`erases_erase` (`MR E/ErasureFunction.v:1228`) with `erase_global_erases_deps`
(`MR E/ErasureFunctionProperties.v:172`). -/
theorem erasePureD_of_exprSpecN_lenv (hG : CoreEnvM E B P decls view cfg)
    (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hirr : cfg.remove_irrel_constr_args = false)
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hdec : ∃ iv, findDecl decls ``Decidable = some (.inductInfo iv))
    (hdd : DecDeclM (evalEnvOf view cfg decls))
    {lps : List Name} {e : Lean.Expr} {t : Metalean.Expr ζ lps.length 0}
    (hspec : ExprSpecN E B view cfg decls travFuel e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    {p : Program} {inl : List Kername} (hrun : erasePureD view cfg decls e = .ok (p, inl)) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv ∧
      MachineLenv E B (evalEnvOf view cfg decls) lenv ∧ LcnfProof.LBEnv.G0.N.AxResOK lenv := by
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hd, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hctx : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.length 0 0) List.nil cfg
      { «config» := cfg } ps₁ :=
    ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, fun _ _ h => (nomatch h), rfl⟩
  have hok₁ := (declare_okX (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
      hG.sub hinj rfl hG.irr hG.phase hG.bn hax StateOKMX.empty ⟨_, _, hd⟩).1
  obtain ⟨her, hdeps, hok', hx, -⟩ := hspec he hty hctx hok₁ hvis
  -- the operations' axioms
  have hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false := fun cn cv hc hcfg => by
    have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  have hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup := fun n iv hc =>
    (RegisterInd.ProgEnv.ind_all hG.prog (Extend.findDecl_sub hG.sub hc)).1
  obtain ⟨bs, hbs, hg⟩ := Machine.declare_run (tc := { «config» := cfg }) (pc := ⟨decls, view⟩)
    hm hpa hirr hext hnd ⟨_, _, hd⟩
  have hax4 : ∀ n ∈ natAxNames, lookupConst st'.gdecls (toKername n) = some ⟨none⟩ :=
    fun n hn => lookupConst_of_lenvExt hx (by rw [hg]; exact lookup_natAx hbs hn)
  -- `Bool` and `Decidable`
  have hEI₁ := declare_boolM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
    hG.sub hinj rfl hG.irr hG.phase hG.bn hax StateOKM.empty hm ⟨_, _, hd⟩
  obtain ⟨ivD, hivD⟩ := hdec
  have hED₁ := declare_decM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
    hG.sub hinj rfl hG.irr hG.phase hG.bn hax StateOKM.empty hm hivD ⟨_, _, hd⟩
  have hEB := StateLemmas.ErasesInd.ext hx hEI₁
  have hED := StateLemmas.ErasesInd.ext hx hED₁
  have hres : LcnfProof.LBEnv.G0.N.AxResOK st'.gdecls :=
    axResOK_of_parts (boolPart_of (casesEnvS_bool_of hG.prog hG.sub hbd hnpB hEB))
      (decPart_of hG.prog hG.sub hdd hED)
  refine ⟨st'.gdecls, r, rfl, her, hdeps, hok'.closed,
    ⟨hax4 _ (by simp [natAxNames]), hax4 _ (by simp [natAxNames]),
      ⟨rfl, hax4 _ (by simp [natAxNames]), hax4 _ (by simp [natAxNames]),
        casesEnvS_bool_of hG.prog hG.sub hbd hnpB hEB⟩,
      ⟨resDeps_res hbd hEB hdd hED, fun b hl => (StateOKMX.body_deps hok' hl rfl).toM⟩,
      Middle.SatLBInst.rgoodS_of_axResOK hres⟩, hres⟩


/-- **The conclusion of `TravMRStatement` from the traversal's specification over `StateOKMX`**:
`erasePureD_of_exprSpecN_lenv` with `EntriesMR`, from `entriesLMR_of_stateOKMX` (under the
decidable premise `hkd` that no other constant of the closure has `Nat.rec`'s kername) and
`NoShadow` of the output (A10). With `ExprSpecN` at `travFuel` on the main term (the induction
of the traversal, a premise here), this is `TravMRStatement`'s
conclusion. Counterpart: `erases_erase` (`MR E/ErasureFunction.v:1228`) with
`erase_global_erases_deps` (`MR E/ErasureFunctionProperties.v:172`). -/
theorem erasePureD_travMR_of_exprSpecN (hG : CoreEnvM E B P decls view cfg)
    (hinj : KernameInj decls)
    (hax : AxDeclOKM E B (evalEnvOf view cfg decls)) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hirr : cfg.remove_irrel_constr_args = false)
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hdec : ∃ iv, findDecl decls ``Decidable = some (.inductInfo iv))
    (hdd : DecDeclM (evalEnvOf view cfg decls))
    {lps : List Name} {e : Lean.Expr} {t : Metalean.Expr ζ lps.length 0}
    (hspec : ExprSpecN E B view cfg decls travFuel e)
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hkd : ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec →
      toKername c ≠ toKername ``Nat.rec)
    {p : Program} {inl : List Kername} (hrun : erasePureD view cfg decls e = .ok (p, inl))
    (hns : ∀ lenv tb, p = .untyped lenv tb → NoShadow lenv) :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) lenv tb ∧ LenvClosed lenv ∧
      MachineLenv E B (evalEnvOf view cfg decls) lenv ∧
      EntriesMR E B (evalEnvOf view cfg decls) lenv ∧ LcnfProof.LBEnv.G0.N.AxResOK lenv := by
  unfold erasePureD at hrun
  obtain ⟨⟨⟨r, st'⟩, ps'⟩, hvis, hret⟩ := OracleWhnf.ok_of_bind hrun
  cases hret
  unfold visitTop at hvis
  rw [TravFrame.runPure_bind] at hvis
  obtain ⟨⟨⟨u, st₁⟩, ps₁⟩, hd, hvis⟩ := OracleWhnf.ok_of_bind hvis
  have hctx : CtxOK E B lps (.nil : Metalean.Ctx ζ lps.length 0 0) List.nil cfg
      { «config» := cfg } ps₁ :=
    ⟨.nil, fun _ h => (nomatch h), fun _ => rfl, fun _ _ => rfl, fun _ _ h => (nomatch h), rfl⟩
  have hok₁ := (declare_okX (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
      hG.sub hinj rfl hG.irr hG.phase hG.bn hax StateOKMX.empty ⟨_, _, hd⟩).1
  obtain ⟨her, hdeps, hok', hx, -⟩ := hspec he hty hctx hok₁ hvis
  -- the operations' axioms
  have hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false := fun cn cv hc hcfg => by
    have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  have hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup := fun n iv hc =>
    (RegisterInd.ProgEnv.ind_all hG.prog (Extend.findDecl_sub hG.sub hc)).1
  obtain ⟨bs, hbs, hg⟩ := Machine.declare_run (tc := { «config» := cfg }) (pc := ⟨decls, view⟩)
    hm hpa hirr hext hnd ⟨_, _, hd⟩
  have hax4 : ∀ n ∈ natAxNames, lookupConst st'.gdecls (toKername n) = some ⟨none⟩ :=
    fun n hn => lookupConst_of_lenvExt hx (by rw [hg]; exact lookup_natAx hbs hn)
  -- `Bool` and `Decidable`
  have hEI₁ := declare_boolM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
    hG.sub hinj rfl hG.irr hG.phase hG.bn hax StateOKM.empty hm ⟨_, _, hd⟩
  obtain ⟨ivD, hivD⟩ := hdec
  have hED₁ := declare_decM (tc := { «config» := cfg }) (pc := ⟨decls, view⟩) hG.prog hG.wf
    hG.sub hinj rfl hG.irr hG.phase hG.bn hax StateOKM.empty hm hivD ⟨_, _, hd⟩
  have hEB := StateLemmas.ErasesInd.ext hx hEI₁
  have hED := StateLemmas.ErasesInd.ext hx hED₁
  have hres : LcnfProof.LBEnv.G0.N.AxResOK st'.gdecls :=
    axResOK_of_parts (boolPart_of (casesEnvS_bool_of hG.prog hG.sub hbd hnpB hEB))
      (decPart_of hG.prog hG.sub hdd hED)
  have hent : EntriesMR E B (evalEnvOf view cfg decls) st'.gdecls :=
    entriesMR_of (entriesLMR_of_stateOKMX hok' fun c kn hc hne => by
      obtain ⟨-, ci, -, hci, -⟩ := hok'.registered c kn hc
      exact hkd c ci hci hne) (hns _ _ rfl)
  refine ⟨st'.gdecls, r, rfl, her, hdeps, hok'.closed,
    ⟨hax4 _ (by simp [natAxNames]), hax4 _ (by simp [natAxNames]),
      ⟨rfl, hax4 _ (by simp [natAxNames]), hax4 _ (by simp [natAxNames]),
        casesEnvS_bool_of hG.prog hG.sub hbd hnpB hEB⟩,
      ⟨resDeps_res hbd hEB hdd hED, fun b hl => (StateOKMX.body_deps hok' hl rfl).toM⟩,
      Middle.SatLBInst.rgoodS_of_axResOK hres⟩, hent, hres⟩

end

end EraseProof.Machine.Iface4
