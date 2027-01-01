import EraseProof.Machine.Iface6.CasesSatNR
import EraseProof.Machine.Iface10.CasesFv
import EraseProof.Machine.Iface4.SuccOracleL

/-!
# The `Nat.casesOn` step at a λ or free-variable successor alternative

The traversal erases `Nat.casesOn` on `n` with successor alternative `s` through the term
`s (Nat.sub n 1)`. The η-expansion of a short `Nat.casesOn` spine makes `s` a free variable, so the
step has to cover a λ and a free variable. A constant alternative is excluded: `Iface3/T9Cex.lean`
has a counterexample.

* `casesSatNR_caseNatV`: the step at a saturated `Nat.casesOn` spine whose successor alternative is
  a λ or a free variable.
* `FragCasesNV`: the conditions on the fragment, among them that shape of the successor alternative.
* `casesSatSpecNR_ofNV`, `hsat_of_ofNV`: the specification of the saturated `casesOn` spines of the
  fragment, under `FragCasesNV` and `CasesNatOracleMW` (a premise on the erasability oracle's
  answers under the locals of a well-formed context and a variable they do not bind; at a
  free-variable alternative the answer depends on the variable's type).

Counterpart: the `tCase` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`); none for
the `.machine` encoding of `Nat.casesOn`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface11

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Trav
  EraseProof.Machine.Trav.M Steps StateLemmas TravFrame StepsCases StepsCasesCase Machine

/-- **`visitExpr` on the successor branch at a λ or a free variable**: when the oracle keeps
`s a`, the run is the run on `s` followed by the run on `a` (`visitExpr_lamApp_run`,
`Iface10.visitExpr_fvarApp_run`). Counterpart: the `tApp` case of `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem visitExpr_succAlt_run {decls : List ConstantInfo} {view : EnvView} {fuel : Nat}
    {s a : Lean.Expr} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    (hs : (∃ nm A b bi, s = .lam nm A b bi) ∨ ∃ y, s = .fvar y)
    (hor : ∀ c, Pure.isErasable ⟨decls⟩ oracleFuel tc.locals (.app s a) = .ok c → c = false)
    (hrun : (visitExpr (m := PureM) fuel (.app s a)).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ∃ f s' a' st₁ ps₁, fuel = f + 3 ∧
      (visitExpr (m := PureM) (f + 1) s).runPure st tc ⟨decls, view⟩ ps = .ok ((s', st₁), ps₁) ∧
      (visitExpr (m := PureM) f a).runPure st₁ tc ⟨decls, view⟩ ps₁ = .ok ((a', st'), ps') ∧
      r = .app s' a' := by
  rcases hs with ⟨nm, A, b, bi, rfl⟩ | ⟨y, rfl⟩
  · exact visitExpr_lamApp_run hor hrun
  · exact Iface10.visitExpr_fvarApp_run hor hrun

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop} {lps : List Name}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- The arguments of a spine of the fragment are in the fragment. Counterpart: none. -/
theorem args_of_fragLAM (hF : FragLAM Q) {c : Name} {us : List Level} {as : List Lean.Expr}
    (h : Q (mkAppN (.const c us) as.toArray)) : ∀ a ∈ as, Q a :=
  (foldl_pred hF.appQ (by rw [← mkAppN_toArray (.const c us) as]; exact h)).2

/-- **The `Nat.casesOn` branch of `visitCases` with a λ or a free variable as the successor
alternative**: the run on the
successor branch `s (Nat.sub n 1)` is split by `visitExpr_succAlt_run` at both shapes, and the
induction hypothesis is applied to `s` itself. A constant alternative is excluded; see
`Iface3/T9Cex.lean`. Of the fragment only the arguments are used (`hqA`), and the oracle's answers are
asked at variables fresh for the context. Counterpart: none. -/
theorem casesSatNR_caseNatV (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    {j : Nat}
    (ih : ∀ m ≤ j, ∀ e, ExprSpecNR E B view cfg decls R Q m e) {c : Name} {ci : CasesInfo}
    (hci : casesInfo? decls c = some ci) {cd : DefinitionVal} {iv : InductiveVal}
    (hd : findDecl decls c = some (.defnInfo cd))
    (hiv : findDecl decls ci.indName = some (.inductInfo iv))
    (hlp : cd.levelParams.length ≠ iv.levelParams.length) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {us : List Level} {as : List Lean.Expr} {t : Metalean.Expr ζ lps.length n} {st : ErasureState}
    {tc : TravCtx} {ps : PureState} {r : LBTerm} {st' : ErasureState} {ps' : PureState}
    {u : Level} (hu : ∀ m, as[casesMajor iv]? = some m →
      Pure.typeLevel ⟨decls⟩ oracleFuel tc.locals m = .ok u)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps)
    (hqA : ∀ a ∈ as, Q a) (hfu : FixUs tc lps (mkAppN (.const c us) as.toArray))
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars) (hI : NatDepsReg st)
    (hinj : KernameInj decls)
    (he : TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hsat : ci.arity ≤ as.length)
    (hmach : cfg.nat = .machine) (hnat : iv.name = ``Nat)
    (hNI : iv.ctors = [``Nat.zero, ``Nat.succ] ∧ iv.numParams = 0 ∧ iv.numIndices = 0)
    (hlam : ∀ s, as[3]? = some s → (∃ nm A b bi, s = .lam nm A b bi) ∨ ∃ y, s = .fvar y)
    (hmfS : ∀ s, as[3]? = some s → FrameM.MachineFreeM cfg s)
    (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg) (hbd : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls))
    (hXb : (tc.fixvars.bind fun m => m[``Nat.beq]?) = none)
    (hXs : (tc.fixvars.bind fun m => m[``Nat.sub]?) = none)
    (hops : ∀ k ∈ [``Nat.beq, ``Nat.sub], casesInfo? decls k = none ∧ ctorArity? decls k = none ∧
      (∀ q, findConst decls k ≠ some (.quotInfo q)) ∧ (∀ rv, findConst decls k ≠ some (.recInfo rv)))
    (hO : ∀ x : FVarId, Δ.findF x = none → Pure.findLocal tc.locals x = none →
      ∀ T ∈ [mkAppN (.const ``Nat.beq List.nil) (List.toArray [.fvar x, .lit (.natVal 0)]),
        mkAppN (.const ``Nat.sub List.nil) (List.toArray [.fvar x, .lit (.natVal 1)]),
        .fvar x, .lit (.natVal 0), .lit (.natVal 1)] ++
        (as[3]?.toList.map fun s => Lean.Expr.app s
          (mkAppN (.const ``Nat.sub List.nil) (List.toArray [.fvar x, .lit (.natVal 1)]))),
      ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel
        (⟨x, `n, .const ``Nat List.nil, none⟩ :: tc.locals) T = .ok b → b = false)
    (hrun : (visitCases (m := PureM) j ci as.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  have hC3 : u.isNeverZero = true ∨ iv.ctors.length ≠ 1 := .inr (by rw [hNI.1]; decide)
  obtain ⟨iv', cd', hiv', hd', hdn, hcs, har, hdp⟩ :=
    StepsCases.casesInfo?_eval (view := view) (cfg := cfg) hci
  rw [hiv] at hiv'; cases hiv'
  rw [hd] at hd'; cases hd'
  obtain ⟨alts, halts, hanp, hrange⟩ := StepsCases.casesInfo?_alts hci hiv
  obtain ⟨hlena, haltsg⟩ := ctorAlts_get halts
  have hmlt : casesMajor iv < as.length := by
    rw [har] at hsat; simp only [casesArity] at hsat; omega
  have hdisc : as.toArray[ci.discrPos]? = some (as[casesMajor iv]'hmlt) := by
    rw [hdp]; simp
  cases j with
  | zero => rw [visitCases] at hrun; cases hrun
  | succ j =>
  rw [visitCases, TravFrame.runPure_bind, StepsCases.getOrFail_run hdisc, Steps.ok_bind'] at hrun
  dsimp only at hrun
  rw [TravFrame.runPure_bind,
    StepsCases.getConst_run (pc := ⟨decls, view⟩) (show findConst decls _ = _ from hiv),
    Steps.ok_bind'] at hrun
  dsimp only at hrun
  rw [TravFrame.runPure_bind, hdn,
    StepsCases.getConst_run (pc := ⟨decls, view⟩) (show findConst decls _ = _ from hd),
    Steps.ok_bind'] at hrun
  dsimp only at hrun
  simp only [show (cd.levelParams.length == iv.levelParams.length) = false by simpa using hlp,
    Bool.false_eq_true, ↓reduceIte] at hrun
  rw [TravFrame.runPure_read_bind, TravFrame.runPure_read_bind, TravFrame.runPure_bind,
    TravFrame.runPure_liftM, TravFrame.typeLevel_run, hu _ (List.getElem?_eq_getElem _)] at hrun
  dsimp only [Except.map] at hrun
  rw [Steps.ok_bind', Steps.ok_bind'] at hrun
  dsimp only at hrun
  rw [hanp, hrange, TravFrame.runPure_bind, TravFrame.range'_rco] at hrun
  obtain ⟨⟨⟨⟨mp, ca, s₀⟩, st₁⟩, ps₁⟩, hloop, hrun⟩ := OracleWhnf.ok_of_bind hrun
  have hLlen : (casesMajor iv + 1...casesArity iv).toList.length = alts.length := by
    rw [Nat.length_toList_rco, hlena]; simp [casesArity]
  have hI := forIn_inv (tc := tc) (pc := ⟨decls, view⟩) (L := (casesMajor iv + 1...casesArity iv).toList)
    (fun pre (b : Erasure.AssocMap Name (Nat × Lean.Expr) × Option (Nat × Lean.Expr) × List CasesAltInfo)
        st₂ ps₂ => st₂ = st ∧ ps₂ = ps ∧ b.2.1 = none ∧ b.2.2 = alts.drop pre.length ∧
      ∀ i < pre.length, ∀ cn, iv.ctors[i]? = some cn → ∃ cv a,
        findConst decls cn = some (.ctorInfo cv) ∧ as[casesMajor iv + 1 + i]? = some a ∧
        b.1[cn]? = some (cv.numFields, a)) _ ?_ _ List.nil _ st ps _ _ _ rfl
    ⟨rfl, rfl, rfl, by simp [Std.toStream], fun i hi => by simp at hi⟩ hloop
  swap
  · intro pre i rest ⟨mp, ca, s⟩ st₂ ps₂ res st₃ ps₃ hL ⟨rfl, rfl, hca, hs, hmap⟩ hb
    dsimp only at hca hs hmap hb
    have hk : pre.length < alts.length := by
      rw [← hLlen, ← hL]; simp
    have hi : i = casesMajor iv + 1 + pre.length := by
      have h1 : (casesMajor iv + 1...casesArity iv).toList[pre.length]? = some i := by
        rw [← hL]; simp
      rw [Nat.getElem?_toList_rco] at h1
      split at h1
      · cases h1; rfl
      · cases h1
    subst hi
    obtain ⟨cn, hcn⟩ : ∃ cn, iv.ctors[pre.length]? = some cn :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hlena]; exact hk)⟩
    obtain ⟨cv, hcv, hacn⟩ := haltsg _ _ hcn
    have hsa : alts[pre.length]'hk = CasesAltInfo.ctor cn cv.numFields :=
      (List.getElem?_eq_some_iff.1 hacn).2
    rw [hs, List.drop_eq_getElem_cons hk, hsa] at hb
    dsimp only [Std.Stream.next?] at hb
    have hbd : casesMajor iv + 1 + pre.length < as.length := by
      rw [har] at hsat; simp only [casesArity] at hsat; rw [hlena] at hk; omega
    have has : as.toArray[casesMajor iv + 1 + pre.length]? =
        some (as[casesMajor iv + 1 + pre.length]'hbd) := by
      simp
    rw [TravFrame.runPure_bind, StepsCases.getOrFail_run has, Steps.ok_bind'] at hb
    cases hb
    refine ⟨_, rfl, rfl, rfl, hca, by simp only [List.length_append, List.length_singleton],
      fun i' hi' cn' hcn' => ?_⟩
    simp only [List.length_append, List.length_singleton] at hi'
    rw [Erasure.AssocMap.getElem?_insert]
    rcases Nat.lt_or_ge i' pre.length with hlt' | hge
    · have hne : (cn == cn') = false := by
        rcases Bool.eq_false_or_eq_true (cn == cn') with h' | h'
        · have e := beq_iff_eq.mp h'
          subst e
          have := ctors_inj hG.prog (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hiv) hcn hcn'
          omega
        · exact h'
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hmap i' hlt' cn' hcn'
    · have : i' = pre.length := by omega
      subst this
      rw [hcn] at hcn'; cases hcn'
      exact ⟨cv, _, hcv, List.getElem?_eq_getElem hbd, by simp⟩
  obtain ⟨hst₁, hps₁, hca, -, hmap⟩ := hI
  dsimp only at hst₁ hps₁ hca hmap hrun
  rw [hst₁, hps₁, hca] at hrun
  -- no index is substituted
  have hctorc : ∀ cn ∈ iv.ctors, ∃ cv, findConst decls cn = some (.ctorInfo cv) := by
    intro cn hcn
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hcn
    obtain ⟨cv, hcv, -⟩ := haltsg _ _ hi
    exact ⟨cv, hcv⟩
  by_cases hni : (!u.isNeverZero && decide (iv.numIndices > 0)) = true
  · exact absurd hni (by simp [hNI.2.2])
  rw [ite_eq_right hni] at hrun
  dsimp only at hrun
  have hc2 : (!u.isNeverZero && iv.numCtors == 1) = false := by
    rw [InductiveVal.numCtors]
    rcases hC3 with h | h <;> simp [h]
  rw [ite_eq_right (by rw [hc2]; decide), TravFrame.runPure_bind] at hrun
  obtain ⟨⟨⟨dnt, st₂⟩, ps₂⟩, hdrun, hrun⟩ := OracleWhnf.ok_of_bind hrun
  have hall : (iv.ctors.all fun x => mp.contains x) = true := by
    rw [List.all_eq_true]
    intro cn hcn
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hcn
    obtain ⟨cv, a, -, -, hma⟩ := hmap i (by rw [hLlen, hlena]; exact (List.getElem?_eq_some_iff.1 hi).1) cn hi
    simp [hma]
  rw [ite_eq_left hall, TravFrame.runPure_bind] at hrun
  obtain ⟨⟨⟨ret, st₃⟩, ps₃⟩, hcrun, hrun⟩ := OracleWhnf.ok_of_bind hrun
  dsimp only at hcrun hrun
  cases j with
  | zero => rw [visitExpr] at hdrun; cases hdrun
  | succ f =>
  obtain ⟨T, hT⟩ := ht
  -- the arguments
  have hsp := mkAppN_toArray (.const c us) as
  have hQ : ∀ {Q : Lean.Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) →
      Q (mkAppN (.const c us) as.toArray) → Q (.const c us) ∧ ∀ a ∈ as, Q a := fun hQ' h =>
    foldl_pred hQ' (by rw [← hsp]; exact h)
  have hfA := hQ (Q := FixUs tc lps) (fun _ _ h => FixUs.app h) hfu
  have htyA := (spine_typed (StepsCases.casesOn_notSpecial (σ := evalEnvOf view cfg decls)
    hG.prog hG.sub hd) he ⟨T, hT⟩).2
  have hargs : ∀ a ∈ as, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A :=
    fun a ha => ⟨hqA a ha, htyA a ha⟩
  -- the discriminant
  obtain ⟨hqa, a', hta, A, hA⟩ := hargs _ (List.getElem_mem hmlt)
  obtain ⟨herd, hdepd, hokd, hxd, hnd⟩ := ih (f + 1) (by omega) _ hqa
    (hfA.2 _ (List.getElem_mem hmlt)) hta ⟨A, hA⟩ hctx hok hR hdrun
  obtain ⟨hctors, hnp, hnidx⟩ := hNI
  have hname : iv.name = ci.indName := (findDecl_eq_some hiv).2
  have hm' : tc.config.nat = .machine := by rw [hctx.config]; exact hmach
  have hmaj : casesMajor iv = 1 := by simp [casesMajor, hnp, hnidx]
  obtain ⟨cv0, z, hcv0, hza, hzm⟩ := hmap 0 (by rw [hLlen, hlena, hctors]; decide) ``Nat.zero
    (by rw [hctors]; rfl)
  obtain ⟨cv1, s, hcv1, hsa, hsm⟩ := hmap 1 (by rw [hLlen, hlena, hctors]; decide) ``Nat.succ
    (by rw [hctors]; rfl)
  rw [hmaj] at hza hsa
  obtain ⟨z', st₁, ps₁, bool, bid, masks, st₂', g', st₃', ps₃', c', hzr, hfcB, hregB, hgr', hcr',
    rfl⟩ := visitCasesOn_nat_run hm' hnat hzm hsm hcrun
  have hza' : as[2]? = some z := hza
  have hsa' : as[3]? = some s := hsa
  -- the zero alternative
  obtain ⟨hqz, z₀, htz, Z, hZ⟩ := hargs z (List.mem_of_getElem? hza')
  obtain ⟨herz, hdepz, hokz, hxz, hnz⟩ := ih f (by omega) z hqz
    (hfA.2 z (List.mem_of_getElem? hza')) htz ⟨Z, hZ⟩ (hctx.mono hnd) hokd
    (hRk _ _ _ hok hokd hxd hR) hzr
  -- `Bool`
  obtain ⟨bv, hbv⟩ : ∃ bv, findDecl decls ``Bool = some (.inductInfo bv) := by
    have h := hbd.1
    unfold IndIdOf at h
    split at h
    · rename_i bv h'; exact ⟨bv, h'⟩
    · cases h
  have hbool : bool = .inductInfo bv := by
    rw [show findConst ({ decls := decls, view := view } : PureCtx).decls ``Bool = findDecl decls ``Bool
      from rfl, hbv] at hfcB
    cases hfcB; rfl
  subst hbool
  have hbvn : bv.name = ``Bool := (findDecl_eq_some hbv).2
  have hirr' : tc.config.remove_irrel_constr_args = false := by
    rw [hctx.config]; exact hG.irr bv ⟨_, (findDecl_eq_some hbv).1, rfl⟩
  have hph' : ∀ ci ∈ (evalEnvOf view cfg decls).decls,
      PhaseIDecl (⟨decls, view⟩ : PureCtx).view tc.config (evalEnvOf view cfg decls).decls ci := by
    rw [hctx.config]; exact hG.phase
  have hivB : findDecl (evalEnvOf view cfg decls).decls bv.name = some (.inductInfo bv) := by
    rw [hbvn]; exact hbv
  obtain ⟨hokB, hextB, hcstB, hidB, -⟩ :=
    register_inductive_okX hG.prog hG.wf hG.sub hokz rfl hirr' hph' hG.bn hivB hregB
  have hmemB := register_inductive_mem hG.prog hG.sub rfl hirr' hph' hivB hregB
  have hbid : bid = boolInd := by
    rw [hbvn, hbd.1] at hidB; cases hidB; rfl
  subst hbid
  -- the successor branch `s (Nat.sub n 1)`
  have hxΔ : Δ.findF (pureFVar ps₁.next) = none := hctx.fresh _ (Nat.le_trans hnd hnz)
  have hO' := hO (pureFVar ps₁.next) hxΔ (findLocal_none_of_findF hctx.locals hxΔ)
  obtain ⟨f', s'', A', st₃a, ps₃a, rfl, hs'', hA', rfl⟩ :=
    visitExpr_succAlt_run (hlam _ hsa') (hO' _ (by simp [hsa'])) hgr'
  have hfxS : ∀ {e : Lean.Expr}, FVarsIn (fun y => (Δ.findF y).isSome) e →
      FVarsIn (· ≠ pureFVar ps₁.next) e :=
    fun h => fvarsIn_mono (fun y hy hyx => by subst hyx; simp [hxΔ] at hy) h
  have hne : ∀ y, y ≠ pureFVar ps₁.next → (pureFVar ps₁.next == y) = false := fun y hy =>
    Bool.eq_false_iff.mpr fun h => hy ((fvarId_beq_iff _ _).mp h).symm
  obtain ⟨hqs, s₀, hts, Sₜ, hSₜ⟩ := hargs _ (List.mem_of_getElem? hsa')
  have hs''' : (visitExpr (m := PureM) (f' + 1) s).runPure st₂'
      { tc with lctx := tc.lctx.mkLocalDecl (pureFVar ps₁.next) `n (.const ``Nat List.nil) .default }
      ⟨decls, view⟩ ⟨ps₁.next + 1⟩ = .ok ((s'', st₃a), ps₃a) := by
    rw [← hs'']
    refine (((FrameM.trav hD (f' + 1)).expr ⟨hfxS (TrM.fvarsIn hts), hmfS _ hsa'⟩ st₂'
      ⟨ps₁.next + 1⟩
      { tc with lctx := tc.lctx.mkLocalDecl (pureFVar ps₁.next) `n (.const ``Nat List.nil) .default }
      (⟨pureFVar ps₁.next, `n, .const ``Nat List.nil, none⟩ :: tc.locals) tc.locals hctx.config
      ?_ ?_).1).symm
    · intro y hy l hl
      simp only [Pure.findLocal, List.find?_cons, hne y hy] at hl
      obtain ⟨A, a, hA, -, -, hav⟩ := hctx.locals l (List.mem_of_find?_eq_some hl)
      exact ⟨hfxS (TrM.fvarsIn hA), fun w hw => hfxS (TrM.fvarsIn (hav w hw))⟩
    · intro y hy
      simp [Pure.findLocal, hne y hy]
  have hle : ps.next ≤ ps₁.next + 1 := by have := Nat.le_trans hnd hnz; omega
  obtain ⟨hers, hdeps, hoks, hxs, hns⟩ := ih (f' + 1) (by omega) _ hqs
    (show FixUs { tc with
        lctx := tc.lctx.mkLocalDecl (pureFVar ps₁.next) `n (.const ``Nat List.nil) .default } lps _
      from hfA.2 _ (List.mem_of_getElem? hsa')) hts ⟨Sₜ, hSₜ⟩
    ((hctx.setLctx (tc.lctx.mkLocalDecl (pureFVar ps₁.next) `n (.const ``Nat List.nil) .default)).mono
      hle) hokB (hRk _ _ _ hok hokB (LenvExt.trans hxd (LenvExt.trans hxz hextB)) hR) hs'''
  -- `Nat.sub n 1` and `Nat.beq n 0`
  have hIA : NatDepsReg st₃a := NatDepsReg.keepX hok hoks
    (LenvExt.trans hxd (LenvExt.trans hxz (LenvExt.trans hextB hxs))) hinj hI
  obtain ⟨hcsS, hcaS, hcqS, hcrS⟩ := hops ``Nat.sub (by simp)
  obtain ⟨hcsB, hcaB, hcqB, hcrB⟩ := hops ``Nat.beq (by simp)
  have hregS := hIA ``Nat.sub (by simp [natAxNames])
  have hregBq := hIA ``Nat.beq (by simp [natAxNames])
  obtain ⟨rfl, rfl, rfl⟩ := visitExpr_op2_runX (k := ``Nat.sub) (x := pureFVar ps₁.next) (j := 1)
    (tc := natLocalCtx tc (pureFVar ps₁.next))
    hoks (by decide) hm' hregS hXs hcsS hcaS
    hcqS hcrS (by decide)
    (hO' _ (List.mem_append_left _ (by simp only [List.mem_cons]; exact Or.inr (Or.inl rfl)))) (hO' _ (by simp)) (hO' _ (by simp)) hA'
  obtain ⟨rfl, rfl, rfl⟩ := visitExpr_op2_runX (k := ``Nat.beq) (x := pureFVar ps₁.next) (j := 0)
    (tc := natLocalCtx tc (pureFVar ps₁.next))
    hoks (by decide) hm' hregBq hXb hcsB hcaB
    hcqB hcrB (by decide)
    (hO' _ (List.mem_append_left _ (by simp only [List.mem_cons]; exact Or.inl rfl))) (hO' _ (by simp)) (hO' _ (by simp)) hcr'
  -- closedness and freshness of the branches
  have hzc : closedn 0 z' = true := by
    have := ErasesM.closed htz herz.toM
    rwa [countP_none hctx.nobv] at this
  have hsc' : closedn 0 s'' = true := by
    have := ErasesM.closed hts hers.toM
    rwa [countP_none hctx.nobv] at this
  have hnofix : ∀ y t, Δ.findFix y = some t → y ≠ pureFVar ps₁.next := fun y t hft hyx => by
    subst hyx
    rw [MLCtx.findF_of_findFix hft] at hxΔ
    cases hxΔ
  have hzx : hasFVar (pureFVar ps₁.next) z' = false := by
    cases h : hasFVar (pureFVar ps₁.next) z'
    · rfl
    · exact absurd rfl (ErasesM.hasFVar_of herz.toM _ hnofix (KFV.of_fvarsIn (hfxS (TrM.fvarsIn htz))) _ h)
  have hsx : hasFVar (pureFVar ps₁.next) s'' = false := by
    cases h : hasFVar (pureFVar ps₁.next) s''
    · rfl
    · exact absurd rfl (ErasesM.hasFVar_of hers.toM _ hnofix (KFV.of_fvarsIn (hfxS (TrM.fvarsIn hts))) _ h)
  -- the dependencies of the result
  have hext₃ : LenvExt st₂.gdecls st₃.gdecls :=
    LenvExt.trans hxz (LenvExt.trans hextB hxs)
  have hcB := (StateOKMX.kername hoks hregBq (fun _ => by decide)).2
  have hcS := (StateOKMX.kername hoks hregS (fun _ => by decide)).2
  have hindB : ErasesInd E B (evalEnvOf view cfg decls) st₃.gdecls ``Bool := by
    have h := (hokB.inductives bv.name _ hmemB).2.1
    rw [hbvn] at h
    exact StateLemmas.ErasesInd.ext hxs h
  have hdepsR : ErasesDepsMR E B (evalEnvOf view cfg decls) st₃.gdecls
      (.letIn (binderNameOf `n) dnt (_root_.abstract (pureFVar ps₁.next) (.case (boolInd, 0)
        (app2K ``Nat.beq (.fvar (pureFVar ps₁.next)) (primN 0))
        (List.cons (List.nil, .app s'' (app2K ``Nat.sub (.fvar (pureFVar ps₁.next)) (primN 1)))
          (List.cons (List.nil, z') List.nil))))) := by
    refine .letIn (ErasesDepsMR.ext hext₃ hdepd) (ErasesDepsMR.toBvar ?_ 0)
    refine .case hbd.1 hindB (.app (.app hcB .fvar) .prim) fun br hbr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl
    · exact .app hdeps (.app (.app hcS .fvar) .prim)
    · exact ErasesDepsMR.ext (LenvExt.trans hextB hxs) hdepz
  -- the extra arguments
  have hsl : (as.toArray.extract ci.arity as.toArray.size).toList = as.drop ci.arity := by
    simp only [Array.toList_extract, List.extract_eq_take_drop]
    simp
  rw [TravFrame.array_forIn, hsl, TravFrame.runPure_bind] at hrun
  obtain ⟨⟨⟨ret', st₄⟩, ps₄⟩, hext, hrun⟩ := OracleWhnf.ok_of_bind hrun
  cases hrun
  obtain ⟨es, hF, rfl, hDe, hokE, hxE, hnE⟩ := forIn_inv (tc := tc) (pc := ⟨decls, view⟩)
    (L := as.drop ci.arity)
    (fun pre (b : LBTerm) st₅ ps₅ => ∃ es, List.Forall₂
        (ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ) pre es ∧
      b = mkApps (.letIn (binderNameOf `n) dnt (_root_.abstract (pureFVar ps₁.next)
        (.case (boolInd, 0) (app2K ``Nat.beq (.fvar (pureFVar ps₁.next)) (primN 0))
          (List.cons (List.nil, .app s'' (app2K ``Nat.sub (.fvar (pureFVar ps₁.next)) (primN 1)))
            (List.cons (List.nil, z') List.nil))))) es ∧
      (∀ e ∈ es, ErasesDepsMR E B (evalEnvOf view cfg decls) st₅.gdecls e) ∧
      (StateOKMX E B (evalEnvOf view cfg decls) st₅ ∧ LenvExt st₃.gdecls st₅.gdecls ∧
        ps₃.next ≤ ps₅.next)) _
    (fun pre a rest b st₅ ps₅ res st₆ ps₆ hL ⟨es, hF, hb, hD, hgo, hgx', hgn⟩ hrb => by
      have ha : a ∈ as := List.mem_of_mem_drop (by rw [← hL]; simp)
      rw [TravFrame.runPure_bind] at hrb
      obtain ⟨⟨⟨x, st₇⟩, ps₇⟩, hx, hrb⟩ := OracleWhnf.ok_of_bind hrb
      cases hrb
      obtain ⟨hqa, a', hta, A, hA⟩ := hargs a ha
      obtain ⟨hex, hdx, hox, hxx, hnx⟩ := ih (f' + 3 + 1) (by omega) _ hqa (hfA.2 a ha) hta ⟨A, hA⟩
        (hctx.mono (Nat.le_trans hle (Nat.le_trans hns hgn))) hgo
        (hRk _ _ _ hok hgo (LenvExt.trans hxd (LenvExt.trans hext₃ hgx')) hR) hx
      refine ⟨_, rfl, es ++ [x], CasesWhred.forall₂_snoc hF hex, ?_, ?_, hox,
        LenvExt.trans hgx' hxx, Nat.le_trans hgn hnx⟩
      · rw [hb, ← StepsCases.mkApps_append]; rfl
      · intro e he'
        rcases List.mem_append.1 he' with he' | he'
        · exact ErasesDepsMR.ext hxx (hD e he')
        · simp only [List.mem_singleton] at he'; subst he'; exact hdx)
    _ List.nil _ st₃ ps₃ _ _ _ (by simp)
    ⟨List.nil, .nil, rfl, fun _ h => by simp at h, hoks, LenvExt.refl, Nat.le_refl _⟩ hext
  dsimp only
  refine ⟨?_, depsMR_mkApps_of (ErasesDepsMR.ext hxE hdepsR) hDe, hokE,
    LenvExt.trans hxd (LenvExt.trans hext₃ hxE),
    Nat.le_trans hle (Nat.le_trans hns hnE)⟩
  -- the spine `[mot, d, z, s] ++ extra`
  have har4 : ci.arity = 4 := by rw [har]; simp [casesArity, hmaj, hctors]
  have hlen4 : 4 ≤ as.length := har4 ▸ hsat
  have has : as = (List.cons (as[0]'(by omega)) (List.cons (as[1]'(by omega)) (List.cons z
      (List.cons s List.nil)))) ++ as.drop 4 := by
    apply List.ext_getElem?
    intro i
    rcases Nat.lt_or_ge i 4 with hi | hi
    · rw [List.getElem?_append_left (by simp; omega)]
      match i, hi with
      | 0, _ => simp [List.getElem?_eq_getElem (show 0 < as.length by omega)]
      | 1, _ => simp [List.getElem?_eq_getElem (show 1 < as.length by omega)]
      | 2, _ => simpa using hza'
      | 3, _ => simpa using hsa'
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      simp only [List.length_cons, List.length_nil]
      congr 1; omega
  have herd' : ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (as[1]'(by omega)) dnt := by
    have : as[casesMajor iv]'hmlt = as[1]'(by omega) := by simp only [hmaj]
    rw [← this]; exact herd
  have key := step_casesNatXR (σ := evalEnvOf view cfg decls) (us := us) (mot := as[0]'(by omega))
    (extra := as.drop 4) (extra' := es) hcs hnat herd' herz hers hzc hsc' hzx hsx
    (by rw [← har4]; exact hF.length_eq) (fun i a a' ha ha' => by
      rw [← har4] at ha
      obtain ⟨b, hb, hab⟩ := CasesWhred.forall₂_getElem? hF ha
      rw [ha'] at hb; cases hb; exact hab)
  rw [← has] at key
  exact key

/-- **The fragment conditions of the `casesOn` step with the successor alternative a λ or a free
variable**: without `intCtors` no spine of the fragment is headed by `Int.casesOn`, and the
successor alternative of a `Nat.casesOn` spine is a λ or a free variable (`natLamV`) and satisfies `MachineFreeM`. The closure of
the fragment under application to a variable is a separate premise of the steps (`Iface14.FvClC`).
Counterpart: none. -/
structure FragCasesNV (cfg : ErasureConfig) (Q : Lean.Expr → Prop) : Prop where
  notInt : cfg.intCtors = false →
    ∀ c us xs0, Q (mkAppN (.const c us) (List.toArray xs0)) → c ≠ ``Int.casesOn
  natLamV : ∀ us xs0, Q (mkAppN (.const ``Nat.casesOn us) (List.toArray xs0)) →
    ∀ s, xs0[3]? = some s → (∃ nm A b bi, s = .lam nm A b bi) ∨ ∃ y, s = .fvar y
  natMF : ∀ us xs0, Q (mkAppN (.const ``Nat.casesOn us) (List.toArray xs0)) →
    ∀ s, xs0[3]? = some s → FrameM.MachineFreeM cfg s

/-- `FragCasesNM` implies `FragCasesNV`. Counterpart: none. -/
theorem _root_.EraseProof.Machine.Trav.M.FragCasesNM.toV {cfg : ErasureConfig}
    {Q : Lean.Expr → Prop} (h : FragCasesNM cfg Q) : FragCasesNV cfg Q where
  notInt _ := h.notInt
  natLamV us xs0 hq s hs := .inl (h.natLam us xs0 hq s hs)
  natMF := h.natMF

/-- **The saturated `casesOn` spines under `FragCasesNV` and `CasesNatOracleMW`**: they satisfy `CasesSatSpecNR`, for a state predicate `R` that
implies `NatR` (`hRN`) and that the runs keep (`hRk`), from the restricted hypothesis at the fuels
up to `j`. Counterpart: the `tCase` case of MetaRocq's `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem casesSatSpecNR_ofNV (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRN : ∀ st fv, R st fv → NatR st fv)
    (hF : FragLAM Q)
    (hQfvapp : EraseProof.Machine.Iface14.FvClC Q)
    (hC : FragCasesNV cfg Q) (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B)
    (hinj : KernameInj decls)
    (hmach : cfg.nat = .machine) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hbd : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls))
    {j : Nat} (ih : ∀ m ≤ j, ∀ e, ExprSpecNR E B view cfg decls R Q m e) {c : Name}
    (hO : c = ``Nat.casesOn → CasesNatOracleMW E B cfg decls Q)
    {ci : CasesInfo} (hci : casesInfo? decls c = some ci) :
    CasesSatSpecNR E B view cfg decls Q R j c ci := by
  intro lps n Γ Δ us as t st tc ps r st' ps' hctx hq hfu hok hR he ht hsat hrun
  obtain ⟨hI, hXb, hXs⟩ := hRN _ _ hR
  obtain ⟨iv, cd, hiv, hd, hdn, -, har, hdp⟩ := casesInfo?_eval (view := view) (cfg := cfg) hci
  by_cases hlp : cd.levelParams.length = iv.levelParams.length
  · exact casesSatN_box hG hci hd hiv hlp hctx hok he ht hsat hrun
  have hmlt : casesMajor iv < as.length := by simp only [casesArity] at har; omega
  cases hTL : Pure.typeLevel ⟨decls⟩ oracleFuel tc.locals (as[casesMajor iv]'hmlt) with
  | error err =>
    exfalso
    have hdisc : as.toArray[ci.discrPos]? = some (as[casesMajor iv]'hmlt) := by
      rw [hdp]; simp
    cases j with
    | zero => rw [visitCases] at hrun; cases hrun
    | succ j =>
    rw [visitCases, TravFrame.runPure_bind, StepsCases.getOrFail_run hdisc, Steps.ok_bind'] at hrun
    dsimp only at hrun
    rw [TravFrame.runPure_bind,
      StepsCases.getConst_run (pc := ⟨decls, view⟩) (show findConst decls _ = _ from hiv),
      Steps.ok_bind'] at hrun
    dsimp only at hrun
    rw [TravFrame.runPure_bind, hdn,
      StepsCases.getConst_run (pc := ⟨decls, view⟩) (show findConst decls _ = _ from hd),
      Steps.ok_bind'] at hrun
    dsimp only at hrun
    simp only [show (cd.levelParams.length == iv.levelParams.length) = false by simpa using hlp,
      Bool.false_eq_true, ↓reduceIte] at hrun
    rw [TravFrame.runPure_read_bind, TravFrame.runPure_read_bind, TravFrame.runPure_bind,
      TravFrame.runPure_liftM, TravFrame.typeLevel_run, hTL] at hrun
    obtain ⟨_, h, -⟩ := OracleWhnf.ok_of_bind hrun
    cases h
  | «ok» u =>
    have hu : ∀ m, as[casesMajor iv]? = some m →
        Pure.typeLevel ⟨decls⟩ oracleFuel tc.locals m = .ok u := fun m hm => by
      rw [List.getElem?_eq_getElem hmlt] at hm
      cases hm
      exact hTL
    by_cases hred : u.isNeverZero = false ∧ iv.ctors.length = 1
    · exact casesSatNR_reduced hG hRk hF.appQ ih hci hd hiv hlp hred.2 hu hred.1 hctx hq hfu hok
        hR he ht hsat hrun
    · have hc3 : u.isNeverZero = true ∨ iv.ctors.length ≠ 1 := by
        cases hz : u.isNeverZero
        · exact .inr fun h1 => hred ⟨hz, h1⟩
        · exact .inl rfl
      obtain ⟨⟨T₀, hc₀, hT₀⟩, -⟩ := casesInfo?_spec hci
      have hname : iv.name = ci.indName := (findDecl_eq_some hiv).2
      by_cases hN : iv.name = ``Nat
      · have hcN : c = ``Nat.casesOn := by rw [hc₀, ← hT₀, ← hname, hN]
        subst hcN
        have hivN : findDecl decls ``Nat = some (.inductInfo iv) := by rw [← hN, hname]; exact hiv
        have hO := hO rfl
        exact casesSatNR_caseNatV hG hRk ih hci hd hiv hlp hu hctx (args_of_fragLAM hF hq) hfu hok hR
          hI hinj he ht hsat
          hmach hN (hNE.natInd iv hivN) (hC.natLamV us as hq) (hC.natMF us as hq) hD hbd hXb hXs
          hNE.ops (fun x _ hx T hT b hb => by
            rcases List.mem_append.1 hT with h | h
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl | rfl | rfl | rfl
              · exact hO.oracle hctx x hx us as hq _ (by simp) b hb
              · exact hO.oracle hctx x hx us as hq _ (by simp) b hb
              · exact isErasable_fvar_natCase hG hD hNv x tc.locals b hb
              · exact isErasable_lit_natCase hG hD hNv hctx _ 0 b hb
              · exact isErasable_lit_natCase hG hD hNv hctx _ 1 b hb
            · exact hO.oracle hctx x hx us as hq _ (List.mem_append_right _ h) b hb) hrun
      · refine casesSatNR_case hG hRk hF hQfvapp ih hci hd hiv hlp hu hc3 hctx hq hfu hok hR he ht
          hsat ⟨fun h => hN ?_, fun hi => hC.notInt hi c us as hq⟩ hrun
        rw [hc₀] at h
        cases h
        rw [hname]; exact hT₀

/-- **The premise `hsat` of `stepsNRRest_of`** from `casesSatSpecNR_ofNV`. Counterpart: the `tCase`
case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem hsat_of_ofNV (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hRN : ∀ st fv, R st fv → NatR st fv) (hF : FragLAM Q)
    (hQfvapp : EraseProof.Machine.Iface14.FvClC Q)
    (hC : FragCasesNV cfg Q) (hNE : NatCasesEnvM decls) (hNv : NatEnvM E B)
    {c : Name} (hO : c = ``Nat.casesOn → CasesNatOracleMW E B cfg decls Q) (hinj : KernameInj decls)
    (hmach : cfg.nat = .machine) (hD : FrameM.DeclsOK ⟨decls, view⟩ cfg)
    (hbd : Pipeline.Spec.BoolDecl (evalEnvOf view cfg decls))
    {fuel : Nat} {ci : CasesInfo} (ih : StepIHNR E B view cfg decls R Q fuel)
    (hci : casesInfo? decls c = some ci) (j : Nat) (hj : j + 2 = fuel) :
    CasesSatSpecNR E B view cfg decls Q R j c ci :=
  casesSatSpecNR_ofNV hG hRk hRN hF hQfvapp hC hNE hNv hinj hmach hD hbd
    (fun m hm => ih.expr m (by omega)) hO hci


end

end EraseProof.Machine.Iface11
