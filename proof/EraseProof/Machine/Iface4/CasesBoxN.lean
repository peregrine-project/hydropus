import EraseProof.Machine.Iface4.CasesN
import EraseProof.Machine.Iface4.AppN
import EraseProof.Machine.Trav.M.CasesBox
import EraseProof.Machine.Iface8.DepA

/-!
# The branch of `visitCases` that returns `□`

If the `casesOn` of an inductive type has no universe parameter beyond those of the type, it eliminates
only into `Prop`, so an application of it is a proof.

`casesSatN_box`: on a saturated, typed spine of such a `casesOn`, from a state with the invariant
`StateOKMX`, a successful run of `visitCases` returns `□`, which is an erasure of the spine, and keeps
the invariant.

Counterpart: the proof case of MetaRocq's `erases_tCase` (`MR E/Extract.v:111`), by MetaRocq's
`erases_box` (`MR E/Extract.v:131`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRedS)

namespace EraseProof.Machine.Iface4

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps StateLemmas
  TravFrame StepsCases

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop} {lps : List Name}

/-- **The `□` branch of `visitCases` over `StateOKMX`**, at a `casesOn` with as many
universe parameters as its inductive type. Counterpart: the proof case of MetaRocq's `erases_tCase`
(`MR E/Extract.v:111`), by MetaRocq's `erases_box` (`MR E/Extract.v:131`). -/
theorem casesSatN_box (hG : CoreEnvM E B P decls view cfg) {j : Nat} {c : Name} {ci : CasesInfo}
    (hci : casesInfo? decls c = some ci) {cd : DefinitionVal} {iv : InductiveVal}
    (hd : findDecl decls c = some (.defnInfo cd))
    (hiv : findDecl decls ci.indName = some (.inductInfo iv))
    (hlp : cd.levelParams.length = iv.levelParams.length) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {us : List Level} {as : List Lean.Expr} {t : Metalean.Expr ζ lps.length n} {st : ErasureState}
    {tc : TravCtx} {ps : PureState} {r : LBTerm} {st' : ErasureState} {ps' : PureState}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hsat : ci.arity ≤ as.length)
    (hrun : (visitCases (m := PureM) j ci as.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  obtain ⟨iv', cd', hiv', hd', hdn, hcs, har, hdp⟩ := casesInfo?_eval (view := view) (cfg := cfg) hci
  rw [hiv] at hiv'; cases hiv'
  rw [hd] at hd'; cases hd'
  obtain ⟨T, hT⟩ := ht
  have hbox : ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray)
      .box :=
    .box ⟨t, he, isErasable_cases_box hG.prog hG.wf hG.sub hctx.wf hcs hd hlp (by omega) he hT⟩
  cases j with
  | zero => rw [visitCases] at hrun; cases hrun
  | succ j =>
  have hdisc : as.toArray[ci.discrPos]? = some (as[casesMajor iv]'(by
      simp only [casesArity] at har; omega)) := by
    rw [hdp]; simp
  rw [visitCases, TravFrame.runPure_bind, StepsCases.getOrFail_run hdisc, Steps.ok_bind'] at hrun
  dsimp only at hrun
  rw [TravFrame.runPure_bind, StepsCases.getConst_run (pc := ⟨decls, view⟩) (show findConst decls _ = _ from hiv), Steps.ok_bind'] at hrun
  dsimp only at hrun
  rw [TravFrame.runPure_bind, hdn, StepsCases.getConst_run (pc := ⟨decls, view⟩) (show findConst decls _ = _ from hd), Steps.ok_bind'] at hrun
  dsimp only at hrun
  simp only [show (cd.levelParams.length == iv.levelParams.length) = true by simpa using hlp,
    ↓reduceIte] at hrun
  cases hrun
  exact ⟨hbox, .box, hok, LenvExt.refl, Nat.le_refl _⟩

/-- **The reduced branch of `visitCases` over `StateOKMX`** (`casesSatM_reducedI` at
the corrected relation, without the scope): a one-constructor `casesOn` whose discriminant's level
is not never-zero erases to the alternative applied to `□` per field and to the erasures of the
extra arguments (`ErasesMR.casesReduced`). Counterpart: `eval_iota_sing` (`MR E/EWcbvEval.v:162`)
at erasure time. -/
theorem casesSatN_reduced (hG : CoreEnvM E B P decls view cfg)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {j : Nat}
    (ih : ∀ m ≤ j, ∀ e, Q e → ExprSpecN E B view cfg decls m e) {c : Name} {ci : CasesInfo}
    (hci : casesInfo? decls c = some ci) {cd : DefinitionVal} {iv : InductiveVal}
    (hd : findDecl decls c = some (.defnInfo cd))
    (hiv : findDecl decls ci.indName = some (.inductInfo iv))
    (hlp : cd.levelParams.length ≠ iv.levelParams.length) (h1 : iv.ctors.length = 1) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {us : List Level} {as : List Lean.Expr} {t : Metalean.Expr ζ lps.length n} {st : ErasureState}
    {tc : TravCtx} {ps : PureState} {r : LBTerm} {st' : ErasureState} {ps' : PureState}
    {u : Level} (hu : ∀ m, as[casesMajor iv]? = some m →
      Pure.typeLevel ⟨decls⟩ oracleFuel tc.locals m = .ok u) (hz : u.isNeverZero = false)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps)
    (hq : Q (mkAppN (.const c us) as.toArray))
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hsat : ci.arity ≤ as.length)
    (hrun : (visitCases (m := PureM) j ci as.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  obtain ⟨iv', cd', hiv', hd', hdn, hcs, har, hdp⟩ := casesInfo?_eval (view := view) (cfg := cfg) hci
  rw [hiv] at hiv'; cases hiv'
  rw [hd] at hd'; cases hd'
  obtain ⟨cn, hcn⟩ : ∃ cn, iv.ctors = [cn] := by
    match h : iv.ctors, h1 with
    | [cn], _ => exact ⟨cn, rfl⟩
  obtain ⟨alts, halts, hanp, hrange⟩ := casesInfo?_alts hci hiv
  rw [hcn] at halts
  obtain ⟨cv, hcv, rfl⟩ : ∃ cv, findConst decls cn = some (.ctorInfo cv) ∧
      alts = [.ctor cn cv.numFields] := by
    unfold ctorAlts at halts
    split at halts
    · rename_i cv _ hcv hrest
      simp only [ctorAlts] at hrest
      cases hrest
      cases halts
      exact ⟨cv, hcv, rfl⟩
    · cases halts
  have har2 : ci.arity = casesMajor iv + 1 + 1 := by rw [har, casesArity, hcn]; rfl
  have hmlt : casesMajor iv + 1 < as.length := by omega
  have hdisc : as.toArray[ci.discrPos]? = some (as[casesMajor iv]'(by omega)) := by
    rw [hdp]; simp
  cases j with
  | zero => rw [visitCases] at hrun; cases hrun
  | succ j =>
  rw [visitCases, TravFrame.runPure_bind, StepsCases.getOrFail_run hdisc, Steps.ok_bind'] at hrun
  dsimp only at hrun
  rw [TravFrame.runPure_bind, StepsCases.getConst_run (pc := ⟨decls, view⟩) (show findConst decls _ = _ from hiv),
    Steps.ok_bind'] at hrun
  dsimp only at hrun
  rw [TravFrame.runPure_bind, hdn, StepsCases.getConst_run (pc := ⟨decls, view⟩) (show findConst decls _ = _ from hd),
    Steps.ok_bind'] at hrun
  dsimp only at hrun
  simp only [show (cd.levelParams.length == iv.levelParams.length) = false by simpa using hlp,
    Bool.false_eq_true, ↓reduceIte] at hrun
  rw [TravFrame.runPure_read_bind, TravFrame.runPure_read_bind, TravFrame.runPure_bind,
    TravFrame.runPure_liftM, TravFrame.typeLevel_run, hu _ (List.getElem?_eq_getElem _)] at hrun
  dsimp only [Except.map] at hrun
  rw [Steps.ok_bind', Steps.ok_bind'] at hrun
  dsimp only at hrun
  rw [hz, hanp, hrange, TravFrame.runPure_bind, TravFrame.range'_rco,
    Nat.toList_rco_eq_singleton (by rw [← har, har2])] at hrun
  have halt : as.toArray[casesMajor iv + 1]? = some (as[casesMajor iv + 1]'hmlt) := by simp
  simp only [List.forIn_cons, List.forIn_nil,
    show Std.Stream.next? (Std.toStream #[CasesAltInfo.ctor cn cv.numFields].toList) =
      some (CasesAltInfo.ctor cn cv.numFields, []) from rfl, TravFrame.runPure_bind, StepsCases.getOrFail_run halt, Steps.ok_bind', runPure_pure,
    Bool.not_false, Bool.true_and] at hrun
  have hcv' : findConst decls cn = some (.ctorInfo cv) := hcv
  have hnoidx : (substFields iv.type iv.numParams cv.type).all Option.isNone = true :=
    hG.idx c ci iv hci hiv cn (by rw [hcn]; exact List.mem_singleton_self _) cv hcv
  have hnc : iv.numCtors = 1 := by rw [InductiveVal.numCtors, hcn]; rfl
  simp only [hcn, List.forIn_cons, List.forIn_nil, ↓reduceIte, hnc, beq_self_eq_true,
    List.getElem?_cons_zero, Erasure.AssocMap.getElem?_empty] at hrun
  have hrun' : ((do
        let alt_nt ← visitExpr (m := PureM) j (as[casesMajor iv + 1]'hmlt)
        let branch ← pure (List.foldl LBTerm.app alt_nt (List.replicate cv.numFields LBTerm.box))
        visitAppArgs j branch (as.toArray.extract ci.arity as.toArray.size)) :
        EraseT PureM LBTerm).runPure st tc ⟨decls, view⟩ ps = .ok ((r, st'), ps') := by
    by_cases hni : iv.numIndices > 0
    · rw [ite_eq_left_of_eq_true _ _ (by simpa using hni), TravFrame.runPure_bind, TravFrame.runPure_bind,
        TravFrame.runPure_bind, StepsCases.getConst_run (pc := ⟨decls, view⟩) hcv', Steps.ok_bind'] at hrun
      dsimp only at hrun
      simp only [hnoidx, ↓reduceIte, runPure_pure, Steps.ok_bind'] at hrun
      rw [TravFrame.runPure_bind, StepsCases.getOrFail_run rfl, Steps.ok_bind'] at hrun
      dsimp only at hrun
      simpa only [Erasure.AssocMap.getElem?_insert_self, Erasure.AssocMap.getElem?_empty] using hrun
    · rw [ite_eq_right_of_eq_false _ _ (by simpa using hni), TravFrame.runPure_bind, StepsCases.getOrFail_run rfl,
        Steps.ok_bind'] at hrun
      dsimp only at hrun
      simpa only [Erasure.AssocMap.getElem?_insert_self] using hrun
  clear hrun
  obtain ⟨T, hT⟩ := ht
  -- the arguments
  have hsp := mkAppN_toArray (.const c us) as
  have hQ : ∀ {Q : Lean.Expr → Prop}, (∀ f a, Q (.app f a) → Q f ∧ Q a) →
      Q (mkAppN (.const c us) as.toArray) → ∀ a ∈ as, Q a := fun hQ' h =>
    (foldl_pred hQ' (by rw [← hsp]; exact h)).2
  have hqA := hQ (Q := Q) hQapp hq
  have htyA := (spine_typed (casesOn_notSpecial (σ := evalEnvOf view cfg decls) hG.prog hG.sub hd)
    he ⟨T, hT⟩).2
  have hargs : ∀ a ∈ as, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A :=
    fun a ha => ⟨hqA a ha, htyA a ha⟩
  -- the alternative
  have haltm : as[casesMajor iv + 1]'hmlt ∈ as := List.getElem_mem _
  rw [TravFrame.runPure_bind] at hrun'
  obtain ⟨⟨⟨alt', st₁⟩, ps₁⟩, halt_run, hrun'⟩ := OracleWhnf.ok_of_bind hrun'
  rw [TravFrame.runPure_bind, runPure_pure, Steps.ok_bind'] at hrun'
  dsimp only at hrun'
  obtain ⟨hqa, a', hta, A, hA⟩ := hargs _ haltm
  obtain ⟨hera, hdepsa, hoka, hxa, hna⟩ := ih j (by omega) _ hqa hta ⟨A, hA⟩ hctx hok halt_run
  cases j with
  | zero => rw [visitAppArgs] at hrun'; cases hrun'
  | succ j =>
  have hslice : as.toArray.extract ci.arity as.toArray.size = (as.drop ci.arity).toArray := by
    rw [TravFrame.extract_eq_slice, ← Subarray.toArray_eq_sliceToArray]
    apply Array.ext'
    simp [Subarray.toList_eq]
    rw [List.take_of_length_le (by simp)]
    rcases le_total ci.arity as.length with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h, List.drop_of_length_le h, List.drop_of_length_le (le_refl _)]
  rw [hslice] at hrun'
  rw [visitAppArgs, ← Array.foldlM_toList, List.toList_toArray] at hrun'
  obtain ⟨extra', hF, rfl, hdeps, hokr, hxr, hnr⟩ := visitAppArgs_loopNN (as.drop ci.arity)
    (fun a ha => ih j (by omega) a (hargs a (List.mem_of_mem_drop ha)).1 (lps := lps) (Γ := Γ)
      (Δ := Δ) (tc := tc))
    (fun a ha => (hargs a (List.mem_of_mem_drop ha)).2) (hctx.mono hna) hoka
    (by
      rw [foldl_app_mkApps]
      exact depsMR_mkApps_of hdepsa fun b hb => by
        rw [(List.mem_replicate.1 hb).2]; exact .box)
    hrun'
  refine ⟨?_, hdeps, hokr, LenvExt.trans hxa hxr, Nat.le_trans hna hnr⟩
  -- the reduced form
  obtain ⟨hnz, hfe⟩ :=
    fieldsErasable_reducedA hG.prog hG.wf hG.sub hG.deps hG.idx hctx.wf hci hcs hd hlp
      (by omega) he hT (fun m m'' hm hmt hmty => Pure.typeLevel_sound hG.prog hG.wf hG.sub hctx.wf
        hctx.locals hctx.nobv hmt hmty (hu m hm)) hz
  have hfe : FieldsErasable E B iv.name :=
    fieldsErasable_of_ctors hG.prog hG.sub (findDecl_eq_some hiv).1
      ((hG.deps _ (findDecl_eq_some hiv).1).2.2.1 _ rfl) (hG.phase _ (findDecl_eq_some hiv).1)
      (by rw [hcn]; rfl) hfe
  obtain ⟨ι, η, s, hBT, hnp₁, -, hlenI⟩ :=
    hG.prog.lookup_ind (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hiv)
  obtain ⟨cv₂, hcn₂, hcv₂, -, hnp₂, -, -⟩ := SimInd.ind_ctor hG.prog hBT
    (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hiv) ⟨0, by omega⟩
  rw [hcn] at hcn₂
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hcn₂
  rw [← hcn₂, SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hcv'] at hcv₂
  cases hcv₂
  have hlenF := hF.length_eq
  have has : as = as.take (casesMajor iv) ++ [as[casesMajor iv]'(by omega)] ++
      [as[casesMajor iv + 1]'hmlt] ++ as.drop ci.arity := by
    rw [har2, List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append,
      ← List.drop_eq_getElem_cons hmlt, ← List.drop_eq_getElem_cons, List.take_append_drop]
  have key := ErasesMR.casesReduced (σ := evalEnvOf view cfg decls) (us := us) (lps := lps) (Γ := Γ)
    (Δ := Δ) (pre := as.take (casesMajor iv)) (maj := as[casesMajor iv]'(by omega))
    (extra := as.drop ci.arity) hcs hfe hcn hcv' (by rw [hnp₂, ← hnp₁, ← substFields_eq hnz]; exact hnoidx)
    (by simp; omega) hera hlenF (fun i a a' h₁ h₂ => EraseProof.forall₂_getElem? hF i a a' h₁ h₂)
  rw [← has] at key
  rw [foldl_app_mkApps, mkApps_append]
  exact key

end

end EraseProof.Machine.Iface4
