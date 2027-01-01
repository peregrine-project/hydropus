import EraseProof.Machine.Trav.M.Cases
import EraseProof.Core.StepsCasesBox
import EraseProof.Machine.Iface8.DepA

/-!
# The `□` and reduced branches of `visitCases` at `.machine`

The two branches for the specification of the traversal of expressions, after `Core/StepsCasesBox.lean`: on a saturated spine of a recognized `casesOn`, the branch
that returns `□` and the branch that erases a one-constructor `casesOn` to its alternative
applied to `□` per field (`ErasesM.casesReduced`).

Counterpart: the proof case of `erases_tCase` (`MR E/Extract.v:111`); `eval_iota_sing`
(`MR E/EWcbvEval.v:162`) at erasure time.
-/

open Lean Erasure EraseProof
open Pipeline.Spec (ErasesM ErasesDepsM)
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRedS)

namespace EraseProof.Machine.Trav.M

open Steps TravFrame StepsCases

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop} {lps : List Name}

/-- The `□` branch of `visitCases` (`LeanToLambdaBox/Erasure.lean:878`): on a saturated spine of a
recognized `casesOn` with as many universe parameters as its inductive, a successful run returns
`□` without changing the states, and `□` erases the spine (`isErasable_cases_box`). Reference: the
proof case of `erases_tCase` (`MR E/Extract.v:111`), by `erases_box` (`MR E/Extract.v:131`). -/
theorem casesSatM_box (hG : CoreEnvM E B P decls view cfg) {j : Nat} {c : Name} {ci : CasesInfo}
    (hci : casesInfo? decls c = some ci) {cd : DefinitionVal} {iv : InductiveVal}
    (hd : findDecl decls c = some (.defnInfo cd))
    (hiv : findDecl decls ci.indName = some (.inductInfo iv))
    (hlp : cd.levelParams.length = iv.levelParams.length) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {S : Name → Prop}
    {us : List Level} {as : List Lean.Expr} {t : Metalean.Expr ζ lps.length n} {st : ErasureState}
    {tc : TravCtx} {ps : PureState} {r : LBTerm} {st' : ErasureState} {ps' : PureState}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hsat : ci.arity ≤ as.length)
    (hrun : (visitCases (m := PureM) j ci as.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  obtain ⟨iv', cd', hiv', hd', hdn, hcs, har, hdp⟩ := casesInfo?_eval (view := view) (cfg := cfg) hci
  rw [hiv] at hiv'; cases hiv'
  rw [hd] at hd'; cases hd'
  obtain ⟨T, hT⟩ := ht
  have hbox : ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray)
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
  exact ⟨hbox, .box, .refl hok⟩


/-- `visitAppArgs (j + 1) tf args`, from `visitExpr` at `j`: the head applied to erasures of the
arguments, in order. -/
theorem visitAppArgsM_runI {I : ErasureState → Prop} {X : Name → Prop} {j : Nat}
    (hK : KeepI E B (evalEnvOf view cfg decls) I) (ih : ∀ e, ExprSpecMI E B view cfg decls I X Q j e)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState}
    {r tf : LBTerm} {args : List Lean.Expr}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOKX view cfg decls X S)
    (hargs : ∀ a ∈ args, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (hI : I st) (hfX : FixFree X tc)
    (hdf : ErasesDepsM E B (evalEnvOf view cfg decls) st.gdecls tf)
    (hrun : (visitAppArgs (m := PureM) (j + 1) tf args.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ∃ args', List.Forall₂ (ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ) args args' ∧
      r = mkApps tf args' ∧ ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' := by
  rw [visitAppArgs, ← Array.foldlM_toList, List.toList_toArray] at hrun
  induction args generalizing tf st ps hI with
  | nil =>
    cases hrun
    exact ⟨[], .nil, rfl, hdf, .refl hok⟩
  | cons a l ihl =>
    rw [List.foldlM_cons, TravFrame.runPure_bind] at hrun
    obtain ⟨⟨⟨x, st₁⟩, ps₁⟩, hx, hrun⟩ := OracleWhnf.ok_of_bind hrun
    rw [TravFrame.runPure_bind] at hx
    obtain ⟨⟨⟨ta, st₂⟩, ps₂⟩, ha, hx⟩ := OracleWhnf.ok_of_bind hx
    cases hx
    obtain ⟨hoa, hqa, a', hta, A, hA⟩ := hargs a (.head _)
    have ⟨hera, hdepsa, hgra⟩ := ih a hctx hsc hoa hqa hok hI hfX hta ⟨A, hA⟩ ha
    obtain ⟨args', hF, rfl, hdeps, hgr⟩ := ihl (tf := .app tf ta) (hctx.mono hgra.next)
      (fun b hb => hargs b (.tail _ hb)) hgra.inv (hK.grows hok hgra hI) (.app (ErasesDepsM.ext hgra.ext hdf) hdepsa) hrun
    exact ⟨ta :: args', .cons hera hF, rfl, hdeps, hgra.trans hgr⟩

/-- The dependencies of an application spine are those of its head and arguments. -/
theorem depsM_mkApps_of {σ : EvalEnv} {lenv : GlobalDeclarations} {as : List LBTerm} :
    ∀ {f : LBTerm}, ErasesDepsM E B σ lenv f →
      (∀ a ∈ as, ErasesDepsM E B σ lenv a) → ErasesDepsM E B σ lenv (mkApps f as) := by
  induction as with
  | nil => intro f hf _; exact hf
  | cons a l ih =>
    intro f hf has
    exact ih (.app hf (has a (.head _))) fun b hb => has b (.tail _ hb)

/-- The reduced branch of `visitCases` (`LeanToLambdaBox/Erasure.lean:900`): on a saturated spine of
a recognized `casesOn` with more universe parameters than its inductive, which has one
constructor, when the oracle's level `u` of the discriminant's type is not never-zero, a
successful run erases the alternative and applies it to `□` for each field of the constructor and
to the erasures of the extra arguments; this is `ErasesM.casesReduced`, whose premise
`FieldsErasable` holds since the recognizer's constructor has no index field, so no index is
substituted. Reference: `eval_iota_sing` (`MR E/EWcbvEval.v:162`) at erasure time. -/
theorem casesSatM_reducedI (hG : CoreEnvM E B P decls view cfg)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {j : Nat} {I : ErasureState → Prop} {X : Name → Prop}
    (hK : KeepI E B (evalEnvOf view cfg decls) I) (ih : StepIHMI E B view cfg decls I X Q j) {c : Name} {ci : CasesInfo}
    (hci : casesInfo? decls c = some ci) {cd : DefinitionVal} {iv : InductiveVal}
    (hd : findDecl decls c = some (.defnInfo cd))
    (hiv : findDecl decls ci.indName = some (.inductInfo iv))
    (hlp : cd.levelParams.length ≠ iv.levelParams.length) (h1 : iv.ctors.length = 1) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {S : Name → Prop}
    {us : List Level} {as : List Lean.Expr} {t : Metalean.Expr ζ lps.length n} {st : ErasureState}
    {tc : TravCtx} {ps : PureState} {r : LBTerm} {st' : ErasureState} {ps' : PureState}
    {u : Level} (hu : ∀ m, as[casesMajor iv]? = some m →
      Pure.typeLevel ⟨decls⟩ oracleFuel tc.locals m = .ok u) (hz : u.isNeverZero = false)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOKX view cfg decls X S)
    (hocc : ∀ d ls, OccursAt d ls (mkAppN (.const c us) as.toArray) → InScope tc lps S d ls)
    (hq : Q (mkAppN (.const c us) as.toArray))
    (hok : StateOKM E B (evalEnvOf view cfg decls) st) (hI : I st) (hfX : FixFree X tc)
    (he : TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hsat : ci.arity ≤ as.length)
    (hrun : (visitCases (m := PureM) j ci as.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' := by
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
  have hoccA := hQ (Q := fun x => ∀ d ls, OccursAt d ls x → InScope tc lps S d ls)
    (fun f a h => ⟨fun d ls hd => h d ls (.inl hd), fun d ls hd => h d ls (.inr hd)⟩) hocc
  have hqA := hQ (Q := Q) hQapp hq
  have htyA := (spine_typed (casesOn_notSpecial (σ := evalEnvOf view cfg decls) hG.prog hG.sub hd)
    he ⟨T, hT⟩).2
  have hargs : ∀ a ∈ as, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A :=
    fun a ha => ⟨hoccA a ha, hqA a ha, htyA a ha⟩
  -- the alternative
  have haltm : as[casesMajor iv + 1]'hmlt ∈ as := List.getElem_mem _
  rw [TravFrame.runPure_bind] at hrun'
  obtain ⟨⟨⟨alt', st₁⟩, ps₁⟩, halt_run, hrun'⟩ := OracleWhnf.ok_of_bind hrun'
  rw [TravFrame.runPure_bind, runPure_pure, Steps.ok_bind'] at hrun'
  dsimp only at hrun'
  obtain ⟨hoa, hqa, a', hta, A, hA⟩ := hargs _ haltm
  have ⟨hera, hdepsa, hgra⟩ := ih.expr j (by omega) _ hctx hsc hoa hqa hok hI hfX hta ⟨A, hA⟩
    halt_run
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
  obtain ⟨extra', hF, rfl, hdeps, hgr⟩ := visitAppArgsM_runI hK (ih.expr j (by omega))
    (hctx.mono hgra.next) hsc (fun a ha => hargs a (List.mem_of_mem_drop ha)) hgra.inv
    (hK.grows hok hgra hI) hfX
    (by
      rw [foldl_app_mkApps]
      exact depsM_mkApps_of hdepsa fun b hb => by
        rw [(List.mem_replicate.1 hb).2]; exact .box)
    hrun'
  refine ⟨?_, hdeps, hgra.trans hgr⟩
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
  have key := ErasesM.casesReduced (σ := evalEnvOf view cfg decls) (us := us) (lps := lps) (Γ := Γ)
    (Δ := Δ) (pre := as.take (casesMajor iv)) (maj := as[casesMajor iv]'(by omega))
    (extra := as.drop ci.arity) hcs hfe hcn hcv' (by rw [hnp₂, ← hnp₁, ← substFields_eq hnz]; exact hnoidx)
    (by simp; omega) hera hlenF (fun i a a' h₁ h₂ => EraseProof.forall₂_getElem? hF i a a' h₁ h₂)
  rw [← has] at key
  rw [foldl_app_mkApps, mkApps_append]
  exact key

/-! ### At `I := fun _ => True` -/

theorem visitAppArgsM_run {j : Nat} (ih : ∀ e, ExprSpecM E B view cfg decls Q j e)
    {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState}
    {r tf : LBTerm} {args : List Lean.Expr}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hargs : ∀ a ∈ args, (∀ d ls, OccursAt d ls a → InScope tc lps S d ls) ∧ Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (hdf : ErasesDepsM E B (evalEnvOf view cfg decls) st.gdecls tf)
    (hrun : (visitAppArgs (m := PureM) (j + 1) tf args.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ∃ args', List.Forall₂ (ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ) args args' ∧
      r = mkApps tf args' ∧ ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  visitAppArgsM_runI (I := fun _ => True) (X := fun _ => False) keepI_true (fun e => (ih e).toI) hctx (ScopeOK.toX hsc) hargs hok trivial (fixFree_false _)
    hdf hrun

theorem casesSatM_reduced (hG : CoreEnvM E B P decls view cfg)
    (hQapp : ∀ f a, Q (.app f a) → Q f ∧ Q a) {j : Nat}
    (ih : StepIHM E B view cfg decls Q j) {c : Name} {ci : CasesInfo}
    (hci : casesInfo? decls c = some ci) {cd : DefinitionVal} {iv : InductiveVal}
    (hd : findDecl decls c = some (.defnInfo cd))
    (hiv : findDecl decls ci.indName = some (.inductInfo iv))
    (hlp : cd.levelParams.length ≠ iv.levelParams.length) (h1 : iv.ctors.length = 1) {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {S : Name → Prop}
    {us : List Level} {as : List Lean.Expr} {t : Metalean.Expr ζ lps.length n} {st : ErasureState}
    {tc : TravCtx} {ps : PureState} {r : LBTerm} {st' : ErasureState} {ps' : PureState}
    {u : Level} (hu : ∀ m, as[casesMajor iv]? = some m →
      Pure.typeLevel ⟨decls⟩ oracleFuel tc.locals m = .ok u) (hz : u.isNeverZero = false)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls (mkAppN (.const c us) as.toArray) → InScope tc lps S d ls)
    (hq : Q (mkAppN (.const c us) as.toArray))
    (hok : StateOKM E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hsat : ci.arity ≤ as.length)
    (hrun : (visitCases (m := PureM) j ci as.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesM E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r ∧
      ErasesDepsM E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      GrowsM E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  casesSatM_reducedI hG hQapp keepI_true ih.toI hci hd hiv hlp h1 hu hz hctx (ScopeOK.toX hsc) hocc hq hok trivial (fixFree_false _)
    he ht hsat hrun

end

end EraseProof.Machine.Trav.M
