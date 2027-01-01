import EraseProof.Machine.Iface6.CasesRedNR
import EraseProof.Machine.Iface4.CasesAltN
import EraseProof.Machine.Iface8.DepA
import EraseProof.Machine.Iface14.FvCl

/-!
# The `case` branch of `visitCases`

From the induction hypothesis `ExprSpecNR` (`Iface6/StepsN.lean`), a run on an alternative
(`visitAltNR_spec`), a run of `visitCasesOn` (`visitCasesOnNR_spec`) and the branch of `visitCases`
that builds a λ□ `case` (`casesSatNR_case`) return erasures. The alternatives, the discriminant and
the extra arguments are arguments of the spine, so they satisfy the condition `FixUs` on the
occurrences of fix variables. Opening an alternative keeps this condition (`FixUs.lam_inst`,
`FixUs.app_fvar`). The hypothesis `hRk` says that runs keep the state predicate `R`.

Counterpart: the `tCase` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`), rule
`erases_tCase` (`MR E/Extract.v:111`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface6

open EraseProof.Machine EraseProof.Machine.Iface4 EraseProof.Machine.Trav EraseProof.Machine.Trav.M
  Steps StateLemmas TravFrame StepsCases StepsCasesCase

/-- `FixUs` of a λ passes to its body opened with a free variable. -/
theorem FixUs.lam_inst {tc : TravCtx} {lps : List Name} {z : Name} {A b : Lean.Expr}
    {bi : BinderInfo} {y : FVarId} (h : FixUs tc lps (.lam z A b bi)) :
    FixUs tc lps (b.instantiate1' (.fvar y)) :=
  fun d us x ho hx => h d us x ((occursAt_inst_fvar b 0).1 ho) hx

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {Q : Lean.Expr → Prop} {lps : List Name}
  {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}

/-- **An alternative at the restricted hypothesis**: the opened
body keeps the alternative's `FixUs` (opening changes no fix variable, `lambdaOrIntroMR_spec`).
The closure conditions are asked of a part `Qa` of the fragment that holds the alternative.
Counterpart: the branches of the `tCase` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem visitAltNR_spec (hG : CoreEnvM E B P decls view cfg) {Qa : Lean.Expr → Prop}
    (hQaQ : ∀ x, Qa x → Q x)
    (hQaLam : ∀ (z : Name) (A b : Lean.Expr) (bi : BinderInfo) (y : FVarId), Qa (.lam z A b bi) →
      Qa (b.instantiate1' (.fvar y)))
    (hQaApp : ∀ f x, Qa f → Qa (.app f (.fvar x))) {j : Nat}
    {R : ErasureState → Option (Erasure.AssocMap Name FVarId) → Prop}
    (ih : ∀ e, ExprSpecNR E B view cfg decls R Q j e)
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {k : Nat}
    {alt : Lean.Expr} {t : Metalean.Expr ζ lps.length n} {br : List BinderName × LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hq : Qa alt) (hfu : FixUs tc lps alt)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars) (he : TrM E B lps Γ Δ alt t)
    (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitAlt (m := PureM) (j + 1) k (Array.replicate k .keep) List.nil alt).runPure st tc
      ⟨decls, view⟩ ps = .ok ((br, st'), ps')) :
    ErasesAltMR E B lps (evalEnvOf view cfg decls) Γ Δ k alt br ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls br.2 ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  rw [visitAlt, runPure_read_bind, runPure_read_bind, runPure_bind, inferType_runPure] at hrun
  cases hinf : Pure.inferType ⟨decls⟩ oracleFuel tc.locals List.nil alt with
  | error err => rw [hinf] at hrun; cases hrun
  | «ok» T =>
  rw [hinf] at hrun
  dsimp only [Except.map] at hrun
  rw [ok_bind'] at hrun
  dsimp only at hrun
  obtain ⟨T', hT', htT'⟩ := Pure.inferType_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals
    hctx.nobv he ht hinf
  refine lambdaOrIntroMR_spec hG (fun br st' ps' => ErasesAltMR E B lps (evalEnvOf view cfg decls) Γ Δ
      k alt br ∧ ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls br.2 ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next)
    (fun x => Qa x ∧ FixUs tc lps x) (fun z A b bi y h => ⟨hQaLam z A b bi y h.1, FixUs.lam_inst h.2⟩)
    (fun e y h => ⟨hQaApp _ _ h.1, FixUs.app_fvar h.2⟩)
    k hctx he hT' htT' (inferType_lamMatch _ _ _ hinf) ⟨hq, hfu⟩
    (fun Γ' Δ' e' t' tc' ps₁ xs hctx' hps he' ht' hGe' hfx _ hns hlen hE' hrun' => ?_) hrun
  simp only [List.isEmpty_nil, ↓reduceIte] at hrun'
  rw [runPure_bind] at hrun'
  obtain ⟨⟨⟨r, st₁⟩, ps₂⟩, hr, hrun'⟩ := OracleWhnf.ok_of_bind hrun'
  obtain ⟨ns, hns⟩ := hns
  rw [filter_keep _ _ (by simp [hlen]), List.toList_toArray, mkAlt_run hns] at hrun'
  cases hrun'
  obtain ⟨her, hdeps, hok', hx', hn'⟩ := ih e' (hQaQ _ hGe'.1)
    (by unfold FixUs; rw [hfx]; exact hGe'.2) he' ht' hctx' hok (by rw [hfx]; exact hR) hr
  have hcl : closedn 0 r = true := by
    have := ErasesM.closed he' her.toM
    rwa [countP_none hctx'.nobv] at this
  exact ⟨hE' r hcl her ns hns, ErasesDepsMR.altBody hdeps xs, hok', hx',
    Nat.le_trans hps hn'⟩

/-- **`visitCasesOn` at the restricted hypothesis**: each
alternative from the state after `register_inductive` and the earlier alternatives, which `hRk`
keeps. Counterpart: the `tCase` case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem visitCasesOnNR_spec (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    {Qa : Lean.Expr → Prop} (hQaQ : ∀ x, Qa x → Q x)
    (hQaLam : ∀ (z : Name) (A b : Lean.Expr) (bi : BinderInfo) (y : FVarId), Qa (.lam z A b bi) →
      Qa (b.instantiate1' (.fvar y)))
    (hQaApp : ∀ f x, Qa f → Qa (.app f (.fvar x))) {f : Nat}
    (ih : ∀ j < f, ∀ e, ExprSpecNR E B view cfg decls R Q j e) {iv : InductiveVal}
    (hiv : findDecl decls iv.name = some (.inductInfo iv))
    (hnm : cfg.nat = .machine →
      iv.name ≠ ``Nat ∧ (cfg.intCtors = false → iv.name ≠ ``Int))
    {m : Erasure.AssocMap Name (Nat × Lean.Expr)} {alts : List Lean.Expr}
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {d r : LBTerm}
    (hm : ∀ (i : Nat) cn, iv.ctors[i]? = some cn → ∃ cv alt,
      findDecl decls cn = some (.ctorInfo cv) ∧ alts[i]? = some alt ∧
      m[cn]? = some (cv.numFields, alt))
    (halts : ∀ alt ∈ alts, Qa alt ∧ ∃ a', TrM E B lps Γ Δ alt a' ∧ ∃ A, E[Γ] ⊢ a' : A)
    (hfalts : ∀ alt ∈ alts, FixUs tc lps alt)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps)
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars)
    (hdd : ErasesDepsMR E B (evalEnvOf view cfg decls) st.gdecls d)
    (hrun : (visitCasesOn (m := PureM) (f + 1) iv m ∅ none d).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ∃ iid brs, IndIdOf (evalEnvOf view cfg decls) iv.name = some iid ∧
      r = .case (iid, iv.numParams) d brs ∧ brs.length = iv.ctors.length ∧
      (∀ (i : Nat) cn alt br k, iv.ctors[i]? = some cn → alts[i]? = some alt → brs[i]? = some br →
        ctorFields (evalEnvOf view cfg decls) cn = some k →
        ErasesAltMR E B lps (evalEnvOf view cfg decls) Γ Δ k alt br) ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
  rw [visitCasesOn, runPure_bind, StepsCases.runPure_pure, ok_bind'] at hrun
  dsimp only at hrun
  rw [runPure_read_bind] at hrun
  split at hrun
  · rename_i h1 h2
    exact ((hnm (by rw [← hctx.config]; exact h2)).1 h1).elim
  on_goal 1 =>
    rename_i h1 h2
    have hic : tc.config.intCtors = true := by
      rw [hctx.config, ← Bool.not_eq_false]
      exact fun h => (hnm (by rw [← hctx.config]; exact h2)).2 h h1
    rw [runPure_read_bind, ite_eq_left hic] at hrun
  all_goals
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨⟨indid, argmasks⟩, st₂⟩, ps₂⟩, hreg, hrun₂⟩ := OracleWhnf.ok_of_bind hrun
  clear hrun
  have hirr : tc.config.remove_irrel_constr_args = false := by
    rw [hctx.config]; exact hG.irr iv ⟨_, (findDecl_eq_some hiv).1, rfl⟩
  have hph : ∀ ci ∈ (evalEnvOf view cfg decls).decls,
      PhaseIDecl view tc.config (evalEnvOf view cfg decls).decls ci := by
    rw [hctx.config]; exact hG.phase
  obtain ⟨hok₂, hext₂, hcst₂, hid, hkm⟩ := register_inductive_okX (σ := evalEnvOf view cfg decls)
    hG.prog hG.wf hG.sub hok rfl hirr hph hG.bn hiv hreg
  have hmem₂ := register_inductive_mem (σ := evalEnvOf view cfg decls) hG.prog hG.sub rfl hirr hph
    hiv hreg
  have hps₂ : ps₂ = ps := KeepsPS.register_inductive iv _ _ _ _ _ _ hreg
  subst hps₂
  dsimp only at hrun₂
  rw [runPure_bind] at hrun₂
  obtain ⟨⟨⟨⟨brs, s'⟩, st₃⟩, ps₃⟩, hloop, hrun₃⟩ := OracleWhnf.ok_of_bind hrun₂
  cases hrun₃
  have hlenm := hkm.1
  have hI := forIn_inv (tc := tc) (pc := ⟨decls, view⟩) (L := iv.ctors)
    (fun pre (b : Array (List BinderName × LBTerm) × List ConstructorArgMask) st₁ ps₁ =>
      b.2 = argmasks.drop pre.length ∧ b.1.toList.length = pre.length ∧
      (∀ (i : Nat) cn alt br k, iv.ctors[i]? = some cn → alts[i]? = some alt →
        b.1.toList[i]? = some br → ctorFields (evalEnvOf view cfg decls) cn = some k →
        ErasesAltMR E B lps (evalEnvOf view cfg decls) Γ Δ k alt br) ∧
      (∀ br ∈ b.1.toList, ErasesDepsMR E B (evalEnvOf view cfg decls) st₁.gdecls br.2) ∧
      (StateOKMX E B (evalEnvOf view cfg decls) st₁ ∧ LenvExt st₂.gdecls st₁.gdecls ∧
        ps₂.next ≤ ps₁.next)) _ ?_ iv.ctors List.nil (#[], argmasks)
    st₂ ps₂ _ _ _ rfl ⟨rfl, rfl, fun i _ _ br _ _ _ h => by simp at h, fun _ h => by simp at h,
      hok₂, LenvExt.refl, Nat.le_refl _⟩ hloop
  · obtain ⟨-, hlen, hE, hD, hokg, hxg, hng⟩ := hI
    refine ⟨indid, brs.toList, hid, rfl, hlen, hE, ?_, hokg, LenvExt.trans hext₂ hxg, hng⟩
    exact .case (T := iv.name) hid
      (StateLemmas.ErasesInd.ext hxg (hok₂.inductives iv.name _ hmem₂).2.1)
      (ErasesDepsMR.ext (LenvExt.trans hext₂ hxg) hdd) hD
  · intro pre cn rest ⟨as₁, s₁⟩ st₁ ps₁ res st₁' ps₁' hL ⟨hs, hlen, hE, hD, hokg, hxg, hng⟩ hb
    dsimp only at hs hlen hE hD hb
    have hk : pre.length < iv.ctors.length := by rw [← hL]; simp
    have hcn : iv.ctors[pre.length]? = some cn := by rw [← hL]; simp
    obtain ⟨cv, alt, hcv, halt, hmc⟩ := hm _ _ hcn
    have hmask := hkm.2 pre.length cn cv hcn hcv
    rw [hs, List.drop_eq_getElem_cons (by rw [hlenm]; exact hk), (List.getElem?_eq_some_iff.1 hmask).2] at hb
    simp only [show ∀ (a : ConstructorArgMask) (l : List ConstructorArgMask),
      Std.Stream.next? (a :: l) = some (a, l) from fun _ _ => rfl, hmc,
      Erasure.AssocMap.getD_empty] at hb
    rw [runPure_bind] at hb
    obtain ⟨⟨⟨br, st₄⟩, ps₄⟩, hvis, hb⟩ := OracleWhnf.ok_of_bind hb
    cases hb
    cases f with
    | zero => rw [visitAlt] at hvis; cases hvis
    | succ f =>
    obtain ⟨hqa, a', hta, A, hA⟩ := halts alt (List.mem_of_getElem? halt)
    obtain ⟨hEa, hDa, hoka, hxa, hna⟩ := visitAltNR_spec hG hQaQ hQaLam hQaApp (ih f (by omega))
      (hctx.mono hng) hqa (hfalts alt (List.mem_of_getElem? halt)) hokg
      (hRk _ _ _ hok hokg (LenvExt.trans hext₂ hxg) hR) hta ⟨A, hA⟩ hvis
    refine ⟨_, rfl, by simp, by simp [hlen], ?_, ?_, hoka, LenvExt.trans hxg hxa,
      Nat.le_trans hng hna⟩
    · intro i cn' alt' br' k hi hai hbi hk'
      rw [Array.toList_push] at hbi
      rcases Nat.lt_or_ge i pre.length with hlt | hge
      · rw [List.getElem?_append_left (by omega)] at hbi
        exact hE i cn' alt' br' k hi hai hbi hk'
      · rw [List.getElem?_append_right (by omega)] at hbi
        obtain ⟨hi0, rfl⟩ := List.getElem?_eq_some_iff.1 hbi
        simp only [List.length_singleton] at hi0
        have hip : i = pre.length := by omega
        subst hip
        rw [hcn] at hi; cases hi
        rw [halt] at hai; cases hai
        have : k = cv.numFields := by
          simp only [ctorFields, evalEnvOf] at hk'
          rw [show findDecl decls cn = _ from hcv] at hk'
          cases hk'; rfl
        subst this
        simpa using hEa
    · intro br' hbr
      rw [Array.toList_push] at hbr
      rcases List.mem_append.1 hbr with hbr | hbr
      · exact ErasesDepsMR.ext hxa (hD br' hbr)
      · simp only [List.mem_singleton] at hbr
        subst hbr
        exact hDa

/-- **The `case` branch of `visitCases` at the restricted hypothesis**:
the discriminant, the alternatives and the extra arguments are arguments of the
spine (its `FixUs`), visited from states that `hRk` relates to the start. Counterpart: the `tCase`
case of MetaRocq's `erases_erase` (`MR E/ErasureFunction.v:1228`), rule `erases_tCase`
(`MR E/Extract.v:111`). -/
theorem casesSatNR_case (hG : CoreEnvM E B P decls view cfg)
    (hRk : ∀ st st' fv, StateOKMX E B (evalEnvOf view cfg decls) st →
      StateOKMX E B (evalEnvOf view cfg decls) st' → LenvExt st.gdecls st'.gdecls → R st fv →
      R st' fv)
    (hF : FragLAM Q) (hcl : EraseProof.Machine.Iface14.FvClC Q)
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
    (hC3 : u.isNeverZero = true ∨ iv.ctors.length ≠ 1)
    (hctx : CtxOK E B lps Γ Δ cfg tc ps)
    (hq : Q (mkAppN (.const c us) as.toArray)) (hfu : FixUs tc lps (mkAppN (.const c us) as.toArray))
    (hok : StateOKMX E B (evalEnvOf view cfg decls) st) (hR : R st tc.fixvars)
    (he : TrM E B lps Γ Δ (mkAppN (.const c us) as.toArray) t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hsat : ci.arity ≤ as.length)
    (hnm0 : c ≠ ``Nat.casesOn ∧ (cfg.intCtors = false → c ≠ ``Int.casesOn))
    (hrun : (visitCases (m := PureM) j ci as.toArray).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ErasesMR E B lps (evalEnvOf view cfg decls) Γ Δ (mkAppN (.const c us) as.toArray) r ∧
      ErasesDepsMR E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      StateOKMX E B (evalEnvOf view cfg decls) st' ∧ LenvExt st.gdecls st'.gdecls ∧
      ps.next ≤ ps'.next := by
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
  all_goals first
    | (rw [ite_eq_left hni, TravFrame.runPure_bind] at hrun
       obtain ⟨⟨⟨idx, st₂⟩, ps₂⟩, hloop₂, hrun⟩ := OracleWhnf.ok_of_bind hrun
       obtain ⟨rfl, hs₂, hp₂⟩ := forIn_inv (tc := tc) (pc := ⟨decls, view⟩) (L := iv.ctors)
         (fun _ (b : Erasure.AssocMap Name (List (Option Lean.Expr))) st₂ ps₂ => b = ∅ ∧ st₂ = st ∧ ps₂ = ps)
         _ (fun pre cn rest b st₂ ps₂ res st₃ ps₃ hL ⟨hb, hs, hp⟩ hrb => by
           subst hb hs hp
           have hcn : cn ∈ iv.ctors := by rw [← hL]; simp
           obtain ⟨cv, hcv⟩ := hctorc cn hcn
           rw [TravFrame.runPure_bind, StepsCases.getConst_run (pc := ⟨decls, view⟩) hcv,
             Steps.ok_bind'] at hrb
           dsimp only at hrb
           rw [ite_eq_left (hG.idx c ci iv hci hiv cn hcn cv hcv)] at hrb
           cases hrb
           exact ⟨_, rfl, rfl, rfl, rfl⟩) _ List.nil ∅ st ps _ _ _ rfl ⟨rfl, rfl, rfl⟩ hloop₂
       rw [hs₂, hp₂] at hrun)
    | rw [ite_eq_right hni] at hrun
  all_goals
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
  have hqA := hQ (Q := Q) hF.appQ hq
  obtain ⟨Qa, hQaQ, hQaLam, hQaApp, hQaArg⟩ := hcl.alt
  have hqaA : ∀ a ∈ as, Qa a :=
    (EraseProof.Machine.Iface14.args_of_app hF.appQ hQaArg (by rw [← hsp]; exact hq)).2
  have hfA := hQ (Q := FixUs tc lps) (fun _ _ h => FixUs.app h) hfu
  have htyA := (spine_typed (StepsCases.casesOn_notSpecial (σ := evalEnvOf view cfg decls)
    hG.prog hG.sub hd) he ⟨T, hT⟩).2
  have hargs : ∀ a ∈ as, Q a ∧ ∃ a', TrM E B lps Γ Δ a a' ∧ ∃ A, E[Γ] ⊢ a' : A :=
    fun a ha => ⟨hqA.2 a ha, htyA a ha⟩
  -- the discriminant
  obtain ⟨hqa, a', hta, A, hA⟩ := hargs _ (List.getElem_mem hmlt)
  obtain ⟨herd, hdepd, hokd, hxd, hnd⟩ := ih (f + 1) (by omega) _ hqa
    (hfA.2 _ (List.getElem_mem hmlt)) hta ⟨A, hA⟩ hctx hok hR hdrun
  -- the alternatives and the `case`
  have hname : iv.name = ci.indName := (findDecl_eq_some hiv).2
  obtain ⟨⟨T₀, hc₀, hT₀⟩, -⟩ := casesInfo?_spec hci
  have hnm' : iv.name ≠ ``Nat ∧ (cfg.intCtors = false → iv.name ≠ ``Int) := by
    refine ⟨fun h => hnm0.1 ?_, fun hi h => hnm0.2 hi ?_⟩
    · rw [hc₀, ← hT₀, ← hname, h]
    · rw [hc₀, ← hT₀, ← hname, h]
  have hnm : cfg.nat = .machine → iv.name ≠ ``Nat ∧ (cfg.intCtors = false → iv.name ≠ ``Int) :=
    fun _ => hnm'
  have hk : casesMajor iv + 1 + iv.ctors.length ≤ as.length := by
    rw [har] at hsat; exact hsat
  generalize halts' : (as.drop (casesMajor iv + 1)).take iv.ctors.length = altsL
  have haltsL : ∀ (i : Nat), i < iv.ctors.length → altsL[i]? = as[casesMajor iv + 1 + i]? := by
    intro i hi
    rw [← halts', List.getElem?_take_of_lt hi, List.getElem?_drop]
  obtain ⟨iid, brs, hid, rfl, hlenb, hEb, hdepsC, hokC, hxC, hnC⟩ :=
    visitCasesOnNR_spec (alts := altsL) hG hRk
    hQaQ hQaLam hQaApp (fun j' hj' => ih j' (by omega)) (by rw [hname]; exact hiv) hnm
    (fun i cn hcn => by
      have hil : i < iv.ctors.length := (List.getElem?_eq_some_iff.1 hcn).1
      obtain ⟨cv, a, hcv, ha, hma⟩ := hmap i (by rw [hLlen, hlena]; exact hil) cn hcn
      exact ⟨cv, a, hcv, by rw [haltsL i hil, ha], hma⟩)
    (fun alt halt => by
      rw [← halts'] at halt
      have hm := List.mem_of_mem_drop (List.mem_of_mem_take halt)
      exact ⟨hqaA alt hm, (hargs alt hm).2⟩)
    (fun alt halt => hfA.2 alt (by
      rw [← halts'] at halt; exact List.mem_of_mem_drop (List.mem_of_mem_take halt)))
    (hctx.mono hnd) hokd (hRk _ _ _ hok hokd hxd hR) hdepd hcrun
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
      b = mkApps (.case (iid, iv.numParams) dnt brs) es ∧
      (∀ e ∈ es, ErasesDepsMR E B (evalEnvOf view cfg decls) st₅.gdecls e) ∧
      (StateOKMX E B (evalEnvOf view cfg decls) st₅ ∧ LenvExt st₃.gdecls st₅.gdecls ∧
        ps₃.next ≤ ps₅.next)) _
    (fun pre a rest b st₅ ps₅ res st₆ ps₆ hL ⟨es, hF, hb, hD, hgo, hgx', hgn⟩ hrb => by
      have ha : a ∈ as := List.mem_of_mem_drop (by rw [← hL]; simp)
      rw [TravFrame.runPure_bind] at hrb
      obtain ⟨⟨⟨x, st₇⟩, ps₇⟩, hx, hrb⟩ := OracleWhnf.ok_of_bind hrb
      cases hrb
      obtain ⟨hqa, a', hta, A, hA⟩ := hargs a ha
      obtain ⟨hex, hdx, hox, hxx, hnx⟩ := ih (f + 1) (by omega) _ hqa (hfA.2 a ha) hta ⟨A, hA⟩
        (hctx.mono (Nat.le_trans (Nat.le_trans hnd hnC) hgn)) hgo
        (hRk _ _ _ hok hgo (LenvExt.trans hxd (LenvExt.trans hxC hgx')) hR) hx
      refine ⟨_, rfl, es ++ [x], CasesWhred.forall₂_snoc hF hex, ?_, ?_, hox,
        LenvExt.trans hgx' hxx, Nat.le_trans hgn hnx⟩
      · rw [hb, ← StepsCases.mkApps_append]; rfl
      · intro e he'
        rcases List.mem_append.1 he' with he' | he'
        · exact ErasesDepsMR.ext hxx (hD e he')
        · simp only [List.mem_singleton] at he'; subst he'; exact hdx)
    _ List.nil _ st₃ ps₃ _ _ _ (by simp)
    ⟨List.nil, .nil, rfl, fun _ h => by simp at h, hokC, LenvExt.refl, Nat.le_refl _⟩ hext
  dsimp only
  refine ⟨?_, depsMR_mkApps_of (ErasesDepsMR.ext hxE hdepsC) hDe, hokE,
    LenvExt.trans hxd (LenvExt.trans hxC hxE), Nat.le_trans hnd (Nat.le_trans hnC hnE)⟩
  have hsat' : casesArity iv ≤ as.length := by rw [← har]; exact hsat
  have hlev : ∀ m m'', as[casesMajor iv]? = some m → TrM E B lps Γ Δ m m'' →
      (∃ M, E[Γ] ⊢ m'' : M) →
      ∃ l M, TrLevel lps u = some l ∧ E[Γ] ⊢ m'' : M ∧ E[Γ] ⊢ M : .sort l :=
    fun m m'' hm hmt hmty => Pure.typeLevel_sound hG.prog hG.wf hG.sub hctx.wf hctx.locals
      hctx.nobv hmt hmty (hu m hm)
  have hnr := not_casesReduced (σ := evalEnvOf view cfg decls) (us := us) hG.prog hG.wf hG.sub
    hctx.wf hcs hd hsat' he hT hlev hC3
  have hss := subsingleton_large (σ := evalEnvOf view cfg decls) hG.prog hG.wf hG.sub
    hctx.wf hcs hd hlp hsat' he hT
  have has : as = as.take (casesMajor iv) ++ [as[casesMajor iv]'hmlt] ++ altsL ++
      as.drop ci.arity := by
    rw [← halts', har, casesArity]
    calc as = as.take (casesMajor iv) ++ as.drop (casesMajor iv) := (List.take_append_drop _ _).symm
      _ = as.take (casesMajor iv) ++ (as[casesMajor iv]'hmlt :: as.drop (casesMajor iv + 1)) := by
        rw [← List.drop_eq_getElem_cons hmlt]
      _ = _ := by
        rw [← List.take_append_drop iv.ctors.length (as.drop (casesMajor iv + 1)), List.drop_drop]
        simp
  have hlenA : altsL.length = iv.ctors.length := by
    rw [← halts']; simp; omega
  have key := ErasesMR.cases (σ := evalEnvOf view cfg decls) (us := us) (lps := lps) (Γ := Γ)
    (Δ := Δ) (pre := as.take (casesMajor iv)) (maj := as[casesMajor iv]'hmlt) (alts := altsL)
    (extra := as.drop ci.arity) (brs := brs) (extra' := es) hcs hnm'.1 hnr hss hid
    (by simp only [List.length_take]; omega) hlenA herd (by rw [hlenb, hlenA])
    (fun i cn hcn => by
      obtain ⟨cv, hcv, -⟩ := haltsg i cn hcn
      simp [ctorFields, evalEnvOf, show findDecl decls cn = _ from hcv])
    hEb hF.length_eq (fun i a a' ha ha' => by
      obtain ⟨b, hb, hab⟩ := CasesWhred.forall₂_getElem? hF ha
      rw [ha'] at hb; cases hb; exact hab)
  rw [← has] at key
  exact key

end

end EraseProof.Machine.Iface6
