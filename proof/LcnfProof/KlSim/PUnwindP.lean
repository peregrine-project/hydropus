import NaturalModel.PUnwind

/-!
# Unwinding of λ□ fixpoints with any principal argument

NaturalModel's unwinding (`NaturalModel.Unwind.sim`) assumes principal argument `0` in every member
(`UHyps.principal`). The same simulation over skeletons holds for any principal argument: the
approximations keep each member's `principalArgIdx` (`apxDefs` changes only the bodies), so the
unfolding of a hole applied to `n` arguments is matched by the unfolding of the approximation
applied to the same `n` arguments, and a partial application of a hole (`fixValue`) is a value on
both sides. `UHypsP` is `UHyps` without `principal`; `simP` is `sim` with the cases `fix` and
`fixValue` generalized. The definitions (`fill`, `hge`, `apxDefs`, `fixG`, `apxG`) and the lemmas
on them are NaturalModel's.
-/

open Lean

namespace LcnfProof.KlSim.UnwindP

open EraseProof EraseProof.TargetLift NaturalModel.Unwind

section SimP

variable {fl : WcbvFlags} {lenv : GlobalDeclarations} {defs : List (@FixDef LBTerm)}

variable (fl lenv defs) in
/-- The hypotheses of the unwinding theorem: the flags of `defaultFlags` for fixpoints and
constructors; a closed block whose members have no holes; global
bodies without holes (implied by `LenvClosed`). -/
structure UHypsP : Prop where
  guarded : fl.with_guarded_fix = true
  noBlock : fl.with_constructor_as_block = false
  closed : closednD defs.length defs = true
  noHole : ∀ d ∈ defs, ∀ k, hge k d.body = true
  lenvNoHole : ∀ kn cb b, lookupConst lenv kn = some cb → cb.cst_body = some b →
    ∀ k, hge k b = true

variable (fl lenv defs) in
/-- The simulation: a left evaluation `t ⇓ w` with `u` unfoldings is simulated from every skeleton
of `t` whose holes have levels at least `k + u`, with a result skeleton of levels at least `k`. -/
def SimP (t w : LBTerm) : Prop :=
  ∃ u, ∀ k S, hge (k + u) S = true → fill (fixG defs) S = t →
    ∃ S', hge k S' = true ∧ fill (fixG defs) S' = w ∧
      LBEval fl lenv (fill (apxG defs) S) (fill (apxG defs) S')

theorem cunfold_defsP (_H : UHypsP fl lenv defs) {j n : Nat} {fn : LBTerm}
    (h : cunfoldFix defs j = some (n, fn)) :
    ∃ d, defs[j]? = some d ∧ n = d.principalArgIdx ∧ fn = substl (fixSubst defs) d.body := by
  simp only [cunfoldFix, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨d, hd, hn, hf⟩ := h
  exact ⟨d, hd, hn.symm, hf.symm⟩

/-- Every level keeps the members' principal arguments. -/
theorem cunfold_apx_any {j : Nat} {d : @FixDef LBTerm} (hd : defs[j]? = some d) (l : Nat) :
    ∃ fn, cunfoldFix (apxDefs defs l) j = some (d.principalArgIdx, fn) := by
  cases l <;>
    exact ⟨_, by simp only [cunfoldFix, apxDefs, List.getElem?_map, hd, Option.map_some]; rfl⟩

theorem cunfold_apxP (H : UHypsP fl lenv defs) {j l : Nat} {d : @FixDef LBTerm}
    (hd : defs[j]? = some d) :
    cunfoldFix (apxDefs defs (l + 1)) j =
      some (d.principalArgIdx, substl (fixSubst (apxDefs defs l)) d.body) := by
  have hc : closedn 0 (substl (fixSubst (apxDefs defs l)) d.body) = true := by
    have h := H.closed
    rw [closednD_iff, List.all_eq_true] at h
    refine closedn_substl _ _ 0 (closed_fixSubst (closed_apxDefs H.closed l)) ?_
    simpa [fixSubst, length_apxDefs] using h d (List.mem_of_getElem? hd)
  simp only [cunfoldFix, apxDefs, List.getElem?_map, hd, Option.map_some]
  rw [substl_closed0 _ _ hc]

theorem simP (H : UHypsP fl lenv defs) {t w : LBTerm} (h : LBEval fl lenv t w) :
    SimP fl lenv defs t w := by
  have FF := fixVal_fixG defs
  have FA := fixVal_apxG defs
  have CF := closed_fixG H.closed
  have CA := closed_apxG H.closed
  induction h using LBEval.ind with
  | box h₁ h₂ ih₁ ih₂ =>
    obtain ⟨u₁, ih₁⟩ := ih₁; obtain ⟨u₂, ih₂⟩ := ih₂
    refine ⟨u₁ + u₂, fun k S hS hf => ?_⟩
    obtain ⟨Sa, St, rfl, ha, ht⟩ := inv_app FF hf
    simp only [hge, Bool.and_eq_true] at hS
    obtain ⟨Sa', -, ha', ev₁⟩ := ih₁ k Sa (hge_mono (by omega) _ hS.1) ha
    obtain ⟨St', -, -, ev₂⟩ := ih₂ k St (hge_mono (by omega) _ hS.2) ht
    rw [inv_box FF ha'] at ev₁
    exact ⟨.box, rfl, rfl, .box ev₁ ev₂⟩
  | beta h₁ h₂ h₃ ihf iha ih₃ =>
    obtain ⟨u₁, ihf⟩ := ihf; obtain ⟨u₂, iha⟩ := iha; obtain ⟨u₃, ih₃⟩ := ih₃
    refine ⟨u₁ + u₂ + u₃, fun k S hS hf => ?_⟩
    obtain ⟨Sf, Sa, rfl, e₁, e₂⟩ := inv_app FF hf
    simp only [hge, Bool.and_eq_true] at hS
    obtain ⟨Sf', hf', ef', evf⟩ := ihf (k + u₂ + u₃) Sf (hge_mono (by omega) _ hS.1) e₁
    obtain ⟨Sa', ha', ea', eva⟩ := iha (k + u₃) Sa (hge_mono (by omega) _ hS.2) e₂
    obtain ⟨Sb, rfl, eb⟩ := inv_lambda FF ef'
    obtain ⟨S', hS', eS', ev₃⟩ := ih₃ k (csubst Sa' 0 Sb)
      (hge_csubst ha' Sb 0 (hge_mono (by omega) _ hf')) (by rw [fill_csubst CF, ea', eb])
    rw [fill_csubst CA] at ev₃
    exact ⟨S', hS', eS', .beta evf eva ev₃⟩
  | zeta h₁ h₂ ih₁ ih₂ =>
    obtain ⟨u₁, ih₁⟩ := ih₁; obtain ⟨u₂, ih₂⟩ := ih₂
    refine ⟨u₁ + u₂, fun k S hS hf => ?_⟩
    obtain ⟨Sb, Sb', rfl, e₁, e₂⟩ := inv_letIn FF hf
    simp only [hge, Bool.and_eq_true] at hS
    obtain ⟨S₀, h₀, e₀, ev₀⟩ := ih₁ (k + u₂) Sb (hge_mono (by omega) _ hS.1) e₁
    obtain ⟨S', hS', eS', ev⟩ := ih₂ k (csubst S₀ 0 Sb')
      (hge_csubst h₀ Sb' 0 (hge_mono (by omega) _ hS.2)) (by rw [fill_csubst CF, e₀, e₂])
    rw [fill_csubst CA] at ev
    exact ⟨S', hS', eS', .zeta ev₀ ev⟩
  | @iota discr ind c args pars cdecl brs br res h₁ h₂ h₃ h₄ h₅ h₆ h₇ ihd ih₇ =>
    obtain ⟨u₁, ihd⟩ := ihd; obtain ⟨u₂, ih₇⟩ := ih₇
    refine ⟨u₁ + u₂, fun k S hS hf => ?_⟩
    obtain ⟨Sd, Sbrs, rfl, e₁, e₂⟩ := inv_case FF hf
    simp only [hge, Bool.and_eq_true] at hS
    obtain ⟨Sd', hd', ed', evd⟩ := ihd (k + u₂) Sd (hge_mono (by omega) _ hS.1) e₁
    obtain ⟨Sargs, rfl, eargs⟩ := inv_mkApps_construct FF ed'
    subst eargs e₂
    rw [fillB_eq, List.getElem?_map, Option.map_eq_some_iff] at h₄
    obtain ⟨sbr, hsbr, rfl⟩ := h₄
    rw [hge_mkApps, Bool.and_eq_true] at hd'
    have hb : hge (k + u₂) sbr.2 = true := by
      have := hS.2
      rw [hgeB_eq, List.all_eq_true] at this
      exact hge_mono (by omega) _ (this sbr (List.mem_of_getElem? hsbr))
    have h₇S : hge (k + u₂) (iotaRed pars Sargs sbr) = true := by
      refine hge_substl _ _ (fun t ht => ?_) hb
      rw [List.mem_reverse] at ht
      exact (List.all_eq_true.mp hd'.2) t (List.mem_of_mem_drop ht)
    obtain ⟨S', hS', eS', ev₇⟩ := ih₇ k _ h₇S (by rw [fill_iotaRed CF])
    rw [fill_iotaRed CA] at ev₇
    rw [fill_mkApps] at evd
    refine ⟨S', hS', eS', .iota h₁ evd h₃ ?_ (by simpa using h₅) (by simpa using h₆) ev₇⟩
    rw [fillB_eq, List.getElem?_map, hsbr]; rfl
  | iotaBlock h₁ => exact (Bool.false_ne_true (H.noBlock.symm.trans h₁)).elim
  | iotaSing h₁ h₂ h₃ h₄ h₅ ihd ih₅ =>
    obtain ⟨u₁, ihd⟩ := ihd; obtain ⟨u₂, ih₅⟩ := ih₅
    refine ⟨u₁ + u₂, fun k S hS hf => ?_⟩
    obtain ⟨Sd, Sbrs, rfl, e₁, e₂⟩ := inv_case FF hf
    simp only [hge, Bool.and_eq_true] at hS
    obtain ⟨Sd', -, ed', evd⟩ := ihd k Sd (hge_mono (by omega) _ hS.1) e₁
    rw [inv_box FF ed'] at evd
    subst h₄
    rcases Sbrs with _ | ⟨⟨n', Sf⟩, _ | ⟨_, _⟩⟩ <;> simp [fillB] at e₂
    obtain ⟨rfl, rfl⟩ := e₂
    have hSf : hge (k + u₂) Sf = true := by
      have := hS.2
      simp only [hgeB, Bool.and_eq_true] at this
      exact hge_mono (by omega) _ this.1
    have h₅S : hge (k + u₂) (substl (List.replicate n'.length .box) Sf) = true :=
      hge_substl _ _ (fun t ht => by rw [List.eq_of_mem_replicate ht]; rfl) hSf
    obtain ⟨S', hS', eS', ev₅⟩ := ih₅ k _ h₅S (by rw [fill_substl CF, List.map_replicate]; rfl)
    rw [fill_substl CA, List.map_replicate] at ev₅
    exact ⟨S', hS', eS', .iotaSing h₁ evd h₃ rfl ev₅⟩
  | @fix f mfix idx argsv a av fn res h₁ h₂ h₃ h₄ h₅ ihf iha ih₅ =>
    obtain ⟨u₁, ihf⟩ := ihf; obtain ⟨u₂, iha⟩ := iha; obtain ⟨u₅, ih₅⟩ := ih₅
    refine ⟨u₁ + u₂ + u₅ + 1, fun k S hS hf => ?_⟩
    obtain ⟨Sf, Sa, rfl, e₁, e₂⟩ := inv_app FF hf
    simp only [hge, Bool.and_eq_true] at hS
    obtain ⟨Sf', hf', ef', evf⟩ := ihf (k + u₂ + u₅ + 1) Sf (hge_mono (by omega) _ hS.1) e₁
    obtain ⟨Sa', ha', ea', eva⟩ := iha (k + u₅) Sa (hge_mono (by omega) _ hS.2) e₂
    obtain ⟨Sh, Sargs, rfl, eh, eargs⟩ := inv_mkApps FF _ ef' (fun _ _ h => by cases h)
    subst eargs
    rw [hge_mkApps, Bool.and_eq_true] at hf'
    rcases inv_fix FF eh with ⟨j, l, rfl, ej⟩ | ⟨D, rfl, eD⟩
    · simp only [fixG, LBTerm.fix.injEq] at ej
      obtain ⟨rfl, rfl⟩ := ej
      obtain ⟨d, hd, hn, rfl⟩ := cunfold_defsP H h₄
      have hl : k + u₂ + u₅ + 1 ≤ l := by simpa [holeV, hge, holeOf?_holeName] using hf'.1
      obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      have hb := H.noHole d (List.mem_of_getElem? hd)
      have e₅ : fill (fixG defs) (.app (mkApps (substl (holeS defs.length l') d.body) Sargs) Sa') =
          .app (mkApps (substl (fixSubst defs) d.body) (Sargs.map (fill (fixG defs)))) av := by
        show LBTerm.app (fill _ (mkApps _ _)) (fill _ Sa') = _
        rw [fill_mkApps, fill_substl CF, map_fixG_holeS, fill_noHole _ _ hb, ea']
      have h₅S : hge (k + u₅) (.app (mkApps (substl (holeS defs.length l') d.body) Sargs) Sa') =
          true := by
        show (hge _ (mkApps _ _) && hge _ Sa') = true
        rw [hge_mkApps, Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨hge_substl _ _ (hge_holeS (by omega)) (hb _), all_hge_mono (by omega) hf'.2⟩, ha'⟩
      obtain ⟨S', hS', eS', ev₅⟩ := ih₅ k _ h₅S e₅
      have ea : fill (apxG defs) (.app (mkApps (substl (holeS defs.length l') d.body) Sargs) Sa') =
          .app (mkApps (substl (fixSubst (apxDefs defs l')) d.body) (Sargs.map (fill (apxG defs))))
            (fill (apxG defs) Sa') := by
        show LBTerm.app (fill _ (mkApps _ _)) (fill _ Sa') = _
        rw [fill_mkApps, fill_substl CA, map_apxG_holeS, fill_noHole _ _ hb]
      rw [ea] at ev₅
      have evf' : LBEval fl lenv (fill (apxG defs) Sf)
          (mkApps (.fix (apxDefs defs (l' + 1)) j) (Sargs.map (fill (apxG defs)))) := by
        rw [fill_mkApps] at evf; exact evf
      have hcu := cunfold_apxP H hd (l := l')
      rw [show d.principalArgIdx = (Sargs.map (fill (apxG defs))).length by
        simpa using hn.symm] at hcu
      exact ⟨S', hS', eS', .fix H.guarded evf' eva hcu ev₅⟩
    · subst eD
      rw [cunfold_fillD CF, Option.map_eq_some_iff] at h₄
      obtain ⟨⟨n', fnS⟩, hun, he⟩ := h₄
      simp only [Prod.mk.injEq] at he
      obtain ⟨hn', rfl⟩ := he
      have hDk : hgeD (k + u₂ + u₅ + 1) D = true := hf'.1
      have e₅ : fill (fixG defs) (.app (mkApps fnS Sargs) Sa') =
          .app (mkApps (fill (fixG defs) fnS) (Sargs.map (fill (fixG defs)))) av := by
        show LBTerm.app (fill _ (mkApps _ _)) (fill _ Sa') = _
        rw [fill_mkApps, ea']
      have h₅S : hge (k + u₅) (.app (mkApps fnS Sargs) Sa') = true := by
        show (hge _ (mkApps _ _) && hge _ Sa') = true
        rw [hge_mkApps, Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨hge_mono (by omega) _ (hge_cunfold hDk hun), all_hge_mono (by omega) hf'.2⟩, ha'⟩
      obtain ⟨S', hS', eS', ev₅⟩ := ih₅ k _ h₅S e₅
      have ea : fill (apxG defs) (.app (mkApps fnS Sargs) Sa') =
          .app (mkApps (fill (apxG defs) fnS) (Sargs.map (fill (apxG defs)))) (fill (apxG defs) Sa') := by
        show LBTerm.app (fill _ (mkApps _ _)) (fill _ Sa') = _
        rw [fill_mkApps]
      rw [ea] at ev₅
      have hun' : cunfoldFix (fillD (apxG defs) D) idx =
          some ((Sargs.map (fill (apxG defs))).length, fill (apxG defs) fnS) := by
        rw [cunfold_fillD CA, hun, List.length_map]
        simp only [List.length_map] at hn'
        rw [hn']; rfl
      rw [fill_mkApps] at evf
      exact ⟨S', hS', eS', .fix H.guarded evf eva hun' ev₅⟩
  | @fixValue f mfix idx argsv a av narg fn h₁ h₂ h₃ h₄ h₅ ihf iha =>
    obtain ⟨u₁, ihf⟩ := ihf; obtain ⟨u₂, iha⟩ := iha
    refine ⟨u₁ + u₂, fun k S hS hf => ?_⟩
    obtain ⟨Sf, Sa, rfl, e₁, e₂⟩ := inv_app FF hf
    simp only [hge, Bool.and_eq_true] at hS
    obtain ⟨Sf', hf', ef', evf⟩ := ihf k Sf (hge_mono (by omega) _ hS.1) e₁
    obtain ⟨Sa', ha', ea', eva⟩ := iha k Sa (hge_mono (by omega) _ hS.2) e₂
    obtain ⟨Sh, Sargs, rfl, eh, eargs⟩ := inv_mkApps FF _ ef' (fun _ _ h => by cases h)
    subst eargs
    rcases inv_fix FF eh with ⟨j, l, rfl, ej⟩ | ⟨D, rfl, eD⟩
    · simp only [fixG, LBTerm.fix.injEq] at ej
      obtain ⟨rfl, rfl⟩ := ej
      obtain ⟨d, hd, hn, -⟩ := cunfold_defsP H h₄
      obtain ⟨fn', hcu⟩ := cunfold_apx_any (defs := defs) hd l
      refine ⟨.app (mkApps (holeV j l) Sargs) Sa', ?_, ?_, ?_⟩
      · show (hge k (mkApps _ _) && hge k Sa') = true
        rw [hf', ha']; rfl
      · show LBTerm.app (fill _ (mkApps _ _)) (fill _ Sa') = _
        rw [fill_mkApps, ea']; rfl
      · show LBEval fl lenv _ (LBTerm.app (fill _ (mkApps _ _)) (fill _ Sa'))
        rw [fill_mkApps] at evf ⊢
        refine .fixValue H.guarded evf eva hcu ?_
        simpa [hn] using h₅
    · subst eD
      rw [cunfold_fillD CF, Option.map_eq_some_iff] at h₄
      obtain ⟨⟨n', fnS⟩, hun, he⟩ := h₄
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨.app (mkApps (.fix D idx) Sargs) Sa', ?_, ?_, ?_⟩
      · show (hge k (mkApps _ _) && hge k Sa') = true
        rw [hf', ha']; rfl
      · show LBTerm.app (fill _ (mkApps _ _)) (fill _ Sa') = _
        rw [fill_mkApps, ea']; rfl
      · show LBEval fl lenv _ (LBTerm.app (fill _ (mkApps _ _)) (fill _ Sa'))
        rw [fill_mkApps] at evf ⊢
        exact .fixValue H.guarded evf eva (by rw [cunfold_fillD CA, hun]; rfl) (by simpa using h₅)
  | fix' h₁ => exact (Bool.false_ne_true (h₁.symm.trans H.guarded)).elim
  | delta h₁ h₂ h₃ ih =>
    obtain ⟨u, ih⟩ := ih
    refine ⟨u, fun k S hS hf => ?_⟩
    rw [inv_const FF hf]
    have hb := H.lenvNoHole _ _ _ h₁ h₂
    obtain ⟨S', hS', eS', ev⟩ := ih k _ (hb _) (fill_noHole _ _ hb)
    rw [fill_noHole _ _ hb] at ev
    exact ⟨S', hS', eS', .delta h₁ h₂ ev⟩
  | proj h₁ h₂ h₃ h₄ h₅ h₆ ihd iha =>
    obtain ⟨u₁, ihd⟩ := ihd; obtain ⟨u₂, iha⟩ := iha
    refine ⟨u₁ + u₂, fun k S hS hf => ?_⟩
    obtain ⟨Sd, rfl, e₁⟩ := inv_proj FF hf
    obtain ⟨Sd', hd', ed', evd⟩ := ihd (k + u₂) Sd (hge_mono (by omega) _ hS) e₁
    obtain ⟨Sargs, rfl, eargs⟩ := inv_mkApps_construct FF ed'
    subst eargs
    rw [List.getElem?_map, Option.map_eq_some_iff] at h₅
    obtain ⟨Sa, hSa, rfl⟩ := h₅
    rw [hge_mkApps, Bool.and_eq_true, List.all_eq_true] at hd'
    obtain ⟨S', hS', eS', ev⟩ := iha k Sa (hd'.2 Sa (List.mem_of_getElem? hSa)) rfl
    rw [fill_mkApps] at evd
    exact ⟨S', hS', eS', .proj h₁ evd h₃ (by simpa using h₄)
      (by rw [List.getElem?_map, hSa]; rfl) ev⟩
  | projBlock h₁ => exact (Bool.false_ne_true (H.noBlock.symm.trans h₁)).elim
  | projProp h₁ h₂ h₃ ihd =>
    obtain ⟨u, ihd⟩ := ihd
    refine ⟨u, fun k S hS hf => ?_⟩
    obtain ⟨Sd, rfl, e₁⟩ := inv_proj FF hf
    obtain ⟨Sd', -, ed', evd⟩ := ihd k Sd hS e₁
    rw [inv_box FF ed'] at evd
    exact ⟨.box, rfl, rfl, .projProp h₁ evd h₃⟩
  | @construct ind c mdecl idecl cdecl f args a a' h₁ h₂ h₃ h₄ h₅ ihf iha =>
    obtain ⟨u₁, ihf⟩ := ihf; obtain ⟨u₂, iha⟩ := iha
    refine ⟨u₁ + u₂, fun k S hS hf => ?_⟩
    obtain ⟨Sf, Sa, rfl, e₁, e₂⟩ := inv_app FF hf
    simp only [hge, Bool.and_eq_true] at hS
    obtain ⟨Sf', hf', ef', evf⟩ := ihf k Sf (hge_mono (by omega) _ hS.1) e₁
    obtain ⟨Sa', ha', ea', eva⟩ := iha k Sa (hge_mono (by omega) _ hS.2) e₂
    obtain ⟨Sargs, rfl, eargs⟩ := inv_mkApps_construct FF ef'
    subst eargs
    refine ⟨.app (mkApps (.construct ind c []) Sargs) Sa', ?_, ?_, ?_⟩
    · show (hge k (mkApps _ _) && hge k Sa') = true
      rw [hf', ha']; rfl
    · show LBTerm.app (fill _ (mkApps _ _)) (fill _ Sa') = _
      rw [fill_mkApps, ea']; rfl
    · show LBEval fl lenv _ (LBTerm.app (fill _ (mkApps _ _)) (fill _ Sa'))
      rw [fill_mkApps] at evf ⊢
      exact .construct h₁ h₂ evf (by simpa using h₄) eva
  | constructBlock h₁ => exact (Bool.false_ne_true (H.noBlock.symm.trans h₁)).elim
  | appCong h₁ h₂ h₃ ihf iha =>
    obtain ⟨u₁, ihf⟩ := ihf; obtain ⟨u₂, iha⟩ := iha
    refine ⟨u₁ + u₂, fun k S hS hf => ?_⟩
    obtain ⟨Sf, Sa, rfl, e₁, e₂⟩ := inv_app FF hf
    simp only [hge, Bool.and_eq_true] at hS
    obtain ⟨Sf', hf', ef', evf⟩ := ihf k Sf (hge_mono (by omega) _ hS.1) e₁
    obtain ⟨Sa', ha', ea', eva⟩ := iha k Sa (hge_mono (by omega) _ hS.2) e₂
    refine ⟨.app Sf' Sa', ?_, ?_, ?_⟩
    · show (hge k Sf' && hge k Sa') = true
      rw [hf', ha']; rfl
    · show LBTerm.app _ _ = _
      rw [ef', ea']
    · refine .appCong evf ?_ eva
      rw [cond_fill FA FF, ef']
      exact h₂
  | prim =>
    exact ⟨0, fun k S _ hf => by rw [inv_prim FF hf]; exact ⟨.prim _, rfl, rfl, .prim⟩⟩
  | atom ha =>
    exact ⟨0, fun k S hS hf => ⟨S, hS, hf, .atom (by rw [lbAtom_fill FA FF, hf]; exact ha)⟩⟩

/-- **Unwinding.** An evaluation of the fixpoint applied to a hole-free argument is an evaluation of
one of its approximations, with the result's fixpoints replaced by approximations. -/
theorem unwindP (H : UHypsP fl lenv defs) {j : Nat} {v w : LBTerm} (hv : ∀ k, hge k v = true)
    (h : LBEval fl lenv (.app (.fix defs j) v) w) :
    ∃ l S, fill (fixG defs) S = w ∧
      LBEval fl lenv (.app (.fix (apxDefs defs l) j) v) (fill (apxG defs) S) := by
  obtain ⟨u, hs⟩ := simP H h
  obtain ⟨S', -, e, ev⟩ := hs 0 (.app (holeV j u) v)
    (by simp [hge, holeV, holeOf?_holeName, hv])
    (by show LBTerm.app (fill _ (holeV j u)) (fill _ v) = _; rw [fill_noHole _ _ hv]; rfl)
  refine ⟨u, S', e, ?_⟩
  have ea : fill (apxG defs) (.app (holeV j u) v) = .app (.fix (apxDefs defs u) j) v := by
    show LBTerm.app (fill _ (holeV j u)) (fill _ v) = _
    rw [fill_noHole _ _ hv]; rfl
  rw [ea] at ev
  exact ev


end SimP

end LcnfProof.KlSim.UnwindP
