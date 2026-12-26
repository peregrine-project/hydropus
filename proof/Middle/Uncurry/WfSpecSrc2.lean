import Middle.Uncurry.WfSpecDecl

/-!
# `wcheck` and `srcProgB` after specialization under `selfOKS2`

`wcheck_spec2`, `srcProgB_spec2`: fixpoint lifting keeps the checks `wcheck` and `srcProgB`, under
the condition `selfOKS` on the source declarations and the weaker condition `selfOKS2`
(`WfSpecDecl.lean`) on the specialized declarations. Both proofs read the condition only through some name at which the translation creates no refused call
(`selfOKS2_bad`), which `codeOK_trS` and `srcB_tr` take for any name.

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW

namespace Middle.Uncurry.WfC

open Middle.Uncurry

theorem selfOKS2_bad {P : LcnfProof.Impure.IProg} {S : STab} {d : Decl .impure} {c : Code .impure}
    (h : selfOKS2 P S d = true) (hv : d.value = .code c) : ∃ s, badHitC P S s List.nil c = false := by
  simp only [selfOKS2, selfOKS, hv, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h
  rcases h with h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h.1⟩

/-- **`wcheck` after specialization** (`selfOKS2` on the specialized declarations), on programs whose translated declarations (source and
specialized) create no refused call and whose table's closures `h` are no excluded operation. -/
theorem wcheck_spec2 {ds : Array (Decl .impure)} (h : wcheck ds = true)
    (hs : ds.toList.all (selfOKS (Middle.M4.progP Middle.M4.PB ds)
      (Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds)) = true)
    (hsp : (specDecls (Middle.M4.progP Middle.M4.PB ds)
      (Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds)).all (selfOKS2 (Middle.M4.progP Middle.M4.PB ds)
      (Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds)) = true)
    (hbad : ∀ e ∈ Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds, bad e.2.2 = false) :
    wcheck (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB true ds) = true := by
  have hb := Middle.Uncurry.Wf.bad_unc h
  simp only [wcheck, Bool.and_eq_true, List.all_eq_true] at h ⊢
  simp only [Middle.M4.Uncurry.uncurryDsP, Array.toList_append, Array.toList_map,
    List.mem_append, List.mem_map] at ⊢
  simp only [List.all_eq_true] at hs hsp
  refine ⟨?_, ?_⟩
  · rintro x (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
    · have h1 := h.1 d hd
      have h2 := hs d hd
      cases hv : d.value with
      | extern e => simp [trDecl, hv]
      | code b =>
        simp only [trDecl, hv] at h1 ⊢
        simp only [selfOKS, hv, Bool.not_eq_true'] at h2
        exact codeOK_trS _ _ d.name hb _ b (Nat.lt_succ_self _) List.nil h2 h1
    · have h2 := hsp d hd
      simp only [specDecls, List.mem_filterMap, Option.map_eq_some_iff] at hd
      obtain ⟨e, he, d0, hd0, rfl⟩ := hd
      have hfd : ds.toList.find? (fun x => x.name == e.1) = some d0 :=
        (Middle.Uncurry.Wf.decl?_PU ds e.1).symm.trans hd0
      have h1 := h.1 d0 (List.mem_of_find?_eq_some hfd)
      cases hv : d0.value with
      | extern x => simp [trDecl, specDecl0, hv]
      | code b =>
        simp only [trDecl, specDecl0, hv] at h1 ⊢
        obtain ⟨s, h2⟩ := selfOKS2_bad (c := specBody d0 e.2.1 e.2.2 b) h2 (by simp [specDecl0, hv])
        simp only [specBody, trC, codeOK, Bool.and_eq_true] at h2 ⊢
        simp only [badHitC, Bool.or_eq_false_iff] at h2
        refine ⟨?_, codeOK_trS _ _ _ hb _ b (Nat.lt_succ_self _) _ h2.2 h1⟩
        simp [trLV, letOK, hbad e he]
  · rintro x (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
    · have hn : (trDecl (Middle.M4.progP Middle.M4.PB ds)
          (Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds) d).name = d.name := by
        cases hv : d.value <;> simp [trDecl, hv]
      rw [hn]
      exact h.2 d hd
    · simp only [specDecls, List.mem_filterMap, Option.map_eq_some_iff] at hd
      obtain ⟨e, he, d0, hd0, rfl⟩ := hd
      have hn : (trDecl (Middle.M4.progP Middle.M4.PB ds)
          (Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds) (specDecl0 d0 e.2.1 e.2.2)).name =
          specName d0.name := by
        cases hv : d0.value <;> simp [trDecl, specDecl0, hv]
      rw [hn, natOps_ne_spec, goodW_ne_spec]
      exact ⟨rfl, rfl⟩



/-- **`srcProgB` after specialization**, under `selfOKS` on the source and `selfOKS2` on the source and the specialized
declarations. -/
theorem srcProgB_spec2 {ds : Array (Decl .impure)} (h : srcProgB (wrapDs ds) = true)
    (hs : ds.toList.all (selfOKS (Middle.M4.progP Middle.M4.PB ds)
      (Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds)) = true)
    (hsp : (specDecls (Middle.M4.progP Middle.M4.PB ds)
      (Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds)).all (selfOKS2 (Middle.M4.progP Middle.M4.PB ds)
      (Middle.M4.Uncurry.stabOfP Middle.M4.PB true ds)) = true) :
    srcProgB (wrapDs (Middle.M4.Uncurry.uncurryDsP Middle.M4.PB true ds)) = true := by
  simp only [srcProgB, List.all_eq_true] at h ⊢
  simp only [List.all_eq_true] at hs hsp
  intro x hx
  simp only [wrapDs, Middle.M4.Uncurry.uncurryDsP, Array.toList_append, Array.toList_map,
    List.map_append, List.mem_append, List.mem_map] at hx
  rcases hx with (⟨y, ⟨d, hd, rfl⟩, rfl⟩ | ⟨y, ⟨d, hd, rfl⟩, rfl⟩) | hx
  · have h1 := h _ (Middle.Known.Wf.mem_wrapDs_left hd)
    have h2 := hs d hd
    cases hv : d.value with
    | extern e => simp [wrapDecl, trDecl, hv]
    | code b =>
      simp only [wrapDecl, trDecl, hv] at h1 ⊢
      simp only [selfOKS, hv, Bool.not_eq_true'] at h2
      exact srcB_tr _ _ d.name _ b (Nat.lt_succ_self _) List.nil List.nil (ujok_nil _) h2 h1
  · have h2 := hsp d hd
    simp only [specDecls, List.mem_filterMap, Option.map_eq_some_iff] at hd
    obtain ⟨e, he, d0, hd0, rfl⟩ := hd
    have hfd : ds.toList.find? (fun x => x.name == e.1) = some d0 :=
      (Middle.Uncurry.Wf.decl?_PU ds e.1).symm.trans hd0
    have h1 := h _ (Middle.Known.Wf.mem_wrapDs_left (List.mem_of_find?_eq_some hfd))
    cases hv : d0.value with
    | extern x => simp [wrapDecl, trDecl, specDecl0, hv]
    | code b =>
      simp only [wrapDecl, trDecl, specDecl0, hv] at h1 ⊢
      obtain ⟨s, h2⟩ := selfOKS2_bad (c := specBody d0 e.2.1 e.2.2 b) h2 (by simp [specDecl0, hv])
      simp only [specBody, trC, wrapC] at h2 ⊢
      simp only [badHitC, Bool.or_eq_false_iff] at h2
      unfold SrcCheck.srcB
      simp only [Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, srcB_tr _ _ _ _ b (Nat.lt_succ_self _) _ List.nil (ujok_nil _) h2.2 h1⟩
      · simp [trLV, wrapLV, SrcCheck.letB, SrcCheck.argsB]
      · simp
  · exact h _ (List.mem_append_right _ (by simpa using hx))

end Middle.Uncurry.WfC
