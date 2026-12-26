import Middle.Uncurry.WfSpecP3
import Middle.Uncurry.WfSpecSrc2

/-!
# P3 (fixpoint lifting) preserves `WfPure`

`P3_corrected2`: `WfPure ds → WfPure (uncurryDsP PB true ds)` under decidable conditions on `ds`:
the specialized names are fresh (`specNamesB`), the translation creates no refused call in the
source declarations (`selfOKS`) and in the specialized declarations (`selfOKS2`), each table entry
binds its self calls at the result representation (`specLoopB`), and no body has a store
(`noStoreDs`).

`selfOKS2` is weaker than `selfOKS`. A recursive `g₂` called through its closure parameter becomes,
in the specialized declaration `specName g₂`, a call of `specName g₂` itself (`callee`), which
`selfOKS` refuses; the code generator's check admits it when the specialized body has no self tail
call.

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (decl?_wrapDs mem_wrapDs_left mem_wrapDs_right rn_of_not_op wcheck_not_op
  noStoreC noStoreDs noStoreD inFragment_width WfPureAt wfPure_iff_at wrapDecl_wrapper)
open Middle.Uncurry.Wf (PU decl?_PU inFragment_mem hrn_unc trAs_eq_map getCode_trA)

namespace Middle.Uncurry.WfC

open Middle.Uncurry Middle.M4.Uncurry

/-- **`declB` of the translated specialized declarations** (a hypothesis of
`inFragment_spec`), from the source's `InFragment`. -/
theorem hspD_spec2 {ds : Array (Decl .impure)} (hw : wcheck ds = true)
    (hnm : WfS.specNamesB ds = true)
    (hsp : (specDecls (PU ds) (stabOfP Middle.M4.PB true ds)).all
      (selfOKS2 (PU ds) (stabOfP Middle.M4.PB true ds)) = true)
    (hl : specLoopB ds = true)
    (R : RtCtx) (h : InFragment R (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) = true) :
    ∀ x ∈ specDecls (PU ds) (stabOfP Middle.M4.PB true ds),
      declB R (IProg.ofDeclsP (wrapDs (uncurryDsP Middle.M4.PB true ds)))
        (wrapDecl (trDecl (PU ds) (stabOfP Middle.M4.PB true ds) x)) = true := by
  have hsrc : ∀ e ∈ stabOfP Middle.M4.PB true ds,
      ∃ dd, objSigB (IProg.ofDeclsP (wrapDs ds)) e.1 = some dd := by
    intro e he
    have := (tab_sig h he).1
    rwa [rn_tab hw he] at this
  intro x hx
  have hxs := List.all_eq_true.mp hsp x hx
  simp only [specDecls, List.mem_filterMap, Option.map_eq_some_iff] at hx
  obtain ⟨e, he, d, hd, rfl⟩ := hx
  obtain ⟨d', hd', hdn⟩ := WfS.stab_decl he
  rw [hd] at hd'
  cases hd'
  have hfd : ds.toList.find? (fun x => x.name == e.1) = some d := (decl?_PU ds e.1).symm.trans hd
  have hdm := List.mem_of_find?_eq_some hfd
  -- the conditions of `declB_specC`
  have hdecl : (IProg.ofDeclsP (wrapDs ds)).decl? d.name = some (wrapDecl d) := by
    rw [decl?_wrapDs, hdn, hfd]; rfl
  have hobj : ∃ dd, objSigB (IProg.ofDeclsP (wrapDs ds)) d.name = some dd := by
    rw [hdn]; exact hsrc e he
  have hi : e.2.1 < d.params.size := by
    have hv := (List.mem_filter.mp (by simpa [stabOfP] using he)).2
    obtain ⟨g₂, i, hh⟩ := e
    simp only [validEntry] at hv
    rw [hd] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.1.1.2
  have hfresh : fsigB (IProg.ofDeclsP (wrapDs ds)) (specName d.name) = none := by
    obtain ⟨h1, h2⟩ := specName_fresh hnm he
    rw [hdn]
    have hnone : (IProg.ofDeclsP (wrapDs ds)).decl? (specName e.1) = none := by
      show (wrapDs ds).find? _ = none
      rw [List.find?_eq_none]
      intro y hy
      simpa using h1 y hy
    have h2' : specName e.1 ∉ specPrims := fun hm => by
      rw [List.contains_iff_mem.mpr hm] at h2; cases h2
    unfold fsigB sigB
    rw [hnone]
    simp [h2']
  have hloop : loopOKD (wrapDecl d) = true := by
    have := List.all_eq_true.mp hl e he
    simp only [hfd] at this
    exact this
  exact declB_specC2 (PU ds) (stabOfP Middle.M4.PB true ds) (pgSub_spec hnm) (hrn_unc hw)
    (hW1S h) (hW2S h) (hS_spec hnm hsrc) d e.2.1 e.2.2 hdecl hobj hi (tab_sig h he).2 hfresh hloop
    hxs (inFragment_mem h (mem_wrapDs_left hdm))

/-- **P3 keeps `WfPure`** on programs whose specialized names are fresh (`specNamesB`), whose
translation with the table creates no refused call in the source declarations (`selfOKS`) and in the
specialized declarations (the weaker condition `selfOKS2`), whose table entries bind their self
calls at the result representation (`specLoopB`), and without stores. -/
theorem P3_corrected2 (ds : Array (Decl .impure)) (h : Pipeline.Spec.WfPure ds)
    (hnm : WfS.specNamesB ds = true)
    (hs : ds.toList.all (selfOKS (PU ds) (stabOfP Middle.M4.PB true ds)) = true)
    (hsp : (specDecls (PU ds) (stabOfP Middle.M4.PB true ds)).all
      (selfOKS2 (PU ds) (stabOfP Middle.M4.PB true ds)) = true)
    (hl : specLoopB ds = true) (hst : noStoreDs ds = true) :
    Pipeline.Spec.WfPure (uncurryDsP Middle.M4.PB true ds) := by
  have h' := (wfPure_iff_at ds).mp h
  have hw := h'.wcheck
  have hsrc : ∀ e ∈ stabOfP Middle.M4.PB true ds,
      ∃ dd, objSigB (IProg.ofDeclsP (wrapDs ds)) e.1 = some dd := by
    intro e he
    have := (tab_sig h'.frag he).1
    rwa [rn_tab hw he] at this
  have hfr := inFragment_spec hw hnm hs hsrc _ h'.frag (hspD_spec2 hw hnm hsp hl _ h'.frag)
  exact (wfPure_iff_at _).mpr
    ⟨wcheck_spec2 hw hs hsp (fun e he => tab_bad hw he),
     inFragment_width (noStoreD_wrapDs_spec hst) hfr,
     srcProgB_spec2 h'.src hs hsp,
     (WfS.namesP2_spec_iff ds).mpr hnm,
     arB_spec h'.ar,
     sigBP_spec hnm h'.sig⟩

end Middle.Uncurry.WfC
