import Middle.Uncurry.WfSpecSrc

/-!
# `InFragment` after specialization, from the specialized declarations (P3)

`inFragment_spec`: the emitter's fragment check of `uncurryDsP PB true ds` at any runtime context,
from the source's, under `specNamesB`, `selfOKS` on the source declarations and object
signatures of the table's `g₂`, given the check of the translated specialized declarations
(`hspD`, the one open part of P3). The translated source declarations and the
wrappers are checked by `declB_trC`.

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (mem_wrapDs_left mem_wrapDs_right wrapDecl_wrapper)
open Middle.Uncurry.Wf (PU hrn_unc goodW_ne_wname)

namespace Middle.Uncurry.WfC

open Middle.Uncurry Middle.M4.Uncurry

theorem trDecl_wrapperS (P : LcnfProof.Impure.IProg) (S : STab) (g : Name) :
    trDecl P S (wrapper g) = wrapper g := by
  unfold wrapper; split <;> rfl

theorem selfOKS_wrapper (P : LcnfProof.Impure.IProg) (S : STab) {g : Name} (hg : g ∈ goodW) :
    selfOKS P S (wrapper g) = true := by
  have hne := goodW_ne_wname g hg
  unfold wrapper
  split <;> simp [selfOKS, LcnfProof.PassB.mkDecl, wrapBody, wrapBodyB, badHitC, badHitLV, hne,
    badHitAs, badHitAl, badHitA, boolAlt]

/-- **`InFragment` after specialization**, given the specialized declarations' check. -/
theorem inFragment_spec {ds : Array (Decl .impure)} (hw : wcheck ds = true)
    (hnm : WfS.specNamesB ds = true)
    (hs : ds.toList.all (selfOKS (PU ds) (stabOfP Middle.M4.PB true ds)) = true)
    (hsrc : ∀ e ∈ stabOfP Middle.M4.PB true ds,
      ∃ dd, objSigB (IProg.ofDeclsP (wrapDs ds)) e.1 = some dd)
    (R : RtCtx) (h : InFragment R (IProg.ofDeclsP (wrapDs ds)) (wrapDs ds) = true)
    (hspD : ∀ x ∈ specDecls (PU ds) (stabOfP Middle.M4.PB true ds),
      declB R (IProg.ofDeclsP (wrapDs (uncurryDsP Middle.M4.PB true ds)))
        (wrapDecl (trDecl (PU ds) (stabOfP Middle.M4.PB true ds) x)) = true) :
    InFragment R (IProg.ofDeclsP (wrapDs (uncurryDsP Middle.M4.PB true ds)))
      (wrapDs (uncurryDsP Middle.M4.PB true ds)) = true := by
  have hW1 := hW1S (S := stabOfP Middle.M4.PB true ds) h
  have hW2 := hW2S (S := stabOfP Middle.M4.PB true ds) h
  have hS := hS_spec hnm hsrc
  have hPg := pgSub_spec hnm
  have h' := h
  simp only [InFragment, List.all_eq_true] at h' ⊢
  simp only [List.all_eq_true] at hs
  intro x hx
  simp only [wrapDs, uncurryDsP, Array.toList_append, Array.toList_map,
    List.toList_toArray, List.map_append, List.mem_append, List.mem_map] at hx
  rcases hx with (⟨y, ⟨d, hd, rfl⟩, rfl⟩ | ⟨y, ⟨d, hd, rfl⟩, rfl⟩) | ⟨g, hg, rfl⟩
  · exact declB_trC _ _ hPg (hrn_unc hw) hW1 hW2 hS d (hs d hd) (h' _ (mem_wrapDs_left hd))
  · exact hspD d hd
  · have := declB_trC (R := R) (PU ds) (stabOfP Middle.M4.PB true ds) hPg (hrn_unc hw) hW1 hW2 hS
      (wrapper g) (selfOKS_wrapper _ _ hg)
      (by rw [wrapDecl_wrapper]; exact h' _ (mem_wrapDs_right ds hg))
    rwa [trDecl_wrapperS, wrapDecl_wrapper] at this

end Middle.Uncurry.WfC
