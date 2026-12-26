import Middle.EmitWf.Prims
import LcnfProof.PassBN.WNames2

/-!
# The name side of `primsB`

`primsB ds` (`Middle/EmitWf/Prims.lean`) has three clauses on the translated declarations `wrapDs ds`:
every `fap` and `pap` target has an `okName` (its mangled name is not that of a builtin of `specPrims`
outside `goodW`), the entry `mainName` has an `okName`, and no companion symbol (the mangled name of a
declaration followed by `._clo`) is the mangled name of such a builtin. This module proves the clauses that concern names:

* `okName_of_shapeN`: every name of pass B's classes (`ShapeN`: lifted, constant, wrapper,
  `mainName`, `boxName`, the wrappers of `goodW`) has an `okName`, by the eight-character
  prefixes of `WNames2.lean` (`ne_of_bad`, `bad_spec`);
* `okName_goodW`: every builtin of `goodW` has an `okName` (kernel);
* `badM_clo`: no symbol `x ++ "._clo"` lies in `badM`;
* `primsB_of_calls`: `primsB ds` from the call clause alone;
* `shapeN_wrapDs_passBOut`: the names of `wrapDs out.decls` for pass B's output are of the
  classes `ShapeN` (no hypothesis on the program).

The call clause is proved in `PrimsD.lean` (`primsB_of_wfPure_noTag`) and `PassBNoTag.lean`
(`primsB_m4Ds_passBOut`).

Counterpart: none (CertiRocq's back end has no table of runtime builtins).
-/

open Lean Lean.Compiler.LCNF
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open LcnfProof.PassB.N.WfB Middle.EmitWf

namespace Middle.ComposeK

/-- The elements of `badM` are the mangled names of builtins of `specPrims`. -/
theorem mem_badM {b : String} (h : b ∈ badM) :
    ∃ g ∈ specPrims, b = String.ofList (S g) := by
  simp only [badM, List.mem_map, List.mem_filter] at h
  obtain ⟨g, ⟨hg, -⟩, rfl⟩ := h
  exact ⟨g, hg, mangle_nameStr g⟩

/-- **A name of pass B's classes has an `okName`.** -/
theorem okName_of_shapeN {lenv : GlobalDeclarations} {n : Name}
    (h : LcnfProof.PassB.N.WfB.ShapeN lenv n) : okName n = true := by
  unfold okName
  rw [Bool.not_eq_true']
  by_contra hc
  rw [Bool.not_eq_false, List.contains_iff_mem] at hc
  obtain ⟨g, hg, e⟩ := mem_badM hc
  rw [mangle_nameStr] at e
  exact (ne_of_bad h (bad_spec g hg).1).1 (ofList_inj e)

/-- The builtins of `goodW` have an `okName` (kernel). -/
theorem okName_goodW : ∀ g ∈ goodW, okName g = true := by
  decide +kernel

/-- The entry has an `okName`. -/
theorem okName_main : okName LcnfProof.PassB.mainName = true := by
  decide +kernel

/-- No element of `badM` ends with `._clo` (kernel). -/
theorem badM_no_clo : badM.all (fun b => !("._clo".toList.isSuffixOf b.toList)) = true := by
  decide +kernel

/-- **No companion symbol is in `badM`.** -/
theorem badM_clo (x : String) : badM.contains (x ++ "._clo") = false := by
  rw [Bool.eq_false_iff]
  intro hc
  rw [List.contains_iff_mem] at hc
  have h := List.all_eq_true.mp badM_no_clo _ hc
  rw [Bool.not_eq_true', Bool.eq_false_iff] at h
  apply h
  rw [String.toList_append]
  exact List.isSuffixOf_iff_suffix.mpr (List.suffix_append _ _)

/-- **`primsB` from the call clause**: the entry and companion clauses hold for every program. -/
theorem primsB_of_calls {ds : Array (Decl .impure)}
    (h : ∀ d ∈ wrapDs ds, ∀ b, d.value = .code b → callsB okName b = true) : primsB ds = true := by
  unfold primsB
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun d hd => ?_, okName_main⟩, fun d _ => ?_⟩
  swap
  · have := badM_clo (mangle (nameStr d.name))
    simpa using this
  split
  · rename_i b hb
    exact h d hd b hb
  · rfl

/-- **The names of pass B's translated output are of pass B's classes** (no hypothesis on the
program). -/
theorem shapeN_wrapDs_passBOut {lenv : GlobalDeclarations} {t : LBTerm}
    {out : LcnfProof.PassB.PassBOut} (hout : LcnfProof.PassB.N.passBOut lenv t = .ok out) :
    ∀ d ∈ wrapDs out.decls, LcnfProof.PassB.N.WfB.ShapeN lenv d.name := by
  obtain ⟨s, hrun, rfl⟩ := LcnfProof.PassB.N.passBOut_inv hout
  have hN : StN lenv s :=
    ((LcnfProof.PassB.N.WfB.compileProgramM_nm t).run _ _ _ hrun (fun d hd => by simp at hd)).1
  intro d hd
  simp only [wrapDs, List.mem_append, List.mem_map] at hd
  rcases hd with ⟨d0, hd0, rfl⟩ | ⟨g, hg, rfl⟩
  · exact hN d0 hd0
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨g, hg, rfl⟩))))))

/-- **The declared names of pass B's translated output have an `okName`.** -/
theorem okName_wrapDs_passBOut {lenv : GlobalDeclarations} {t : LBTerm}
    {out : LcnfProof.PassB.PassBOut} (hout : LcnfProof.PassB.N.passBOut lenv t = .ok out) :
    ∀ d ∈ wrapDs out.decls, okName d.name = true :=
  fun d hd => okName_of_shapeN (shapeN_wrapDs_passBOut hout d hd)

end Middle.ComposeK
