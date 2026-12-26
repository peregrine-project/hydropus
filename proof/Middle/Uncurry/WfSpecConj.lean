import Middle.Uncurry.WfSpecShape

/-!
# Two conjuncts of `WfPure` after specialization (P3)

`arB_spec`: the arity bound of the output, since a specialized global has the parameters of its
`g₂`. `sigBP_spec`: the entry's signature, since under `specNamesB` the entry's name is not a
specialized name (`specName_fresh`).

Counterpart: none (CertiRocq has no check of the code generator's fragment).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Proof PureVeir.Compiler PureVeir.Impure E2E.NatW
open Middle.Known.Wf (decl?_wrapDs)

namespace Middle.Uncurry.WfC

open Middle.Uncurry Middle.M4.Uncurry

theorem params_wrapDecl (d : Decl .impure) : (wrapDecl d).params = d.params := by
  cases hv : d.value <;> simp [wrapDecl, hv]

theorem params_trDecl (P : LcnfProof.Impure.IProg) (S : STab) (d : Decl .impure) :
    (trDecl P S d).params = d.params := by
  cases hv : d.value <;> simp [trDecl, hv]

theorem params_specDecl0 (d : Decl .impure) (i : Nat) (h : Name) :
    (specDecl0 d i h).params = d.params := by
  cases hv : d.value <;> simp [specDecl0, hv]

/-- **The arity bound after specialization.** -/
theorem arB_spec {ds : Array (Decl .impure)} (h : arB (wrapDs ds) = true) :
    arB (wrapDs (uncurryDsP Middle.M4.PB true ds)) = true := by
  simp only [arB, List.all_eq_true, decide_eq_true_eq] at h ⊢
  intro x hx
  simp only [wrapDs, uncurryDsP, Array.toList_append, Array.toList_map, List.toList_toArray,
    List.map_append, List.mem_append, List.mem_map] at hx
  rcases hx with (⟨y, ⟨z, hz, rfl⟩, rfl⟩ | ⟨y, ⟨z, hz, rfl⟩, rfl⟩) | hx
  · rw [params_wrapDecl, params_trDecl, ← params_wrapDecl]
    exact h _ (List.mem_append_left _ (List.mem_map_of_mem hz))
  · rw [params_wrapDecl, params_trDecl]
    simp only [specDecls, List.mem_filterMap, Option.map_eq_some_iff] at hz
    obtain ⟨e, -, d, hd, rfl⟩ := hz
    rw [params_specDecl0, ← params_wrapDecl]
    have hfd : ds.toList.find? (fun x => x.name == e.1) = some d :=
      (Middle.Uncurry.Wf.decl?_PU ds e.1).symm.trans hd
    exact h _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hfd)))
  · exact h _ (List.mem_append_right _ (by simpa using hx))

/-- **The entry's signature after specialization.** -/
theorem sigBP_spec {ds : Array (Decl .impure)} (hn : WfS.specNamesB ds = true)
    (h : E2E.NatE2E.sigBP (wrapDs ds) = true) :
    E2E.NatE2E.sigBP (wrapDs (uncurryDsP Middle.M4.PB true ds)) = true := by
  unfold E2E.NatE2E.sigBP at h ⊢
  rw [decl?_wrapDs_spec]
  rw [decl?_wrapDs] at h
  cases e : ds.toList.find? (fun d => d.name == LcnfProof.PassB.mainName) with
  | some d =>
    rw [e] at h
    simp only [Option.map_some, Option.some_or] at h ⊢
    cases hv : d.value <;> simp_all [wrapDecl, trDecl]
  | none =>
    rw [e] at h
    simp only [Option.map_none, Option.none_or] at h ⊢
    cases hw : (goodW.map wrapper).find? (fun d => d.name == LcnfProof.PassB.mainName) with
    | none => rw [hw] at h; cases h
    | some d =>
      have hd : d ∈ wrapDs ds := List.mem_append_right _ (List.mem_of_find?_eq_some hw)
      have hdn : d.name = LcnfProof.PassB.mainName := by simpa using List.find?_some hw
      rw [specFind_none (fun e he heq => (specName_fresh hn he).1 d hd (hdn.trans heq.symm))]
      simpa [hw] using h

end Middle.Uncurry.WfC
