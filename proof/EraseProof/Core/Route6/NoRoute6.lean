import LeanToLambdaBox.Erasure.Route6Test
import EraseProof.Relation.Extend

/-!
# The completeness premise of route 6's dispatch

The route-6 dispatch runs `route6ViewE oldShapesE view` on the closure in `collectDeps`. A
completeness statement needs that check on every sub-list of the program's list `decls`
(`∀ D ⊆ decls, route6ViewE oldShapesE view D`), which cannot be decided by computation. This file
gives a premise on `decls` alone (every recursor of `decls`, on its block, is in an old shape or
not in route 6's shape), its decision and the passage to every sub-list:

* `NoRoute6 old decls`: the premise; `noRoute6E old decls`, its decision (Boolean, by
  computation in a test module), with soundness `noRoute6E_sound`;
* `subEnv_of_subset`, `recBlockE_of_subset`: a sub-list `D` of a sub-environment `decls` of `P`
  reads the blocks that `decls` reads;
* `NoRoute6.route6ViewE`: `NoRoute6 old D` gives `route6ViewE old view D`;
  `route6ViewE_sub_of_noRoute6`: `NoRoute6 old decls` gives `route6ViewE old view D` for every
  sub-list `D`.

Recursors of route 6's shape outside the old shapes are not covered: the check reads
`closedConstE` and a fuel of the list's length, neither monotone towards a sub-list.
Counterpart: none (MetaRocq's erasure has no fragment test).
-/

open Lean Erasure EraseProof

namespace Middle.Feat.BrecOn

/-- **The completeness premise of the dispatch**: every recursor of `decls`, on the block `decls`
reads (`recBlockE`), is admitted by `old` or is not in route 6's shape. -/
def NoRoute6 (old : RecursorVal → List InductiveVal → List ConstructorVal → Bool)
    (decls : List ConstantInfo) : Prop :=
  ∀ rv, ConstantInfo.recInfo rv ∈ decls → ∀ ivs cvs, recBlockE decls rv = some (ivs, cvs) →
    old rv ivs cvs = true ∨ (recShapeGenE rv ivs cvs && noRecCtorE rv ivs cvs) = false

/-- The decision of `NoRoute6`. -/
def noRoute6E (old : RecursorVal → List InductiveVal → List ConstructorVal → Bool)
    (decls : List ConstantInfo) : Bool :=
  decls.all fun ci =>
    match ci with
    | .recInfo rv =>
      match recBlockE decls rv with
      | some (ivs, cvs) => old rv ivs cvs || !(recShapeGenE rv ivs cvs && noRecCtorE rv ivs cvs)
      | none => true
    | _ => true

/-- **Soundness of `noRoute6E`.** -/
theorem noRoute6E_sound {old : RecursorVal → List InductiveVal → List ConstructorVal → Bool}
    {decls : List ConstantInfo} (h : noRoute6E old decls = true) : NoRoute6 old decls := by
  intro rv hrv ivs cvs hblk
  have h1 := List.all_eq_true.1 h _ hrv
  simp only [hblk] at h1
  cases ho : old rv ivs cvs
  · rw [ho, Bool.false_or, Bool.not_eq_true'] at h1
    exact .inr h1
  · exact .inl rfl

/-- A sub-list of a sub-environment is a sub-environment of the list. -/
theorem subEnv_of_subset {decls P D : List ConstantInfo} (hsub : SubEnv decls P)
    (hD : ∀ ci ∈ D, ci ∈ decls) : SubEnv D decls := by
  intro ci hci
  have hci' := hD ci hci
  obtain ⟨ci', hf⟩ : ∃ ci', findDecl decls ci.name = some ci' := by
    unfold findDecl
    exact Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨ci, hci', by simp⟩)
  have hmem : ci' ∈ decls := List.mem_of_find?_eq_some hf
  have hname : ci'.name = ci.name := by
    have := List.find?_some hf
    simpa using this
  have h1 := hsub ci hci'
  have h2 := hsub ci' hmem
  rw [hname, h1] at h2
  rw [hf, h2]

/-- **`route6ViewE` holds on a list without recursors of route 6's shape outside `old`.** -/
theorem NoRoute6.route6ViewE {old : RecursorVal → List InductiveVal → List ConstructorVal → Bool}
    {view : EnvView} {D : List ConstantInfo} (h : NoRoute6 old D) :
    Erasure.route6ViewE old view D = true := by
  unfold Erasure.route6ViewE
  rw [List.all_eq_true]
  intro ci hci
  cases ci with
  | recInfo rv =>
    simp only
    split
    · rename_i ivs cvs hblk
      rcases h rv hci ivs cvs hblk with h1 | h1
      · rw [h1, Bool.true_or, Bool.true_or]
      · rw [h1, Bool.not_false, Bool.or_true, Bool.true_or]
    · rfl
  | _ => rfl

/-- **A sub-list reads the blocks of the list**: in a sub-list `D` of a sub-environment `decls`,
a recursor's block, when `D` has it, is the one `decls` reads. -/
theorem recBlockE_of_subset {decls P D : List ConstantInfo} (hsub : SubEnv decls P)
    (hD : ∀ ci ∈ D, ci ∈ decls) {rv : RecursorVal} {b : List InductiveVal × List ConstructorVal}
    (h : recBlockE D rv = some b) : recBlockE decls rv = some b := by
  change EvalEnv.recBlock? ⟨D, fun _ => false, fun _ => none⟩ rv = some b at h
  change EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some b
  exact Extend.recBlock?_sub (subEnv_of_subset hsub hD) h

/-- **The dispatch's completeness premise on every sub-list from `NoRoute6`**: under
`NoRoute6 old decls`, `route6ViewE old view D` holds for every sub-list `D` of `decls`. -/
theorem route6ViewE_sub_of_noRoute6
    {old : RecursorVal → List InductiveVal → List ConstructorVal → Bool} {view : EnvView}
    {decls P : List ConstantInfo} (hsub : SubEnv decls P) (h : NoRoute6 old decls) :
    ∀ D : List ConstantInfo, (∀ ci ∈ D, ci ∈ decls) → route6ViewE old view D = true := by
  intro D hD
  exact NoRoute6.route6ViewE fun rv hrv ivs cvs hblk =>
    h rv (hD _ hrv) ivs cvs (recBlockE_of_subset hsub hD hblk)

end Middle.Feat.BrecOn
