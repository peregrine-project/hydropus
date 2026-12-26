import EraseProof.Core.Route6.Card5H

/-!
# Route 6's condition on the closure with the view's recursors

A27: checking route 6's field condition on the closure alone (`route6ClosureE`) refuses programs
whose field type's recursor the closure lacks (a field `Sum Bool Bool` reads `Sum.rec` through
`CtorNoRecL`), so the fragment test's completeness would fail. `Erasure.route6ViewE` reads the
field condition on the closure extended by the recursors of its inductive types found through the
view (`Erasure.viewRecsE`, the proof side's `viewRecs`).

* `viewRecsE_eq`, `route6ViewE_sound`: at every recursor of the closure in route 6's shape and
  outside the existing shapes, `CtorSortFieldsL` at the program, under `ViewAgrees view P`.
* `visitApp_recV6RV`: the traversal's recursor step at a head of `RecInFragmentV` from the
  eraser's Boolean `route6ViewE oldShapes view decls`, the form of the dispatch.

Counterpart: none (route 6 has none; MetaRocq has no recursors).
-/

open Lean Erasure EraseProof
open Metalean (Defeq EnvWF Head)

namespace Middle.Feat.BrecOn

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

theorem viewRecsE_eq (view : EnvView) (decls : List ConstantInfo) :
    viewRecsE view decls = viewRecs view decls := rfl

/-- **Soundness of `route6ViewE`**: the hypothesis of `visitApp_recV6E` at every recursor of the
closure, from the eraser's Boolean on the closure and the view (`ctorSortFieldsE_eq`,
`ctorSortFieldsB_sound`, `ctorSortFieldsL_mono` with `subEnv_viewRecs`). -/
theorem route6ViewE_sound (henv : ProgEnv P ζ E B) (hview : ViewAgrees view P)
    (hsub : SubEnv decls P) (h : route6ViewE oldShapes view decls = true) {c : Name}
    {rv : RecursorVal} (hrv : findDecl decls c = some (.recInfo rv)) :
    ∀ (T : Name) (ivs : List InductiveVal) (cvs : List ConstructorVal),
      rv.name = mkRecName T → T ∈ rv.all →
      EvalEnv.recBlock? ⟨decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs) →
      StepsG.recShapeGenInFragment rv ivs cvs = true → noRecCtorB rv ivs cvs = true →
      recStaysConstant cfg.nat rv ivs cvs = false → ¬ RecInFragment cfg decls rv →
      CtorSortFieldsL P rv ivs cvs := by
  intro T ivs cvs hRn hT hblk hsh hnr hsc hnin
  have hold : oldShapes rv ivs cvs = false := by
    cases ho : oldShapes rv ivs cvs
    · rfl
    · exact absurd ⟨T, ivs, cvs, hRn, hT, hblk, ho, hsc⟩ hnin
  have h1 := List.all_eq_true.1 h _ (findDecl_eq_some hrv).1
  simp only [recBlockE_eq, hblk] at h1
  simp only [hold, recShapeGenE_eq, noRecCtorE_eq, hsh, hnr, Bool.and_self, Bool.not_true,
    Bool.or_false, Bool.false_or] at h1
  rw [ctorSortFieldsE_eq, viewRecsE_eq] at h1
  have hblk' : EvalEnv.recBlock?
      ⟨decls ++ viewRecs view decls, fun _ => false, fun _ => none⟩ rv = some (ivs, cvs) :=
    Extend.recBlock?_sub (subEnv_append_left hsub _) hblk
  exact ctorSortFieldsL_mono (σ := ⟨decls ++ viewRecs view decls, fun _ => false, fun _ => none⟩)
    (subEnv_viewRecs henv hview hsub) hblk' (ctorSortFieldsB_sound h1)

/-- **`route6ViewE` holds on a list without recursors of route 6's shape outside the old
shapes** (the completeness direction at the old fragment, A27): the check reads only the
recursors of route 6's shape that the old shapes do not admit. -/
theorem route6ViewE_of_noRoute6 {old : RecursorVal → List InductiveVal → List ConstructorVal → Bool}
    {view : EnvView} {D : List ConstantInfo}
    (h : ∀ rv, ConstantInfo.recInfo rv ∈ D → ∀ ivs cvs, recBlockE D rv = some (ivs, cvs) →
      old rv ivs cvs = true ∨ (recShapeGenE rv ivs cvs && noRecCtorE rv ivs cvs) = false) :
    route6ViewE old view D = true := by
  unfold route6ViewE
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

section Trav

open EraseProof.Steps EraseProof.RecFix EraseProof.MutFrag EraseProof.TravFrame

/-- **The recursor step at a head of `RecInFragmentV` from the eraser's Boolean on the closure and
the view** (`visitApp_recV6E` with `route6ViewE_sound`): the form of the dispatch once
`collectDeps` checks `route6ViewE oldShapes view` and `declExclusion` admits route 6's shape
(A27's corrected design). -/
theorem visitApp_recV6RV (hG : CoreEnv E B P decls view cfg) {fuel : Nat}
    (ih : StepIH E B view cfg decls fuel) {e : Lean.Expr} {c : Name} {us : List Level}
    {rv : RecursorVal} (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hrv : findDecl decls c = some (.recInfo rv))
    {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {S : Name → Prop} {t : Metalean.Expr ζ lps.length n} {st st' : ErasureState} {tc : TravCtx}
    {ps ps' : PureState} {r : LBTerm}
    (hctx : CtxOK E B lps Γ Δ cfg tc ps) (hsc : ScopeOK view cfg decls S)
    (hocc : ∀ d ls, OccursAt d ls e → InScope tc lps S d ls) (hmf : MachineFree cfg e)
    (hnp : NatPlain cfg e)
    (hrfV : RecInFragmentV cfg decls rv) (hrfA : ∀ a ∈ spineArgs e, RecShaped cfg decls a)
    (hview : ViewAgrees view P) (hC : route6ViewE oldShapes view decls = true)
    (hok : StateOK E B (evalEnvOf view cfg decls) st)
    (he : TrM E B lps Γ Δ e t) (ht : ∃ T, E[Γ] ⊢ t : T)
    (hrun : (visitApp (m := PureM) fuel e).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    Erases E B lps (evalEnvOf view cfg decls) Γ Δ e r ∧
      ErasesDeps E B (evalEnvOf view cfg decls) st'.gdecls r ∧
      Grows E B (evalEnvOf view cfg decls) S st st' ps ps' :=
  visitApp_recV6E hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hrfV hrfA
    (route6ViewE_sound hG.prog hview hG.sub hC hrv) hok he ht hrun

end Trav

end Middle.Feat.BrecOn
