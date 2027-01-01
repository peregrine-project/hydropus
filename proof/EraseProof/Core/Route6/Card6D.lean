import EraseProof.Core.Route6.Card6V

/-!
# The recursor step at route 6's shape, for the traversal's dispatch

`Steps.Route6Step` (`StepsRecApp.lean`) is the traversal's step at a head in route 6's shape
(`RecRoute6`), which the traversal's recursor step dispatches to; `route6Step` proves it from
`visitApp_recV6RV` with the fragment test's check (field `r6` of `CoreEnv`) and the view's
agreement (field `hview`). `Steps.stepsB_rec` is the resulting recursor step of the traversal.

Counterpart: none (route 6 has none; MetaRocq has no recursors).
-/

open Lean Erasure EraseProof

namespace Middle.Feat.BrecOn

/-- **`Route6Step` holds.** -/
theorem route6Step : Steps.Route6Step := by
  intro ζ E B P decls view cfg fuel e c us rv hG ih hfn hci hca hrv h6 lps n Γ Δ S t st st' tc ps
    ps' r hctx hsc hocc hmf hnp hrfA hok he ht hrun
  obtain ⟨T, ivs, cvs, hRn, hT, hblk, hsh, hsc'⟩ := h6
  rw [Bool.and_eq_true] at hsh
  have hrfV : RecInFragmentV cfg decls rv :=
    .inr ⟨T, ivs, cvs, hRn, hT, hblk, by rw [← recShapeGenE_eq]; exact hsh.1,
      by rw [← noRecCtorE_eq]; exact hsh.2, hsc'⟩
  -- the head occurs in the term and is no fix variable, so it is in the scope
  obtain ⟨ι, η, s, os, hB, -⟩ := hG.prog.lookup_recr
    (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hrv)
  have hoc : Steps.OccursAt c us e := by
    have : ∀ x : Lean.Expr, x.getAppFn = .const c us → Steps.OccursAt c us x := by
      intro x
      induction x with
      | app f a ih _ => exact fun h => .inl (ih h)
      | const _ _ => intro h; cases h; exact ⟨rfl, rfl⟩
      | _ => intro h; cases h
    exact this e hfn
  have hS : S c := (hocc c us hoc).1 (by
    cases hy : (tc.fixvars.bind fun m => m[c]?) with
    | none => rfl
    | some y => exact nomatch (hctx.fixvars c y hy).1 _ hB)
  obtain ⟨-, -, -, h6⟩ := hsc c hS
  exact visitApp_recV6RV hG ih hfn hci hca hrv hctx hsc hocc hmf hnp hrfV hrfA hG.hview (h6 rv hrv) hok
    he ht hrun

end Middle.Feat.BrecOn

namespace EraseProof.Steps

/-- **The recursor step**: `stepsB_recOf` with `route6Step` (an application or a constant whose
head is a recursor of the fragment, the old shapes or route 6's). -/
theorem stepsB_rec {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {fuel : Nat} {e : Expr}
    {c : Name} {us : List Level} {rv : RecursorVal}
    (hG : CoreEnv E B P decls view cfg) (ih : StepIH E B view cfg decls fuel)
    (hfn : e.getAppFn = .const c us) (hci : casesInfo? decls c = none)
    (hca : ctorArity? decls c = none) (hrv : findDecl decls c = some (.recInfo rv)) :
    ExprSpec E B view cfg decls (fuel + 1) e :=
  stepsB_recOf Middle.Feat.BrecOn.route6Step hG ih hfn hci hca hrv

end EraseProof.Steps
