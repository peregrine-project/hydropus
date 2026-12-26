import EraseProof.Machine.Trav.M.CasesNatSub

/-!
# The traversal on an application of a free variable

The η-expansion of a short `Nat.casesOn` spine makes its successor alternative `s` a free variable.
The erasure of the spine needs the run of `visitExpr` on `s (Nat.sub n 1)` split into the runs on
`s` and on the argument.

* `visitExpr_fvarApp_run`: `visitExpr` on `y a` for a free variable `y`, when the oracle answers
  `false`, runs `visitExpr` on `y` and on `a` and applies the results.

Counterpart: none (the `.machine` encoding of `Nat.casesOn`).
-/

open Lean Erasure EraseProof AsmNat
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface10

open EraseProof.Machine.Trav.M Steps TravFrame

section
variable {decls : List ConstantInfo} {view : EnvView}

/-- **`visitExpr` on an application of a free variable**: when the oracle
answers `false`, the run is the run on the head followed by
the run on the argument, and the result is the application. Counterpart: MetaRocq's `tApp` case of
`erases_erase` (`MR E/ErasureFunction.v:1228`). -/
theorem visitExpr_fvarApp_run {fuel : Nat} {y : FVarId} {a : Lean.Expr}
    {st st' : ErasureState} {tc : TravCtx} {ps ps' : PureState} {r : LBTerm}
    (hor : ∀ c, Pure.isErasable ⟨decls⟩ oracleFuel tc.locals (.app (.fvar y) a) = .ok c →
      c = false)
    (hrun : (visitExpr (m := PureM) fuel (.app (.fvar y) a)).runPure st tc ⟨decls, view⟩ ps =
      .ok ((r, st'), ps')) :
    ∃ f s' a' st₁ ps₁, fuel = f + 3 ∧
      (visitExpr (m := PureM) (f + 1) (.fvar y)).runPure st tc ⟨decls, view⟩ ps =
        .ok ((s', st₁), ps₁) ∧
      (visitExpr (m := PureM) f a).runPure st₁ tc ⟨decls, view⟩ ps₁ = .ok ((a', st'), ps') ∧
      r = .app s' a' := by
  cases fuel with
  | zero => rw [visitExpr] at hrun; cases hrun
  | succ f =>
  rw [visitExpr] at hrun
  rcases oracle_run hrun with ⟨hor', -, -, -⟩ | ⟨-, hrun⟩
  · cases hor _ hor'
  cases f with
  | zero => rw [visitApp] at hrun; cases hrun
  | succ f1 =>
  rw [visitApp] at hrun
  split at hrun
  · rename_i c us hc
    simp [Lean.Expr.getAppFn] at hc
  have hA : ((Lean.Expr.app (.fvar y) a).withApp fun f as =>
      (do visitAppArgs (m := PureM) f1 (← visitExpr (m := PureM) f1 f) as)) =
      (do visitAppArgs (m := PureM) f1 (← visitExpr (m := PureM) f1 (.fvar y)) #[a]) := rfl
  rw [hA, runPure_bind] at hrun
  obtain ⟨⟨⟨s', st₁⟩, ps₁⟩, hs, hrun⟩ := OracleWhnf.ok_of_bind hrun
  cases f1 with
  | zero => rw [visitAppArgs] at hrun; cases hrun
  | succ f2 =>
  rw [visitAppArgs, ← Array.foldlM_toList] at hrun
  simp only [List.foldlM_cons, List.foldlM_nil] at hrun
  rw [runPure_bind] at hrun
  obtain ⟨⟨⟨x₁, st₂⟩, ps₂⟩, h1, hrun⟩ := OracleWhnf.ok_of_bind hrun
  rw [runPure_bind] at h1
  obtain ⟨⟨⟨ta, st₃⟩, ps₃⟩, ha, h1⟩ := OracleWhnf.ok_of_bind h1
  cases h1
  cases hrun
  exact ⟨f2, s', ta, st₁, ps₁, rfl, hs, ha, rfl⟩

end

end EraseProof.Machine.Iface10
