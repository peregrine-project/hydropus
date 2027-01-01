import Middle.Inline.Arity.Pass
import Middle.Inline.Hyd.Fast.Passes
import Middle.Inline.Pass.Basic

/-!
# The pass `arity`

A function that first matches and then returns a function gets a version with all parameters (`Middle/Inline/Arity`). Its call becomes a partial application of the version, which the
other passes know. The pass has a simulation of its own (`Arity.sim`), for every table that passes `Arity.okTable`.
-/

open Lean Lean.Compiler.LCNF
open LcnfProof.Impure
open Middle.M4 (progP natPrimsB_num PB)
open LcnfProof.PassB (mainName)

namespace Middle.Inline.Passes

/-- The versions with all parameters, for every table: `Arity.sim` relates the values of `main`, and the calls of related closures. -/
theorem keeps_arWith (T : Arity.Table) (ds : Ds) : Keeps ds (Arity.arWith T (progP PB ds) ds) := by
  unfold Arity.arWith
  split
  · rename_i hok
    obtain ⟨h1, -, h3⟩ := Arity.okTable_ok hok
    have hT : Arity.TabOK T PB ds := ⟨h1, h3⟩
    refine SimBy.keeps (R := Arity.WA T PB ds) ⟨fun k v h => ?_, fun k _ _ _ _ _ hf hx h =>
      (Arity.sim hT natPrimsB_num k).2.2.2 _ _ _ _ _ hf (.cons hx .nil) h, .num, fun _ _ h => h.num_inv Arity.ar_onlyPap⟩
    unfold evalDecl at h
    cases hd : (progP PB ds).decl? LcnfProof.PassB.mainName with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      simp only at h
      cases hv : d.value with
      | extern _ => rw [hv] at h; cases h
      | code b =>
        rw [hv] at h
        simp only at h
        have hd' := Arity.decl?_some (T := T) hd
        split at h
        · rename_i he
          obtain ⟨m, w', e, hw⟩ := (Arity.sim hT natPrimsB_num k).1 _ _ b _ (Arity.EnvW.nil _) h
          refine ⟨m, w', ?_, hw⟩
          simp only [evalDecl, hd', Arity.arDecl, hv]
          rw [ite_eq_left he]
          exact e
        · rename_i he
          cases h
          refine ⟨1, .pap LcnfProof.PassB.mainName List.nil, ?_, .pap .nil (.same _ _)⟩
          simp only [evalDecl, hd', Arity.arDecl, hv]
          rw [ite_eq_right he]
  · exact .refl ds

theorem keeps_arDs (K : Keep) (n : Nat) (root : Name) (ds : Ds) : Keeps ds (Arity.arDs K n root PB ds) := by
  unfold Arity.arDs
  dsimp only
  split
  · exact .refl ds
  · exact keeps_arWith _ ds

/-- **The pass `arity`**, with `n` versions at most. -/
def arity (n : Nat := ({} : Spec.Opts).maxCopies) : Pass :=
  .pure "arity" "A function that matches first and then returns a function gets a version with all parameters." (fun K => Arity.arDs K n mainName PB)
    (fun K => keeps_arDs K n mainName) (grow := { extra := n }) (size := fun K ds => by simpa [Grow.at] using Arity.arDs_size K n mainName PB ds)

end Middle.Inline.Passes
