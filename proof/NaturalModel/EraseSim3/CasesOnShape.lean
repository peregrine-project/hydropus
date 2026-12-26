import NaturalModel.EraseSim3.CasesRec

/-!
# The shape of a recognized `casesOn`

`casesInfo?` (`LeanToLambdaBox/Erasure/Pure.lean:107`) recognizes `T.casesOn` by the shape of its
value (that of `Lean.mkCasesOn`): `D` λs around `T.rec` applied to bound variables (parameters,
motive, indices, major) and to the minors `fun fs ihs => mᵢ fs`. `casesInfo_spec` extracts this
shape; `casesInfo_none_of_rec`: a recursor is not a recognized `casesOn`.
-/

namespace NaturalModel.EraseSim3

open Lean Erasure EraseProof

/-- A recursor is not a recognized `casesOn`. -/
theorem casesInfo_none_of_rec {decls : List ConstantInfo} {c : Name} {rv : RecursorVal}
    (h : findConst decls c = some (.recInfo rv)) : casesInfo? decls c = none := by
  unfold casesInfo?
  split
  · rw [h]
  · rfl

theorem isBVarAt_iff (args : List Expr) (i m : Nat) : isBVarAt args i m = true ↔ args[i]? = some (.bvar m) := by
  unfold isBVarAt
  split
  · rename_i j hj; rw [hj]; simp
  · rename_i hn
    constructor
    · intro h; cases h
    · intro h; exact absurd h (hn m)

/-- **The shape of a recognized `casesOn`.** -/
theorem casesInfo_spec {decls : List ConstantInfo} {n : Name} {ci : Lean.CasesInfo}
    (h : casesInfo? decls n = some ci) :
    ∃ T d I R body, n = .str T "casesOn" ∧ findConst decls n = some (.defnInfo d) ∧
      findConst decls T = some (.inductInfo I) ∧ findConst decls (mkRecName T) = some (.recInfo R) ∧
      peelLams (I.numParams + 1 + I.numIndices + 1 + I.ctors.length) d.value = some body ∧
      isConstAt (spine body).1 R.name R.levelParams = true ∧
      (spine body).2.length = R.numParams + R.numMotives + R.numMinors + R.numIndices + 1 ∧
      d.levelParams = R.levelParams ∧
      (∀ i, i < I.numParams → (spine body).2[i]? =
        some (.bvar (I.numParams + 1 + I.numIndices + 1 + I.ctors.length - 1 - i))) ∧
      (∀ i, i < I.numIndices → (spine body).2[I.numParams + R.numMotives + R.numMinors + i]? =
        some (.bvar (I.numParams + 1 + I.numIndices + 1 + I.ctors.length - 1 - (I.numParams + 1 + i)))) ∧
      (spine body).2[I.numParams + R.numMotives + R.numMinors + I.numIndices]? =
        some (.bvar (I.numParams + 1 + I.numIndices + 1 + I.ctors.length - 1 -
          (I.numParams + 1 + I.numIndices))) := by
  unfold casesInfo? at h
  split at h
  · rename_i T
    split at h
    · rename_i d I R hd hI hR
      dsimp only at h
      split at h
      · rename_i j body alts before hj hb ha hbf
        split at h
        · rename_i hok
          simp only [Bool.and_eq_true, beq_iff_eq] at hok
          refine ⟨T, d, I, R, body, rfl, hd, hI, hR, hb, hok.1.1.1.1.1.1.2, hok.1.1.1.1.1.2,
            hok.1.1.1.1.1.1.1.1.1.2, fun i hi => ?_, fun i hi => ?_, (isBVarAt_iff _ _ _).mp hok.2⟩
          · exact (isBVarAt_iff _ _ _).mp (List.all_eq_true.mp hok.1.1.1.1.2 i (List.mem_range.mpr hi))
          · exact (isBVarAt_iff _ _ _).mp (List.all_eq_true.mp hok.1.2 i (List.mem_range.mpr hi))
        · cases h
      · cases h
    · cases h
  · cases h

end NaturalModel.EraseSim3
