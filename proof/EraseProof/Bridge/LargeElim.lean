import EraseProof.Spec
import EraseProof.Metatheory.Syntax

/-!
# Lean's large elimination and Metalean's

`LeanLargeElim`, the rule by which Lean's kernel gives a recursor a motive universe, implies
Metalean's `Inductive.LargeElim`, and both are invariant under signature morphisms.
-/

namespace EraseProof

variable {ζ ζ₁ ζ₂ : Metalean.Sigs} {ι : Metalean.IndSig} {ℓ : Nat}

/-- A block that eliminates into every sort by Lean's rule does so by Metalean's
(`Inductive.LargeElim`, `ML Syntax/Inductive/LargeElimination.lean:32`): the two are the same
rule, up to the order of the disjuncts. -/
theorem LeanLargeElim.toLargeElim {I : Metalean.Inductive ζ ι} (h : LeanLargeElim I) :
    I.LargeElim :=
  h.elim Or.inr Or.inl

/-- Lean's large elimination is invariant under signature morphisms (as `Inductive.largeElim_map`,
`ML Syntax/Inductive/LargeElimination.lean:89`). -/
theorem leanLargeElim_map (I : Metalean.Inductive ζ₁ ι) (pre : ζ₁ ⟶ ζ₂) :
    LeanLargeElim (I.map pre) ↔ LeanLargeElim I := by
  simp only [LeanLargeElim, Metalean.Inductive.subsingleton_map]
  exact Iff.rfl

/-- A block that eliminates into every sort by Lean's rule, at a level instance whose value is
zero at some assignment, is a subsingleton (`Inductive.Subsingleton`): one constructor per sort, no
recursive field, and every ordinary field's level at most the block's, so of value zero at that
assignment (`Subsingleton.field_eval_zero`). Counterpart: the renovated Lean kernel's large
elimination rule (lean4#14977, lean4#13851); upstream's `LargeElim.subsingleton`. -/
theorem LeanLargeElim.singleton_of_eval_zero {I : Metalean.Inductive ζ ι} (h : LeanLargeElim I)
    (ls : Fin ι.nlevels → Metalean.Level ℓ) {ν : Metalean.Param ℓ → Nat}
    (hzero : (I.level{ls}).eval ν = 0) {s : Fin ι.nsorts} (c : Fin (ι.nctors s)) :
    ι.nctors s = 1 ∧ I.Subsingleton := by
  have hs := h.toLargeElim.subsingleton (ls := ls) hzero
  exact ⟨hs.nctors_eq_one c, hs⟩

end EraseProof
