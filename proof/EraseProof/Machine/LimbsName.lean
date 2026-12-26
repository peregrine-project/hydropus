import LeanToLambdaBox.Erasure

/-!
# The eraser names no binder `limbs`

`Erasure.binderNameOf` maps a binder named `limbs` to `.anon`, as it maps names that are not
printable ASCII. In λ□, `limbs` is the binder of the encoding of a large number (`encLit?`). So no
λ□ λ that the eraser builds from a source binder is such an encoding, and λ□'s β-rule applies to it.

Counterpart: none (MetaRocq's λ□ has no number encodings).
-/

open Lean Erasure

namespace EraseProof.Machine

/-- **No source binder is named `limbs` in λ□.** -/
theorem binderNameOf_ne_limbs (x : Name) : binderNameOf x ≠ .named "limbs" := by
  unfold binderNameOf
  dsimp only
  split
  · rename_i h
    intro heq
    injection heq with heq
    simp [heq] at h
  · exact fun h => nomatch h

end EraseProof.Machine
