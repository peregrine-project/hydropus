import MetaleanExt.Compat.Level.Kernel
import LcnfProof.ProgModel.TrGen

/-!
# `LargeOK` computed from the blocks

`largeOf E B c` answers, for a constant `c` that `B` binds to a recursor, whether the recursor's
block eliminates into every sort (`LeanLargeElim`), by deciding it on the block of `E`;
`largeOf_ok : LargeOK E B (largeOf E B)` for every environment and name table, so `trGen` needs
no per-program oracle.
-/

open Lean

namespace EraseProof.ProgModel

variable {ζ : Metalean.Sigs}

instance {ι : Metalean.IndSig} (I : Metalean.Inductive ζ ι) : Decidable (LeanLargeElim I) := by
  unfold LeanLargeElim
  infer_instance

/-- Whether the block of a recursor eliminates into every sort, decided on the block. -/
def largeOf (E : Metalean.Env ζ) (B : Binds ζ) (c : Name) : Option Bool :=
  match B c with
  | some (.recr η _ _) => some (decide (LeanLargeElim (E.get η).block))
  | _ => none

theorem largeOf_ok (E : Metalean.Env ζ) (B : Binds ζ) : LargeOK E B (largeOf E B) := by
  intro c ι η s os hB v hv
  simp only [largeOf, hB, Option.some.injEq] at hv
  subst hv
  exact decide_eq_true_iff

end EraseProof.ProgModel
