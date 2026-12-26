import Mathlib.Data.Fintype.Shrink
import Mathlib.Data.W.Cardinal
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# Mathlib's modules under the bridge's proofs

The proofs of the bridge call `simp` and `omega` with Mathlib's simp set of these modules (ordered
algebra on `Nat` and `Fin`, cardinals, ZFC sets); every module of the bridge imports this one, so
that each proof elaborates with the same simp set. This file is not a module, though Mathlib is:
`allowNonModules` in the lakefile (Lean 4.37).
-/
