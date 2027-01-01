import Lean.Compiler.LCNF.Basic
import Std.Data.HashSet.Lemmas

/-!
# The functions that the passes leave as they are

There is one list of passes for all programs. The linking of the primitive types finds the functions of the interface by the shape of their code, so in a program with arrays
or strings these functions, and all that they call, must not change. A pass gets them as a set `K` (`Middle.Inline.Arr.keepOf`); for a program without built-in data it is empty.

* A pass that makes proposals makes them from the program without the functions of the set, `others K ds`: they are functions without code for it, so it neither copies nor
  changes them, and calls of them stay.
* A pass that rewrites every function has a flag for each function, and with the flag off the rewriting is the identity (`Same.smC_off`, `Sink.skC_off`, `Trap.trapC_off`,
  `Spec.specC_off`).

**No theorem needs a condition on the set.** With a wrong one the linking fails.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Passes

/-- The functions that every pass leaves as they are. -/
abbrev Keep := Std.HashSet Name

/-- The program without the functions of the set. -/
def others (K : Keep) (ds : Array (Decl .impure)) : Array (Decl .impure) := if K.isEmpty then ds else ds.filter fun d => !K.contains d.name

theorem others_empty (ds : Array (Decl .impure)) : others {} ds = ds := by simp [others]

theorem others_size (K : Keep) (ds : Array (Decl .impure)) : (others K ds).size ≤ ds.size := by
  unfold others
  split
  · exact Nat.le_refl _
  · exact Array.size_filter_le

end Middle.Inline.Passes
