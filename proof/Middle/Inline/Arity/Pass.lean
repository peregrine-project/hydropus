import Middle.Inline.Arity.Sim
import Middle.Inline.Arity.Table

/-!
# Functions that match first and then return a function: one step of the pass

`arDs_num`: it keeps the number that the program returns. `arDs_size`: it adds at most `n` declarations.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Arity

open LcnfProof.Impure
open Middle.M4 (Prims NumPrims progP)

theorem arDs_num {pr : Prims} (hpr : NumPrims pr) {K : Passes.Keep} {k : Nat} {root : Name} {ds : Array (Decl .impure)} {f : Name} {n : Nat}
    (h : ∃ j, evalDecl (progP pr ds) j f = .ok (.num n)) : ∃ j, evalDecl (progP pr (arDs K k root pr ds)) j f = .ok (.num n) := by
  unfold arDs
  dsimp only
  split
  · exact h
  · exact arWith_num hpr _ ds h

theorem arDs_size (K : Passes.Keep) (k : Nat) (root : Name) (pr : Prims) (ds : Array (Decl .impure)) : (arDs K k root pr ds).size ≤ ds.size + k := by
  unfold arDs
  dsimp only
  split
  · exact Nat.le_add_right _ _
  · unfold arWith
    split
    · simp only [Array.size_map, Array.size_append, List.size_toArray]
      exact Nat.add_le_add_left (Nat.le_trans (List.length_filterMap_le _ _) (List.length_take_le _ _)) _
    · exact Nat.le_add_right _ _

end Middle.Inline.Arity
