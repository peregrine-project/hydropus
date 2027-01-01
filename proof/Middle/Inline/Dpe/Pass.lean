import Middle.Inline.Dpe.Sim
import Middle.Inline.Dpe.Table
import Middle.Inline.Hyd.Pass

/-!
# Dead parameters and equal functions: the two steps of the route

`dpeDs_num`, `dupDs_num`: each keeps the number that the program returns. Both are `dpeWith_num`; `dupDs` first gives the variables new names, which
the optimiser's checker accepts (`Hyd.acceptDs_eval`).
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Dpe

open LcnfProof.Impure
open Middle.M4 (Prims NumPrims progP)

theorem dpeDs_num {pr : Prims} (hpr : NumPrims pr) {K : Passes.Keep} {root : Name} {ds : Array (Decl .impure)} {f : Name} {n : Nat}
    (h : ∃ k, evalDecl (progP pr ds) k f = .ok (.num n)) : ∃ k, evalDecl (progP pr (dpeDs K root pr ds)) k f = .ok (.num n) := by
  unfold dpeDs
  dsimp only
  split
  · exact h
  · exact dpeWith_num hpr _ _ _ h

theorem dupDs_num {pr : Prims} (hpr : NumPrims pr) {K : Passes.Keep} {good : Array (Decl .impure) → Bool} {root : Name} {ds : Array (Decl .impure)}
    {f : Name} {n : Nat} (h : ∃ k, evalDecl (progP pr ds) k f = .ok (.num n)) :
    ∃ k, evalDecl (progP pr (dupDs K good root pr ds)) k f = .ok (.num n) := by
  unfold dupDs
  dsimp only
  split
  · exact h
  · split
    · exact dpeWith_num hpr _ _ _ (Hyd.acceptDs_eval h)
    · exact h

end Middle.Inline.Dpe
