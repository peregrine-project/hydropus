import Middle.Inline.Arr.Find
import Middle.Inline.Arr.End
import Middle.Inline.Pass.List

/-!
# The passes on λpure, for programs with primitive types

They are the passes of the other programs (`Pass/List.lean`), in the same list. The linking finds the functions of the interface by the shape of their code (`findI`), so the
passes must leave these functions, and all that they call, as they are. `keepOf p` computes this set from the program, and every pass takes it as the set `K` (`Pass/Keep.lean`).
The theorems about lists of passes hold for every set. So nothing has to be proved about `keepOf`: with a wrong set the linking fails, and the command tries another list.

* `ArrProg.opt p ps`: the program after the passes `ps`; the empty list is the program itself. **`ArrProg.opt_num`**: it returns the same number.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Arr

open LcnfProof.Impure
open Middle.Inline.Hyd (Opt.callees Opt.reach)
open Middle.Inline.Passes (runPasses)

/-- The functions of the interface, and all that they call. -/
def keepOf (p : ArrProg) : Passes.Keep :=
  let P := PureVeir.Proof.RcMain.progC (wrapQ false p.ds)
  let gs := (p.want.filter fun q => (P.decl? q.1).isSome).map fun q => chase P 1000 20 q.1
  let D : Std.HashMap Name (Decl .impure) := p.ds.foldl (fun m d => m.insertIfNew d.name d) {}
  let calls (f : Name) : List Name := match D[f]? with
    | some d => match d.value with
      | .code b => Opt.callees b
      | _ => .nil
    | none => .nil
  Opt.reach calls gs {}

/-- **The program after the passes `ps`**, which leave the functions of the interface as they are. -/
def ArrProg.opt (p : ArrProg) : List Passes.Pass → ArrProg
  | .nil => p
  | ps => { p with ds := runPasses (keepOf p) ps p.ds }

/-- **The number stays**, for every list of passes. -/
theorem ArrProg.opt_num {p : ArrProg} {o : List Passes.Pass} {n : Nat}
    (h : ∃ k, evalDecl (LcnfProof.PassB.N.progOfDecls p.ds) k rootA = .ok (.num n)) :
    ∃ k, evalDecl (LcnfProof.PassB.N.progOfDecls (p.opt o).ds) k rootA = .ok (.num n) := by
  cases o with
  | nil => exact h
  | cons a l => exact Passes.runPasses_returns (keepOf p) (.cons a l) h

end Middle.Inline.Arr
