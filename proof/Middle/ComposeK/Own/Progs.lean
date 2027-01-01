import Middle.ComposeK.Iface16.Progs
import Middle.ComposeK.Iface18.CkptGen
import Middle.FrontProg.Own.Prog
import Middle.FrontProg.Own.Report

/-!
# A program with Lean's `List.map` and `List.append`

`listMain n`: the sum of `(down n).map (· + 1) ++ down n`, with Lean's own `List.map` and `++`. On Lean 4.37
Lean's compiler leaves both without a companion; the front takes their bodies, as the body of every recursive
definition, from the theorems `eq_def` (`Middle/FrontProg/EqDef.lean`).

Counterpart: none (a test program).
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
  Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.Machine.NV

namespace Middle.ComposeK.Own

open Middle.ComposeK.Iface16 Middle.ComposeK.Iface18 Middle.FrontProg.Own

/-- `n, …, 1`. -/
def down : Nat → List Nat
  | 0 => List.nil
  | n + 1 => (n + 1) :: down n

/-- The sum of a list. -/
def sum : List Nat → Nat
  | List.nil => 0
  | x :: xs => x + sum xs

/-- The sum of `(down n).map (· + 1) ++ down n`. -/
def listMain (n : Nat) : Nat := sum ((down n).map (fun x => x + 1) ++ down n)

-- `++` holds `List.append` without its lists, which has no value in the source semantics (`Prog.lean`):
-- the η step of `#k16` makes `listMain_own` with `listMain_own_eq`, and `listMainS` is the source of
-- `listMain_own 2`
#k16 listMain 2

#brecOn_report listMain listMain_own

/-- The bodies of `List.map` and `List.append` are in the view of the program. -/
theorem own_in_view : ([``List.map, ``List.append].all fun f =>
    (listMainS.view.find? (Compiler.mkUnsafeRecName f)).isSome) = true := by decide +kernel

end Middle.ComposeK.Own
