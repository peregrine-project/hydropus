import Batteries.Tactic.OpenPrivate
import Metalean.SetTheory.ZFC.VonNeumann
import PureVeir.Proof.MainProg

/-!
# The register that an operation of the model defines

`defTyAll op` is the register that the operation `op` of the model defines, with the type that the
operation's text declares, or `none`. These types are what a typing check of the model's functions
reads; pure-veir's check `revShapesB` on the parsed module needs the operand types.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Impure

namespace Middle.RtHandlers

/-! ## The register of an operation -/

/-- The register an operation defines, with the type its text declares. -/
def defTyAll : MOp → Option (String × MTy)
  | .const r t _ => some (r, t)
  | .binop r _ t _ _ => some (r, t)
  | .icmp r _ _ _ _ => some (r, .i 1)
  | .cast r _ _ dst _ => some (r, dst)
  | .gep r _ _ => some (r, .ptr)
  | .addressof r _ => some (r, .ptr)
  | .load r t _ => some (r, t)
  | .call r t _ _ => some (r, t)
  | _ => none

end Middle.RtHandlers
