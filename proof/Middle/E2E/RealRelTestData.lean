import Hydropus.IO.CodeWordData
import Middle.E2E.RealRelGen

/-!
# Three functions for the test of `#real_fun`, and their declarations

`halfK`: a match with fuel. `upK`, `sumK`: recursion that makes and that reads a list. `mainK`: calls of functions with proofs.
-/

set_option autoImplicit false

namespace KleeneReal.RelTest
open Hydropus.IO.Instance

def halfK : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => match n with
    | 0 => 0
    | 1 => 0
    | n + 2 => halfK k n + 1
def sumK : List Nat → Nat
  | .nil => 0
  | .cons x l => x + sumK l
def upK : Nat → List Nat
  | 0 => .nil
  | n + 1 => .cons (n + 1) (upK n)
def mainK (n : Nat) : Nat := halfK n (sumK (upK n))

#io_class ex := mainK
#real_decls X := mainK

end KleeneReal.RelTest
