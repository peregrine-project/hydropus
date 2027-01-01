import Hydropus.IO.CodeMap
import Hydropus.IO.Test

/-! # Tests: one closure at several inputs, with the driver `mapObs` of `map_of_runs` -/

open Lean Veir

namespace Hydropus.IO.Test.Map

def add2 (x : Nat) : Nat := x + 2
def dbl (x : Nat) : Nat := x + x
/-- The closure holds an object. -/
def held : Nat → Nat := let p := (fun x => x * 3, 4); fun x => p.1 x + p.2

/-- The words of the results, and no object of the run is live at the end. -/
def checkMap (n : Name) (f : Nat → Nat) (xs : List Nat) : CoreM Unit := do
  let q ← moduleOf isFunB n
  match mapObs (oracle q) xs (start q) with
  | .ok (m, vs) =>
    unless vs.map unbox = xs.map fun x => some (f x) do throwError "{n}: {repr (vs.map unbox)}"
    unless (fresh (start q) m).all (!·.live) do throwError "{n}: live objects"
  | .ub _ => throwError "{n}: undefined behaviour"
  | .fail _ => throwError "{n}: failure"

#eval checkMap ``add2 add2 #[0, 5, 5, 2 ^ 62, 2 ^ 63 - 3].toList
#eval checkMap ``dbl dbl #[0, 5, 2 ^ 32, 2 ^ 62 - 1].toList
#eval checkMap ``held held #[0, 5, 1000, 5].toList
#eval checkMap ``add2 add2 List.nil

/-- The driver refuses a list with an input of `2^63`. -/
def checkRefused : CoreM Unit := do
  let q ← moduleOf isFunB ``add2
  match mapObs (oracle q) #[1, 2 ^ 63].toList (start q) with
  | .ub _ => pure ()
  | _ => throwError "not refused"
#eval checkRefused

end Hydropus.IO.Test.Map
