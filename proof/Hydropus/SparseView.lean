import Middle.Inline.Hyd.LazyArgs
import Middle.Inline.Hyd.RecBody

/-!
# Sparse case distinctions as case distinctions

Lean compiles a `match` with a case for the other constructors to an auxiliary function `_sparseCasesOn_i`. Its value uses the recursor `T.rec` and ignores the induction
hypotheses. In the check of the class the fields of a recursor have no mark that they are smaller than the argument, so a function that recurses below such a `match` is refused;
the decoder of UTF-8 is one, and with it every function on the characters of a string.

`sparseTable env ns` has the value with `T.casesOn` (`RecBody.asCases`) for those of the names `ns` that are such functions, if Lean's kernel accepts that the old and the new value
are equal by definition. `sparseView` puts these values in a view.
-/

set_option autoImplicit false

namespace Hydropus

open Lean Erasure
open Middle.Inline.Hyd.LazyArgs (isSparse)

/-- `e` with `T.casesOn` where it uses a recursor `T.rec` that ignores its induction hypotheses. -/
def recAsCases (env : Environment) (e : Lean.Expr) : Lean.Expr := e.replace fun e => match e with
  | .app .. => match e.getAppFn with
    | .const c us => match env.find? c with
      | some (.recInfo r) => Middle.Inline.Hyd.RecBody.asCases env.find? r us e.getAppArgs
      | _ => none
    | _ => none
  | _ => none

/-- The values with `T.casesOn` of the sparse case distinctions among `ns`. Lean's kernel has accepted each of them. -/
def sparseTable (env : Environment) (ns : List Name) : NameMap Lean.Expr := ns.foldl (init := {}) fun m n =>
  if !isSparse n then m else match env.find? n with
    | some (.defnInfo d) =>
      let v := recAsCases env d.value
      if v != d.value && Kernel.isDefEq env {} d.value v matches .ok true then m.insert n v else m
    | _ => m

/-- The view with the values of the table. -/
def sparseView (tab : NameMap Lean.Expr) (v : EnvView) : EnvView := { v with
  find? := fun n => match tab.find? n, v.find? n with
    | some e, some (.defnInfo d) => some (.defnInfo { d with value := e })
    | _, r => r }

/-! ## Test -/

/-- It recurses below a `match` with a case for the other constructors. -/
def sparseTest : List Nat → Nat
  | .nil => 0
  | x :: l => match l with
    | y :: l => x + y + sparseTest l
    | _ => x

run_cmd do
  let env ← getEnv
  let ns := env.constants.map₂.toList.map (·.1) |>.filter fun n => isSparse n && (``sparseTest).isPrefixOf n
  let tab := sparseTable env ns
  if ns.isEmpty then throwError "the test has no sparse case distinction"
  for n in ns do unless tab.contains n do throwError "no value for {n}"
  for (n, e) in tab.toList do
    if (e.find? fun | .const (.str _ "rec") _ => true | _ => false).isSome then throwError "{n}: a recursor is left in {e}"
    unless (e.find? fun | .const (.str _ "casesOn") _ => true | _ => false).isSome do throwError "{n}: no case distinction in {e}"

end Hydropus
