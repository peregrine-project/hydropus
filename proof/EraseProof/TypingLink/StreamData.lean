import NaturalModel.Er.Gen.KernelData

/-!
# The declarations of the test stream, as literals

`addR` is addition by the recursor of `Nat`. `declsT` are the declarations of `Eq`, `Quot`, `Nat` (as Lean's environment has them) and
`addR`, newest first; those of `Nat` stand in the order of an export read backwards, `Nat.succ` before `Nat.zero`.
-/

set_option autoImplicit false

namespace TypingLink.StreamTest

open Lean Elab Command

/-- `m + n` by the recursor. -/
def addR (m n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) m (fun _ ih => Nat.succ ih) n

run_cmd do
  let env ← getEnv
  let names := [``addR, ``Nat.rec, ``Nat.succ, ``Nat.zero, ``Nat, ``Quot.ind, ``Quot.lift, ``Quot.mk, ``Quot, ``Eq.rec, ``Eq.refl, ``Eq]
  let D ← names.mapM fun n => match env.find? n with
    | some ci => pure ci
    | none => throwError "{n}"
  liftCoreM <| addAndCompile <| .defnDecl
    { name := (← getCurrNamespace) ++ `declsT, levelParams := List.nil, type := toTypeExpr (List ConstantInfo), value := toExpr D,
      hints := .abbrev, safety := .safe }

end TypingLink.StreamTest
