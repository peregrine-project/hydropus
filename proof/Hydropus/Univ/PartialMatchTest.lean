import Hydropus.Univ.PartialWriter

/-!
# Programs with a `match`: all premises of `cert_is`

The compiler emits a `match` as a constant whose body is a `case`. The certificate keeps this constant, and its tree has the rule `cas`: in each branch
the source is a recursor at a variable, which has a step of reduction only by the equation of the branch. The premises are evaluated by compiled code,
as in `PartialWriterTest.lean`. A tree that uses another equation is refused.
-/

-- the certificate names the constant that Lean makes for the `match`
set_option linter.auxLemma false

open Lean Pm.Metalean.StructSemantics.Cert.Gen

namespace Hydropus.Univ.MatchTest

/-- A `match` on the number 3 is 2. -/
def pMatch : Nat := (fun n => match n with | 0 => 5 | k + 1 => k) 3
/-- A `match` on `some 3` is 3. -/
def pOption : Nat := (fun o : Option Nat => match o with | none => 5 | some k => k) (some 3)

run_elab do premises (← valueOf ``pMatch) 2 (.cons ``pMatch.match_1 .nil) false
run_elab do premises (← valueOf ``pOption) 3 (.cons ``pOption.match_1 .nil) false

/-! ## Evaluation without conversion

A cast along an equation from `propext` evaluates to 3, since proofs are erased, but the program is not convertible to 3. So `IsNatB` does not follow
from the evaluation of a program. -/

theorem trueAnd : True = (True ∧ True) := propext ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
def pAxiom : Nat := cast (congrArg (fun p : Prop => p → Nat) trueAnd) (fun _ => 3) ⟨trivial, trivial⟩

#guard pAxiom == 3
run_elab do
  let .ok false := Kernel.isDefEq (← getEnv) {} (← valueOf ``pAxiom) (.lit (.natVal 3)) | throwError "convertible, or an error"

end Hydropus.Univ.MatchTest
