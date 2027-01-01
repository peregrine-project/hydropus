import Middle.E2E.RealTypedCmd

/-!
# `add 2` as a typed program, from Lean's environment to the emitted code

The addition is by structural recursion on the second argument. `add_code`: the emitted code computes `fun n => n + 2`, for all `n`. Its only premise
is the tower of inaccessible cardinals. The proof also uses the axiom `Cardinal.exists_inaccessibles`, from which this premise follows. The theorem is about runs that succeed; `RealTypedRun.lean` has a program whose runs are proved to return.
-/

set_option autoImplicit false

namespace KleeneReal.Add
open NaturalModel.E4.Gen.KernelRun (addN)

/-- The program. -/
def add2 : ℕ → ℕ := fun n => addN n 2

#realize add := add2

theorem add2_eq : add2 = fun n => n + 2 := rfl

end KleeneReal.Add
