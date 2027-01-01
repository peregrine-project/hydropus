import Middle.E2E.RealTypedCmd

/-!
# `twice (add 2)` as a typed program

A program that passes a function to a function. The end theorem is at `Nat → Nat`; `twice` itself is accepted at the type `(Nat → Nat) → Nat → Nat`
(`RealTypedTest.lean`).
-/

set_option autoImplicit false

namespace KleeneReal.Twice
open NaturalModel.E4.Gen.KernelRun (addN)

def twice : (ℕ → ℕ) → ℕ → ℕ := fun g n => g (g n)

/-- The program. -/
def add4 : ℕ → ℕ := twice fun n => addN n 2

#realize tw := add4

theorem add4_eq : add4 = fun n => n + 4 := rfl

end KleeneReal.Twice
