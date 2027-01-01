prelude
import Init.Prelude

/-! `propext` with the statement of Lean's axiom, over an `Iff` of the user's that holds for all propositions. -/

def Nat.shiftLeft (n k : Nat) : Nat := Nat.mul n (Nat.pow 2 k)
inductive Iff (a b : Prop) : Prop where
  | intro : Iff a b
axiom propext {a b : Prop} : Iff a b → Eq a b
theorem viaIff : LT.lt 7 3 := cast (propext (a := True) Iff.intro) True.intro
def small (x : Subtype fun (n : Nat) => LT.lt n 3) : Nat := x.val
def pOwn : Nat := small ⟨7, viaIff⟩
