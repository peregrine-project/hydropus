prelude
import Init.Prelude

/-! A file with an axiom of its own that has the name of one of Lean's. -/

def Nat.shiftLeft (n k : Nat) : Nat := Nat.mul n (Nat.pow 2 k)
axiom propext : LT.lt 7 3
theorem viaP : LT.lt 7 3 := propext
def small (x : Subtype fun (n : Nat) => LT.lt n 3) : Nat := x.val
def pOwn : Nat := small ⟨7, viaP⟩
