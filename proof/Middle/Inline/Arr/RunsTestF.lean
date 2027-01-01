import Middle.Inline.Arr.RunsTestD

/-!
# `Float`, `Float32` and `FloatArray` in the front `.kernel`

They are structures over a word, or over an array of such, and Lean defines their operations by those on words and numbers. So no record and no line of the
fronts names them. The values and the freed objects are checked, not the typed environment. A module of its own, since each program takes minutes.
-/

namespace PrimFloat

@[noinline] def fa (a : FloatArray) (x : Float) : FloatArray := (a.push x).push x
def flArr : Nat := let a := fa FloatArray.empty (Float.ofBits 4613937818241073152); a.size * 10 + (if a.get! 1 == a.get! 0 then 1 else 0)
@[noinline] def f32 (a b : Float32) : Bool := a < b
def flt32 : Nat := if f32 (Float32.ofBits 1077936128) (Float32.ofBits 1082130432) then 1 else 2

/-- A match on a variable with a case for the other constructors. The functions that it calls are replaced: `Nat.log2` by its definition would take `2 ^ 50`
steps here, so without the replacement this program does not end. -/
inductive Shape where
  | none
  | one (n : Nat)
  | two (n : Nat) (h : 0 < n)
@[noinline] def lg (n : Nat) : Nat := n.log2
@[noinline] def wild : Shape → Nat
  | .two n _ => lg n
  | _ => 7
def wilds : Nat := wild (.two 1125899906842625 (by decide)) + wild (.one 3) + wild .none
@[noinline] def add32 (a b : Float32) : Float32 := a + b
def flAdd : Nat := (add32 (Float32.ofBits 1077936128) (Float32.ofBits 1082130432)).toBits.toNat

end PrimFloat

primk_run PrimFloat.wilds PrimFloat.flArr PrimFloat.flt32 PrimFloat.flAdd
