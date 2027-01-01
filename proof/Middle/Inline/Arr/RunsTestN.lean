import Middle.Inline.Arr.RunsK

/-!
# Numbers of each kind in the front `.kernel`

`Int`, an array of `Int`, `USize` and `<` on `Float`, with the premises of the theorem, as `RunsTestR.lean`. No default target has this module.
-/

namespace PrimNum

@[noinline] def intF (n : Nat) (a b : Int) : Int := (a - b) * n + a / b + a % b
def int : Nat := (intF 3 (-7) 2).natAbs
@[noinline] def intsF (a : Array Int) : Int := a.foldl (· + ·) 0
def ints : Nat := (intsF #[-3, 10, 5]).toNat
@[noinline] def usizeF (a : Array Nat) (i : USize) : Nat := if h : i.toNat < a.size then a[i] else 9
def usize : Nat := usizeF #[4, 5] 1
@[noinline] def fltF (a b : Float) : Bool := a < b
def flt : Nat := if fltF (Float.ofBits 4613937818241073152) (Float.ofBits 4616189618054758400) then 1 else 2

end PrimNum

primk_ok PrimNum.int PrimNum.ints PrimNum.usize PrimNum.flt
