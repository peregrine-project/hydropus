/-! Programs with arrays and byte arrays, for the runs in both fronts (`RunsTestA.lean`, `RunsTestK.lean`). -/

namespace PrimProgs

@[noinline] def fill : Nat → Array Nat → Array Nat
  | 0, a => a
  | n + 1, a => fill n (a.push n)
@[noinline] def sumTo (a : Array Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo a n + a[n]!
def sumT : Nat := let a := fill 9 #[]; sumTo a a.size

@[noinline] def bfill (x : UInt8) : Nat → ByteArray → ByteArray
  | 0, a => a
  | n + 1, a => bfill x n (a.push x)
@[noinline] def bsum (a : ByteArray) : Nat → Nat
  | 0 => 0
  | n + 1 => bsum a n * 3 + (a.get! n).toNat
def pushB : Nat := let a := bfill 7 5 ByteArray.empty; bsum a a.size
def setB : Nat := let a := (bfill 7 5 ByteArray.empty).set! 2 9; bsum a 7
def appB : Nat := let a := bfill 7 3 ByteArray.empty; let b := bfill 5 2 ByteArray.empty; bsum (a ++ b) 5 + a.size
def extB : Nat := let a := (bfill 7 5 ByteArray.empty).set! 2 9; bsum (a.extract 1 4) 4
def eqB : Nat := let a := bfill 7 3 ByteArray.empty; let b := bfill 7 2 ByteArray.empty; if a = b then 1 else if a = b.push 7 then 2 else 3

end PrimProgs
