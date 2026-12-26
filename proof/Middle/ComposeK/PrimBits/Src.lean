import Middle.ComposeK.PrimBits.Prog

/-! # The three sources `Nat.land 6 3`, `Nat.lor 6 3`, `Nat.xor 6 3`

Counterpart: none (test programs). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.Inst Middle.FrontProg.Closed

namespace Middle.Prim.Bits

/-- The source with the main term `f 6`. -/
def srcOf (f : Name) : FrontSrc := bitsS (.app (.const f List.nil) (.lit (.natVal 6)))

/-- `landMain 6`, that is `Nat.land 6 3`. -/
def landA : FrontSrc := srcOf ``landMain
/-- `lorMain 6`, that is `Nat.lor 6 3`. -/
def lorA : FrontSrc := srcOf ``lorMain
/-- `xorMain 6`, that is `Nat.xor 6 3`. -/
def xorA : FrontSrc := srcOf ``xorMain

end Middle.Prim.Bits
