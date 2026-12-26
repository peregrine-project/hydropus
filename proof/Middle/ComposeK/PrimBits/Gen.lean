import Middle.ComposeK.PrimBits.GenNb

/-! # The environment of `bitsMain`

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Bits

/-- `L0` is the environment of the program. The declarations do not depend on the main term. -/
theorem gen_bits (e : Lean.Expr) : LitAt (bitsS e).P L0 := l0

end Middle.Prim.Bits
