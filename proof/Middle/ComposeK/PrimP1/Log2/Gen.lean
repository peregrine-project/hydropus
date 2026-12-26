import Middle.ComposeK.PrimP1.Log2.GenC

/-! # The environment of `log2Main 6`

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Log2

open Middle.ComposeK.Iface18

/-- The generation of the environment succeeds, with the data of `L0`. -/
theorem gen_log2A : OkAt log2A.P L0 := l0

end Middle.Prim.Log2
