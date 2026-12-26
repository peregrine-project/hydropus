import Middle.ComposeK.PrimBits.GenE
import EraseProof.Test.Run

/-! # The environment of `bitsMain`: run 8

The older declarations come in runs of ten items, the newer ones in runs of five. `rest_eq` is the list between them.

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen EraseProof.Test

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

#ckpt_step L8 l8 from L9 l9 : bitsA, 10, 8

theorem rest_eq : restN 10 8 bitsA.P = restN 5 16 bitsA.P := by krfl

/-- The runs of ten items. -/
theorem gen_old : OkAt (restN 5 16 bitsA.P) L8 := rest_eq ▸ l8

end Middle.Prim.Bits
