import Middle.ComposeK.PrimBits.GenK
import EraseProof.Test.Run

/-! # The environment of `bitsMain`: the four declarations before `Nat.bitwise._unary`

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen EraseProof.Test

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

#ckpt_lit K6 : bitsA, 1, 31

theorem rest_K7 : restN 5 7 bitsA.P = (cutN 4 (restN 1 31 bitsA.P)).2 := by krfl

theorem k6 : OkAt (restN 1 31 bitsA.P) K6 :=
  okAt_step (n := 4) (L₀ := K7) (rest_K7 ▸ k7) (by decide +kernel) (by decide +kernel)

end Middle.Prim.Bits
