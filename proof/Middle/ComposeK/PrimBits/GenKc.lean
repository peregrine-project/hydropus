import Middle.ComposeK.PrimBits.GenKb
import Middle.ComposeK.PrimBits.LitsB2
import Middle.ComposeK.PrimBits.UnaryTab

/-! # The environment of `bitsMain`: `Nat.bitwise._unary`

The generator's own check of this definition needs more than 25 GB in the kernel of Lean 4.37. Here it is checked with the
table `unaryTab`. From here on the statement is `LitAt` (`PrimP1/LitEnv.lean`).

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen EraseProof.Test

namespace Middle.Prim.Bits

open Middle.ComposeK.Iface18

/-- The definition `Nat.bitwise._unary` of the program. -/
def unaryV : DefinitionVal := match restN 1 30 bitsA.P with
  | .defnInfo v :: _ => v
  | _ => default

theorem unary_cons : restN 1 30 bitsA.P = .defnInfo unaryV :: restN 1 31 bitsA.P := by krfl

/-- The equation of the table checks. -/
theorem unaryTab_length : (unaryTab K6.E K6.B k6.props.2 0).length = 1 := by krfl

theorem l3₁ : LitAt (restN 1 30 bitsA.P) L3 :=
  litAt_def unary_cons (litAt_of_okAt k6) (unaryTab K6.E K6.B k6.props.2) (by decide +kernel)

theorem rest_L3 : restN 1 30 bitsA.P = restN 5 6 bitsA.P := by krfl

theorem l3 : LitAt (restN 5 6 bitsA.P) L3 := rest_L3 ▸ l3₁

end Middle.Prim.Bits
