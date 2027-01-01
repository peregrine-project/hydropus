import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface18.EnvGcd.Gen4

/-! # The environment of `gcdMain`: `Nat.decLt`, the equation

A run of its own: with the two typings of `DecLt.lean` it exceeds 4 GB. Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv Middle.FrontProg.EnvLit
open Middle.ComposeK.Iface18

namespace Middle.Prim.Gcd

theorem gcd_decLt_eqn : decPart D0.E D0.B ⟨``Nat.decLt, ``Nat.le, [``instLTNat, ``Nat.lt]⟩ (fun ηN _ =>
    eqnB 300 300 D0.E gen_gcdA.props.2 D0.B ηN ``Nat.decLt) = true := by decide +kernel

end Middle.Prim.Gcd
