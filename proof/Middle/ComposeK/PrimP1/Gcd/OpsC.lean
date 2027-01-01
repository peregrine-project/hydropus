import EraseProof.MachineEnv.AddBeq
import Middle.ComposeK.Iface18.EnvGcd.Gen4

/-! # The environment of `gcdMain`: `Nat.beq`

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.EnvLit Middle.ComposeK.Iface18

namespace Middle.Prim.Gcd

theorem gcd_beq : beqEqB 300 D0.E gen_gcdA.props.2 D0.B = true := by decide +kernel

end Middle.Prim.Gcd
