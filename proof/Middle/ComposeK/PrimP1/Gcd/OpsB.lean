import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface18.EnvGcd.Gen4

/-! # The environment of `gcdMain`: `Nat.sub`, `Nat.mul`, `Nat.shiftLeft` and the operations that it does not
declare

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.EnvLit Pipeline.Spec Middle.ComposeK.Iface18

namespace Middle.Prim.Gcd

set_option Elab.async false

theorem gcd_sub : subEqB 300 D0.E gen_gcdA.props.2 D0.B = true := by decide +kernel
theorem gcd_mul : mulEqB 300 D0.E gen_gcdA.props.2 D0.B = true := by decide +kernel
theorem gcd_shl : shlEqB 300 D0.E gen_gcdA.props.2 D0.B = true := by decide +kernel
/-- The operations that the program does not declare. -/
theorem gcd_none : (powEqB 300 D0.E gen_gcdA.props.2 D0.B &&
    (D0.B ``Nat.div).isNone && shrEqB 300 D0.E gen_gcdA.props.2 D0.B &&
    BitFix.bitEqB 300 D0.E gen_gcdA.props.2 D0.B ``Nat.land and &&
    BitFix.bitEqB 300 D0.E gen_gcdA.props.2 D0.B ``Nat.lor or &&
    BitFix.bitEqB 300 D0.E gen_gcdA.props.2 D0.B ``Nat.xor bne) = true := by decide +kernel

end Middle.Prim.Gcd
