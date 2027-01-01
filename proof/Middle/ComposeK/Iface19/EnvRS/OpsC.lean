import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface19.EnvRS.Gen

/-! # The environment of the benchmark `rbmap_beans`: `Nat.mul`, `Nat.shiftLeft` and the operations that it does not
declare

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.EnvLit Pipeline.Spec

namespace Middle.ComposeK.Iface19

set_option Elab.async false

theorem rs_mul : mulEqB 300 U0.E gen_rsP.props.2 U0.B = true := by decide +kernel
theorem rs_shl : shlEqB 300 U0.E gen_rsP.props.2 U0.B = true := by decide +kernel
theorem rs_none : (powEqB 300 U0.E gen_rsP.props.2 U0.B &&
    DivGo.divEqB 300 U0.E gen_rsP.props.2 U0.B && shrEqB 300 U0.E gen_rsP.props.2 U0.B &&
    GcdFix.gcdEqB 300 U0.E gen_rsP.props.2 U0.B &&
    BitFix.bitEqB 300 U0.E gen_rsP.props.2 U0.B ``Nat.land and &&
    BitFix.bitEqB 300 U0.E gen_rsP.props.2 U0.B ``Nat.lor or &&
    BitFix.bitEqB 300 U0.E gen_rsP.props.2 U0.B ``Nat.xor bne) = true := by decide +kernel

end Middle.ComposeK.Iface19
