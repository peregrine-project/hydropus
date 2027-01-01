import Middle.ComposeK.Iface18.CkptOps
import Middle.ComposeK.Iface19.EnvCB.Gen5

/-! # The environment of the benchmark `const_fold`: the other operations

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM
open Middle.FrontProg.EnvLit Pipeline.Spec

namespace Middle.ComposeK.Iface19

set_option Elab.async false

theorem cb_sub : subEqB 300 J0.E gen_cbP.props.2 J0.B = true := by decide +kernel
theorem cb_mul : mulEqB 300 J0.E gen_cbP.props.2 J0.B = true := by decide +kernel
theorem cb_shl : shlEqB 300 J0.E gen_cbP.props.2 J0.B = true := by decide +kernel
theorem cb_rest : (powEqB 300 J0.E gen_cbP.props.2 J0.B &&
    DivGo.divEqB 300 J0.E gen_cbP.props.2 J0.B && shrEqB 300 J0.E gen_cbP.props.2 J0.B &&
    ModGo.modEqB 300 J0.E gen_cbP.props.2 J0.B && GcdFix.gcdEqB 300 J0.E gen_cbP.props.2 J0.B &&
    BitFix.bitEqB 300 J0.E gen_cbP.props.2 J0.B ``Nat.land and &&
    BitFix.bitEqB 300 J0.E gen_cbP.props.2 J0.B ``Nat.lor or &&
    BitFix.bitEqB 300 J0.E gen_cbP.props.2 J0.B ``Nat.xor bne) = true := by decide +kernel

end Middle.ComposeK.Iface19
