import Middle.ComposeK.PrimArity.Gen
import Middle.ComposeK.PrimArity.Entry

/-! # `arityMain 20`: the equations of the two kernels

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Arity

set_option Elab.async false

/-- The equation of the kernel with three arguments. -/
theorem arity_subShift : Comp.compEqB 300 L0.E gen_arityA.props.2 L0.B AsmNat.opSubShift Comp.eSubShift = true := by
  decide +kernel
/-- The equation of the kernel with five arguments. -/
theorem arity_subMulAddShift :
    Comp.compEqB 300 L0.E gen_arityA.props.2 L0.B AsmNat.opSubMulAddShift Comp.eSubMulAddShift = true := by
  decide +kernel

/-- The program does not declare the block step of SHA-256. -/
theorem arity_noSha : (L0.B AsmNat.opSha256Absorb.name).isNone = true := by decide +kernel

/-- Both kernels are declared. -/
example : [``Prim.subShift, ``Prim.subMulAddShift].all (fun n => (L0.B n).isSome) = true := by decide +kernel

end Middle.Prim.Arity
