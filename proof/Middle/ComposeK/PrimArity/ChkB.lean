import EraseProof.MachineEnv.AddBeq
import EraseProof.MachineEnv.Ops
import Middle.ComposeK.PrimArity.Gen

/-! # `arityMain 20`: the equations of `ble`, `add`, `beq`, and the operations that the program lacks

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Arity

set_option Elab.async false

theorem arity_ble : bleEqB 300 L0.E gen_arityA.props.2 L0.B = true := by decide +kernel
theorem arity_add : addEqB 300 L0.E gen_arityA.props.2 L0.B = true := by decide +kernel
theorem arity_beq : beqEqB 300 L0.E gen_arityA.props.2 L0.B = true := by decide +kernel

/-- The operations of the table that the program does not declare. -/
theorem arity_none : [``Nat.log2, ``Nat.gcd, ``Nat.mod, ``Nat.pow, ``Nat.land, ``Nat.lor, ``Nat.xor].all
    (fun n => (L0.B n).isNone) = true := by decide +kernel

end Middle.Prim.Arity
