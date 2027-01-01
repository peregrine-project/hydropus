import Middle.ComposeK.PrimP1.Log2.Gen
import Middle.ComposeK.PrimP1.Log2.Entry

/-! # `log2Main 6`: the seven judgements of `Nat.log2`, and the operations that the program lacks

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv

namespace Middle.Prim.Log2

set_option Elab.async false

theorem log2_0 : log2EqOn (log2J 300 gen_log2A.props.2 L0.B 0) L0.E L0.B = true := by decide +kernel
theorem log2_1 : log2EqOn (log2J 300 gen_log2A.props.2 L0.B 1) L0.E L0.B = true := by decide +kernel
theorem log2_2 : log2EqOn (log2J 300 gen_log2A.props.2 L0.B 2) L0.E L0.B = true := by decide +kernel
theorem log2_3 : log2EqOn (log2J 300 gen_log2A.props.2 L0.B 3) L0.E L0.B = true := by decide +kernel
theorem log2_4 : log2EqOn (log2J 300 gen_log2A.props.2 L0.B 4) L0.E L0.B = true := by decide +kernel
theorem log2_5 : log2EqOn (log2J 300 gen_log2A.props.2 L0.B 5) L0.E L0.B = true := by decide +kernel
theorem log2_6 : log2EqOn (log2J 300 gen_log2A.props.2 L0.B 6) L0.E L0.B = true := by decide +kernel

theorem log2_none : (powEqB 300 L0.E gen_log2A.props.2 L0.B && shrEqB 300 L0.E gen_log2A.props.2 L0.B &&
    (L0.B ``Nat.mod).isNone &&
    BitFix.bitEqB 300 L0.E gen_log2A.props.2 L0.B ``Nat.land and &&
    BitFix.bitEqB 300 L0.E gen_log2A.props.2 L0.B ``Nat.lor or &&
    BitFix.bitEqB 300 L0.E gen_log2A.props.2 L0.B ``Nat.xor bne) = true := by decide +kernel
theorem log2_nogcd : (L0.B ``Nat.gcd).isNone = true := by decide +kernel

/-- The program declares no linked primitive. -/
theorem log2_noK : (AsmNat.natOpsK.all fun op => (L0.B op.name).isNone) = true := by decide +kernel

end Middle.Prim.Log2
