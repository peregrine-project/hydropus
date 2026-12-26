import EraseProof.Machine.NV.Progs

/-!
# `FrontHyp`, `MachineSrc` and `CollectMHyp` of the `Nat.casesOn` test program

The kernel runs `frontGen` and the checks of `MachineSrc` (`k1EnvCheck`) on the front
source `casesS`, and the check of `CollectMHyp` (`collectMHypB`) on its program.

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.Test EraseProof.MachineEnv

namespace EraseProof.Machine.NV

set_option maxHeartbeats 0 in
/-- **`FrontHyp` and `MachineSrc` of the `Nat.casesOn` program, evaluated by the kernel.** -/
theorem casesEnvB : k1EnvCheck 300 300 300 casesS = true := by krfl

/-- **`CollectMHyp` of the `Nat.casesOn` program, evaluated by the kernel.** -/
theorem casesCollectB : collectMHypB casesS.P casesS.view casesS.cfg = true := by
  decide +kernel

end EraseProof.Machine.NV
