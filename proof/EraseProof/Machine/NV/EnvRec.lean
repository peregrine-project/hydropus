import EraseProof.Machine.NV.Progs

/-!
# `FrontHyp`, `MachineSrc` and `CollectMHyp` of the structural-recursion test program

The kernel runs `frontGen` and the checks of `MachineSrc` (`k1EnvCheck`) on the front
source `recS`, and the check of `CollectMHyp` (`collectMHypB`) on its program.

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.Test EraseProof.MachineEnv

namespace EraseProof.Machine.NV

set_option maxHeartbeats 0 in
/-- **`FrontHyp` and `MachineSrc` of the recursion program, evaluated by the kernel.** -/
theorem recEnvB : k1EnvCheck 300 300 300 recS = true := by krfl

/-- **`CollectMHyp` of the recursion program, evaluated by the kernel.** -/
theorem recCollectB : collectMHypB recS.P recS.view recS.cfg = true := by
  decide +kernel

end EraseProof.Machine.NV
