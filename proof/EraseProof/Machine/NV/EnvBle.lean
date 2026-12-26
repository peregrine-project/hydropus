import EraseProof.Machine.NV.Split

/-!
# `FrontHyp`, `MachineSrc` and `CollectMHyp` of `Nat.ble 1 2`

The kernel runs `frontGen` and the checks of `MachineSrc` (`k1EnvCheck`) on the front
source `bleS'`, in three runs (`k1EnvRun`: one run needs more memory than the language server
has in a 15 GB container), and the check of `CollectMHyp` (`collectMHypB`) on its program.

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.Test EraseProof.MachineEnv

namespace EraseProof.Machine.NV

-- The kernel runs one after the other: in parallel they exceed the memory of the container.
set_option Elab.async false

set_option maxHeartbeats 0 in
/-- The first part of the checks on `Nat.ble 1 2`, evaluated by the kernel. -/
theorem bleEnvA : k1EnvRun (envPartA 300) 300 300 bleS' = true := by krfl

set_option maxHeartbeats 0 in
/-- The second part (`Nat.sub`, `Nat.mul`), evaluated by the kernel. -/
theorem bleEnvBpart : k1EnvRun (envPartB 300) 300 300 bleS' = true := by krfl

set_option maxHeartbeats 0 in
/-- The third part (`Nat.shiftLeft` and the operations the program does not declare), evaluated
by the kernel. -/
theorem bleEnvC : k1EnvRun (envPartC 300) 300 300 bleS' = true := by krfl

/-- **`FrontHyp` and `MachineSrc` of `Nat.ble 1 2`, evaluated by the kernel** (in three runs,
combined into the environment check of the whole program). -/
theorem bleEnvB : k1EnvCheck 300 300 300 bleS' = true :=
  k1EnvCheck_of_runs (fun r => k1EnvB_of_parts r) bleEnvA bleEnvBpart bleEnvC

/-- **`CollectMHyp` of the program of `Nat.ble 1 2`, evaluated by the kernel.** -/
theorem bleCollectB : collectMHypB bleS'.P bleS'.view bleS'.cfg = true := by
  decide +kernel

end EraseProof.Machine.NV
