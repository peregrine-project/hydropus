import EraseProof.MachineEnv.EvalAllLit
import EraseProof.MachineEnv.EvalPow

/-!
# A program with `MachineSrc` and `CollectMHyp`

`CollectMHyp P view cfg` asks the program to declare `natMachineDeps` (`Nat.add`,
`Nat.shiftLeft`, `Nat.beq`, `Nat.sub`, `Bool`). The program
`k1all 2 := Nat.beq (Nat.sub (Nat.shiftLeft (Nat.add 2 1) 1) 1) 3` over Lean's own
declarations (`#fh_prog`: the closure of `k1all` under types and values) declares
them, and with them `Nat.mul` (the step of `Nat.shiftLeft`) and `Nat.pred` (the step of
`Nat.sub`). The configuration is `cfgK` (`nat := .machine`, `extern := .preferAxiom`). The kernel
runs `frontGen` and the checks of `MachineSrc` (`allFrontEnv`; `kernelOpsB` checks the equations
of `Nat.add`, `Nat.beq`, `Nat.sub`, `Nat.mul` and `Nat.shiftLeft` by `SlowF`) and the check of
`CollectMHyp` (`allCollect`); `machineSrc_and_collect` is a front program with `FrontHyp`,
`MachineSrc` and `CollectMHyp`. `k1pow 2 := Nat.beq (Nat.pow 2 2) 4` does the same for `Nat.pow`
(`powFrontEnv`, `powMachineSrc`). The source `allS`, its literal `allLit` and run 1
(`allLit_match`) are in `EraseProof.MachineEnv.EvalAllLit`, the `Nat.pow` program in
`EraseProof.MachineEnv.EvalPow` (one module per kernel run of `allS`, so that each module stays
below 60 s).

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.Test Middle.FrontProg.EnvLit

namespace EraseProof.MachineEnv

set_option maxHeartbeats 0 in
/-- Run 2: the checks of `MachineSrc` on `allLit`. -/
theorem allLitK :
    k1EnvL 300 allS allLit (allLit.B 300 300 allS) (hwfOf (litGen_of_match allLit_match)) = true := by
  decide +kernel

/-- **`MachineSrc`, evaluated by the kernel** (runs 1 and 2 on the literal `allLit`). -/
theorem allFrontEnv : k1EnvCheck 300 300 300 allS = true :=
  k1EnvCheck_of_lit (litGen_of_match allLit_match) allLitK

/-- **`CollectMHyp`, evaluated by the kernel.** -/
theorem allCollect : collectMHypB allS.P allS.view allS.cfg = true := by
  decide +kernel

/-- **A front program at `.machine` with `FrontHyp`, `MachineSrc` and `CollectMHyp`.** -/
theorem machineSrc_and_collect :
    ∃ p : Pipeline.FrontProg, p.P = allS.P ∧ p.view = allS.view ∧ p.cfg = allS.cfg ∧
      p.lps = [] ∧ p.e = allS.e ∧ Pipeline.FrontHyp p ∧
      (MachineSrc p.E p.B p.lps p.σ ∧ CollectMHyp p.P p.view p.cfg) := by
  obtain ⟨p, hP, hv, hc, hl, he, hH, hS⟩ := frontHyp_machineSrc_of_check allFrontEnv
  refine ⟨p, hP, hv, hc, hl, he, hH, hS, ?_⟩
  rw [hP, hv, hc]
  exact collectMHyp_iff.1 allCollect

end EraseProof.MachineEnv
