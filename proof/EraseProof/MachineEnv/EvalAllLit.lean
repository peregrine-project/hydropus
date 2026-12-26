import EraseProof.MachineEnv.EvalFront
import Middle.FrontProg.EnvLit.Gen

/-!
# The source `allS` and run 1 of its check

The program `k1all 2 := Nat.beq (Nat.sub (Nat.shiftLeft (Nat.add 2 1) 1) 1) 3` over Lean's own
declarations (`#fh_prog`), its front source `allS`, the literal `allLit` of the
environment and name table `frontGen` generates for it (`#env_lit`), and run 1 of its check
(`allLit_match`: `frontGen` on `allS` gives `allLit`). Run 2 and the composites are in
`EraseProof.MachineEnv.EvalAll` (the runs are in separate modules so that each module stays below
60 s).

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.Test Middle.FrontProg.EnvLit

namespace EraseProof.MachineEnv

/-- `Nat.beq (Nat.sub (Nat.shiftLeft (Nat.add n 1) 1) 1) 3`: the four operations of
`natMachineDeps`. -/
def k1all (n : Nat) : Bool := Nat.beq (Nat.sub (Nat.shiftLeft (Nat.add n 1) 1) 1) 3

#fh_prog allP := EraseProof.MachineEnv.k1all 2

/-- The front source of `k1all 2`. -/
def allS : FrontSrc :=
  ⟨allP_names, viewOf allP_decls allP_ext allP_inl, cfgK,
    .app (.const ``EraseProof.MachineEnv.k1all List.nil) (.lit (.natVal 2))⟩

-- The environment and name table `frontGen` generates for `allS`.
#env_lit allLit := litGen 300 300 allS over sigsOf allS.P.length allS.P

set_option maxHeartbeats 0 in
/-- Run 1: `frontGen` on `allS` gives `allLit`. -/
theorem allLit_match : (litGen 300 300 allS).map (litMatch · allLit) = some true := by
  decide +kernel

end EraseProof.MachineEnv
