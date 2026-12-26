import EraseProof.Machine.EtaTotal
import EraseProof.MachineEnv.Eval
import EraseProof.MachineEnv.EvalFront

/-!
# `EtaTotal` on the closure of a Lean program

The condition `EtaTotal` of the simulation for machine naturals holds on Lean programs. The
closure of `Nat.ble 1 2` (`EraseProof.MachineEnv`, `ble_decls`) passes the Boolean check of
`EtaTotal` (kernel evaluation, `etaTotalB_ble`), so `EtaTotal`
holds there (`etaTotal_ble`); likewise on the closure of `k1ops 2` (`etaTotal_ops`).

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec EraseProof.MachineEnv

namespace EraseProof.Machine

theorem etaTotalB_ble :
    etaTotalB (evalEnvOf viewBle Middle.FrontProg.Inst.cfgK ble_decls) = true := by
  decide +kernel

theorem etaTotal_ble : EtaTotal (evalEnvOf viewBle Middle.FrontProg.Inst.cfgK ble_decls) :=
  etaTotal_of_B etaTotalB_ble

theorem etaTotalB_ops :
    etaTotalB (evalEnvOf opsS.view Middle.FrontProg.Inst.cfgK opsP_decls) = true := by
  decide +kernel

/-- `EtaTotal` on the closure of the program `k1ops 2`. -/
theorem etaTotal_ops : EtaTotal (evalEnvOf opsS.view Middle.FrontProg.Inst.cfgK opsP_decls) :=
  etaTotal_of_B etaTotalB_ops

end EraseProof.Machine
