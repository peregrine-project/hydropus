import EraseProof.MachineEnv.Eval
import EraseProof.MachineEnv.Assembly
import Middle.FrontProg.Closed.InstData
import Middle.FrontProg.EnvLit.EnvCheck
import Middle.FrontProg.EnvLit.Gen

/-!
# The checks on one program at `.machine`

The program `k1ble 2 := Nat.ble 1 2` over Lean's own declarations: `#fh_prog` takes
the closure of `k1ble` under types and values (27 declarations: `Nat`, `Bool`, `OfNat`, `PProd`,
`PUnit`, `Nat.ble` with its matcher and `Nat.brecOn`, ...), the view is `viewOf`
over them, the configuration `cfgK` (`nat := .machine`, `extern := .preferAxiom`), and the main
term is the elaborated `Nat.ble 1 2` of `#k1_data` (`ble_e`). The kernel runs `frontGen` (the
Metalean model and `FrontHyp`) and the checks of `MachineSrc` (`bleFrontEnv`); the only kernel
table constant the program declares is `Nat.ble`, whose three equations `SlowF` checks.
`bleMachineSrc`: a front program with `FrontHyp` and `MachineSrc` for it. The same for
`k1ops 2 := Nat.beq (Nat.add 2 1) 3 && Nat.ble 1 2` (`opsFrontEnv`, `opsMachineSrc`), whose
program declares the table constants `Nat.add`, `Nat.beq` and `Nat.ble` (36 declarations).

Each `k1EnvCheck` is checked in two kernel runs on a literal of the generated environment
(`Middle/FrontProg/EnvLit/`): `#env_lit` prints `frontGen`'s environment and name
table, run 1 (`bleLit_match`, `opsLit_match`) checks `frontGen` against the literal (`litMatch`),
run 2 (`bleLitK`, `opsLitK`) the checks of `MachineSrc` on the literal (`k1EnvL`); the two runs give `k1EnvCheck`.

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.Test Middle.FrontProg.EnvLit

namespace EraseProof.MachineEnv

/-- `Nat.ble 1 n`. -/
def k1ble (n : Nat) : Bool := Nat.ble 1 n

#fh_prog bleP := EraseProof.MachineEnv.k1ble 2

/-- The front source of `Nat.ble 1 2` over the closure of `k1ble`. -/
def bleS : FrontSrc := ⟨bleP_names, viewOf bleP_decls bleP_ext bleP_inl, cfgK, ble_e⟩

-- The environment and name table `frontGen` generates for `bleS`.
#env_lit bleLit := litGen 300 300 bleS over sigsOf bleS.P.length bleS.P

set_option maxHeartbeats 0 in
/-- Run 1: `frontGen` on `bleS` gives `bleLit`. -/
theorem bleLit_match : (litGen 300 300 bleS).map (litMatch · bleLit) = some true := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- Run 2: the checks of `MachineSrc` on `bleLit`. -/
theorem bleLitK :
    k1EnvL 300 bleS bleLit (bleLit.B 300 300 bleS) (hwfOf (litGen_of_match bleLit_match)) = true := by
  decide +kernel

/-- **Evaluated by the kernel** (runs 1 and 2). -/
theorem bleFrontEnv : k1EnvCheck 300 300 300 bleS = true :=
  k1EnvCheck_of_lit (litGen_of_match bleLit_match) bleLitK

/-- **A front program at `.machine` with `FrontHyp` and `MachineSrc`.** -/
theorem bleMachineSrc :
    ∃ p : Pipeline.FrontProg, p.P = bleS.P ∧ p.view = bleS.view ∧ p.cfg = bleS.cfg ∧
      p.lps = [] ∧ p.e = bleS.e ∧ Pipeline.FrontHyp p ∧ MachineSrc p.E p.B p.lps p.σ :=
  frontHyp_machineSrc_of_check bleFrontEnv

/-- `Nat.beq (Nat.add n 1) 3 && Nat.ble 1 n`: three kernel-table constants. -/
def k1ops (n : Nat) : Bool := Nat.beq (Nat.add n 1) 3 && Nat.ble 1 n

#fh_prog opsP := EraseProof.MachineEnv.k1ops 2

/-- The front source of `k1ops 2`. -/
def opsS : FrontSrc :=
  ⟨opsP_names, viewOf opsP_decls opsP_ext opsP_inl, cfgK,
    .app (.const ``EraseProof.MachineEnv.k1ops List.nil) (.lit (.natVal 2))⟩

-- The environment and name table `frontGen` generates for `opsS`.
#env_lit opsLit := litGen 300 300 opsS over sigsOf opsS.P.length opsS.P

set_option maxHeartbeats 0 in
/-- Run 1: `frontGen` on `opsS` gives `opsLit`. -/
theorem opsLit_match : (litGen 300 300 opsS).map (litMatch · opsLit) = some true := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- Run 2: the checks of `MachineSrc` on `opsLit`. -/
theorem opsLitK :
    k1EnvL 300 opsS opsLit (opsLit.B 300 300 opsS) (hwfOf (litGen_of_match opsLit_match)) = true := by
  decide +kernel

/-- **`k1ops 2`, evaluated by the kernel** (runs 1 and 2): `Nat.add`, `Nat.beq` and
`Nat.ble` with their equations checked by `SlowF`. -/
theorem opsFrontEnv : k1EnvCheck 300 300 300 opsS = true :=
  k1EnvCheck_of_lit (litGen_of_match opsLit_match) opsLitK

/-- **A second front program with `FrontHyp` and `MachineSrc`.** -/
theorem opsMachineSrc :
    ∃ p : Pipeline.FrontProg, p.P = opsS.P ∧ p.view = opsS.view ∧ p.cfg = opsS.cfg ∧
      p.lps = [] ∧ p.e = opsS.e ∧ Pipeline.FrontHyp p ∧ MachineSrc p.E p.B p.lps p.σ :=
  frontHyp_machineSrc_of_check opsFrontEnv

end EraseProof.MachineEnv
