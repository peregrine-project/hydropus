import EraseProof.MachineEnv.EvalFront
import Middle.FrontProg.EnvLit.Gen

/-!
# `Nat.pow` with `MachineSrc`

`k1pow 2 := Nat.beq (Nat.pow 2 2) 4` over Lean's own declarations (`#fh_prog`), whose
program declares `Nat.pow`, `Nat.mul`, `Nat.add` and `Nat.beq`. The kernel runs `frontGen` against
the literal `powLit` (`powLit_match`) and the checks of `MachineSrc` on it (run 2,
`powLitK`); `powFrontEnv` gives `k1EnvCheck`, `powMachineSrc` a front program with `FrontHyp` and
`MachineSrc`. `EraseProof.MachineEnv.EvalAll` imports this module.

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.Test Middle.FrontProg.EnvLit

namespace EraseProof.MachineEnv

/-- `Nat.beq (Nat.pow n 2) 4`: `Nat.pow`, with `Nat.mul` and `Nat.add` through which it steps. -/
def k1pow (n : Nat) : Bool := Nat.beq (Nat.pow n 2) 4

#fh_prog powP := EraseProof.MachineEnv.k1pow 2

/-- The front source of `k1pow 2`. -/
def powS : FrontSrc :=
  ⟨powP_names, viewOf powP_decls powP_ext powP_inl, cfgK,
    .app (.const ``EraseProof.MachineEnv.k1pow List.nil) (.lit (.natVal 2))⟩

-- The environment and name table `frontGen` generates for `powS`.
#env_lit powLit := litGen 300 300 powS over sigsOf powS.P.length powS.P

set_option maxHeartbeats 0 in
/-- Run 1: `frontGen` on `powS` gives `powLit`. -/
theorem powLit_match : (litGen 300 300 powS).map (litMatch · powLit) = some true := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- Run 2: the checks of `MachineSrc` on `powLit`. -/
theorem powLitK :
    k1EnvL 300 powS powLit (powLit.B 300 300 powS) (hwfOf (litGen_of_match powLit_match)) = true := by
  decide +kernel

/-- **`Nat.pow`, evaluated by the kernel**: the checks of `MachineSrc` on `k1pow 2`,
whose program declares `Nat.pow`, `Nat.mul`, `Nat.add` and `Nat.beq`. (runs 1 and 2 on the literal `powLit`). -/
theorem powFrontEnv : k1EnvCheck 300 300 300 powS = true :=
  k1EnvCheck_of_lit (litGen_of_match powLit_match) powLitK

/-- **A front program with `FrontHyp` and `MachineSrc` that declares `Nat.pow`.** -/
theorem powMachineSrc :
    ∃ p : Pipeline.FrontProg, p.P = powS.P ∧ p.view = powS.view ∧ p.cfg = powS.cfg ∧
      p.lps = [] ∧ p.e = powS.e ∧ Pipeline.FrontHyp p ∧ MachineSrc p.E p.B p.lps p.σ :=
  frontHyp_machineSrc_of_check powFrontEnv

end EraseProof.MachineEnv
