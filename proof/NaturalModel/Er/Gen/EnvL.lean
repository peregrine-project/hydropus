import NaturalModel.Er.Gen.WalkFull
import EraseProof.MachineEnv.EnvBuildD

/-!
# The environment of the class, with lazy unfolding

`buildEnvL`: the environment of `buildEnvQ` for the total theorems. If `k` is a budget (from `SlowW.wOff` on), then each declaration
is first checked by the step of the driver, with lazy unfolding (`stepDeclD`): Lean's proofs of the equations of `WellFounded.fix`
need it. The derivation is part of the result, so the choice of the checker changes only which programs are accepted.

It is a module of its own since the module of `stepDeclD` makes the name `Expr` ambiguous in the modules below it.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean EraseProof
open EraseProof.ProgModel.Gen

/-- The environment of the program `P`: `buildEnvW` with lazy unfolding for a budget `k`, and with `stepDecl` for a depth or if
the lazy step refuses. The fuels of the lazy step are those of the driver, at most 3000 (`driverFuels`): at 10000 a declaration on `Char` needs
more than 10 GB. -/
def buildEnvL (k fuel : Nat) (P : List ConstantInfo) : Except String (GEnv P) :=
  if ProgModel.SlowW.wOff ≤ k then
    buildEnvW (fun g ci =>
      match MachineEnv.Lazy.firstOk (MachineEnv.Lazy.stepDeclD g ci) (300 :: min 3000 (k - ProgModel.SlowW.wOff) :: .nil) with
      | .ok g' => .ok g'
      | .error _ => stepDecl k k g ci) k fuel P
  else buildEnvQ k fuel P

end NaturalModel.E4.Gen
