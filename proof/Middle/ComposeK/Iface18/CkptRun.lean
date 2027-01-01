import EraseProof.Machine.Iface17.RecHookB
import Middle.ComposeK.Iface15.EvalMA
import Middle.ComposeK.Iface18.CkptGen

/-!
# The hook and the value on the last literal

* `hookOn`: the hook at the recursors, on an environment;
* `evalOn`: the run of the source evaluator, on an environment.

The modules with these checks (`Env*/{Hook,Val}`) import this file. It imports neither the compiler nor the checks of the
operations.

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Closed
open EraseProof.Machine EraseProof.ProgModel.Gen Pipeline.Spec
open Metalean (EnvWF Env Sigs)

namespace Middle.ComposeK.Iface18

open Middle.ComposeK.Iface15

/-- The hook at the recursors, on an environment. -/
def hookOn (s : FrontSrc) (ζ : Sigs) (E : Env ζ) (_ : EnvWF E) (B : Binds ζ) : Bool :=
  match collectDepsMachine s.view s.cfg s.e with
  | .ok D => EraseProof.Machine.Iface17.recHookB s.view s.cfg E B D
  | .error _ => false

/-- The run of the source, on an environment. -/
def evalOn (s : FrontSrc) (fuel n : Nat) (ζ : Sigs) (E : Env ζ) (hE : EnvWF E) (B : Binds ζ) : Bool :=
  runsTo (evalMA (evalEnvOf s.view s.cfg s.P) (cvOf 300 300 E B hE (evalEnvOf s.view s.cfg s.P)) fuel
    s.e) n

end Middle.ComposeK.Iface18
