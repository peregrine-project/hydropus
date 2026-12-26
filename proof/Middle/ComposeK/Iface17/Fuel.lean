import EraseProof.Machine.Iface2.OpTypes
import EraseProof.MachineEnv.Assembly
import Middle.ComposeK.Iface15.EvalRuns

/-!
# The checks on a generated front program, with the fuels as parameters

`genB k' fuel n r` joins three checks on a generated front program `r`: `MachineSrc` (`k1EnvB`), the types
of the operations (`opTypesR`), and the evaluation of the main term to `n` (`evalRunRK`). It takes the
generated program as an argument, so it does not depend on the generator that gave it.

Counterpart: none.
-/

open EraseProof.Machine EraseProof.MachineEnv
open Middle.FrontProg.Closed Middle.ComposeK.Iface15

namespace Middle.ComposeK.Iface17

/-- The checks on a generated front program: `MachineSrc`, the types of the operations, and the source
value `n`; `k'` is the fuel of the checks, `fuel` the one of the evaluation. -/
def genB (k' fuel n : Nat) {s : FrontSrc} (r : FrontOK s) : Bool :=
  (k1EnvB k' r && EraseProof.Machine.Iface2.opTypesR k' r) && evalRunRK k' k' fuel n r

end Middle.ComposeK.Iface17
