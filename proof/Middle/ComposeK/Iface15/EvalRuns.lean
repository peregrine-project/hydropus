import LcnfProof.ProgModel.SrcEvalConv
import Middle.ComposeK.Iface15.EvalMA
import Middle.FrontProg.Closed.FrontCheck

/-!
# The run of the source evaluator at a generated front program

`evalRunRK`: the run of `evalMA` on the main term of a front source, in a generated environment, with
Metalean's conversion check (`cvOf`) at compiled pre-definitions. It is `true` when the run ends in the
literal `n`. The runs at concrete programs are in `Values.lean`.

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Closed
open EraseProof.Machine
open AsmNat Pipeline Pipeline.Spec EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface15

/-- The source evaluation of the main term to `n`, with the conversion check of the generated
environment at pre-definitions; `kc`, `tc` are the fuels of that check. -/
def evalRunRK (kc tc fuel n : Nat) {s : FrontSrc} (r : FrontOK s) : Bool :=
  let σ := evalEnvOf s.view s.cfg s.P
  runsTo (evalMA σ (cvOf kc tc r.1.E r.1.B r.2.2.2.2.2.2.hwf σ) fuel s.e) n

end Middle.ComposeK.Iface15
