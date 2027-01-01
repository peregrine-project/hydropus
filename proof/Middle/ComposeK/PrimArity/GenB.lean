import Middle.ComposeK.PrimArity.GenA
import Middle.ComposeK.PrimArity.LitsB

/-! # The environment of `arityMain`: runs 6 to 4

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Arity

open Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step L6 l6 from L7 l7 : arityA, 10, 6
#ckpt_step L5 l5 from L6 l6 : arityA, 10, 5
#ckpt_step L4 l4 from L5 l5 : arityA, 10, 4

end Middle.Prim.Arity
