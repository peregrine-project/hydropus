import Middle.ComposeK.PrimArity.GenA0

/-! # The environment of `arityMain`: runs 8 and 7

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Arity

open Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step L8 l8 from L9 l9 : arityA, 10, 8
#ckpt_step L7 l7 from L8 l8 : arityA, 10, 7

end Middle.Prim.Arity
