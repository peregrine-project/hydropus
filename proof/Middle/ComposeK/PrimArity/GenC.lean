import Middle.ComposeK.PrimArity.GenB

/-! # The environment of `arityMain`: runs 3 and 2

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Arity

open Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step L3 l3 from L4 l4 : arityA, 10, 3
#ckpt_step L2 l2 from L3 l3 : arityA, 10, 2

end Middle.Prim.Arity
