import Middle.ComposeK.PrimArity.LitsA

/-! # The environment of `arityMain`: runs 10 and 9

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Arity

open Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_base L10 l10 : arityA, 10, 10
#ckpt_step L9 l9 from L10 l10 : arityA, 10, 9

end Middle.Prim.Arity
