import Middle.ComposeK.Iface18.CkptGen
import Middle.ComposeK.PrimArity.Prog

/-! # The environment of `arityMain`: the literals 4 to 0

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Arity

open Middle.ComposeK.Iface18

#ckpt_lit L4 : arityA, 10, 4
#ckpt_lit L3 : arityA, 10, 3
#ckpt_lit L2 : arityA, 10, 2
#ckpt_lit L1 : arityA, 10, 1
#ckpt_lit L0 : arityA, 10, 0

end Middle.Prim.Arity
