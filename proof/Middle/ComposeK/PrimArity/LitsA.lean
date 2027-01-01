import Middle.ComposeK.Iface18.CkptGen
import Middle.ComposeK.PrimArity.Prog

/-! # The environment of `arityMain`: the literals 10 to 5

As `Iface18/EnvGcd/Lits.lean`, in two modules. Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Arity

open Middle.ComposeK.Iface18

#ckpt_lit L10 : arityA, 10, 10
#ckpt_lit L9 : arityA, 10, 9
#ckpt_lit L8 : arityA, 10, 8
#ckpt_lit L7 : arityA, 10, 7
#ckpt_lit L6 : arityA, 10, 6
#ckpt_lit L5 : arityA, 10, 5

end Middle.Prim.Arity
