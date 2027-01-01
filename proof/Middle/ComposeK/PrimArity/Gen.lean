import Middle.ComposeK.PrimArity.GenC

/-! # The environment of `arityMain 20`: runs 1 and 0

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.Prim.Arity

open Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_step L1 l1 from L2 l2 : arityA, 10, 1
#ckpt_step L0 l0 from L1 l1 : arityA, 10, 0

/-- The generation of the environment succeeds, with the data of `L0`. -/
theorem gen_arityA : OkAt arityA.P L0 := l0

end Middle.Prim.Arity
