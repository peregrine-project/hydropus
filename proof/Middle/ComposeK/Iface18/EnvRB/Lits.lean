import Middle.ComposeK.Iface18.CkptGen
import Middle.ComposeK.Iface18.ReplCF

/-! # The environment of `rbLtMain`: the literals

As `Env/Lits.lean`.

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

#ckpt_lit R10 : rbP, 10, 10
#ckpt_lit R9 : rbP, 10, 9
#ckpt_lit R8 : rbP, 10, 8
#ckpt_lit R7 : rbP, 10, 7
#ckpt_lit R6 : rbP, 10, 6
#ckpt_lit R5 : rbP, 10, 5
#ckpt_lit R4 : rbP, 10, 4
#ckpt_lit R3 : rbP, 10, 3
#ckpt_lit R2 : rbP, 10, 2
#ckpt_lit R1 : rbP, 10, 1
#ckpt_lit R0 : rbP, 10, 0

end Middle.ComposeK.Iface18
