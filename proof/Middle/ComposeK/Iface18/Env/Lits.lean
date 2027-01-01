import Middle.ComposeK.Iface18.CkptGen
import Middle.ComposeK.Iface18.Repl

/-! # The environment of the small programs that compare: the literals

`Gₖ`: the data of the environment of the program without its newest `10 * k` items, computed by the
compiled generator. `Gen1` to `Gen6` prove that the kernel's generation gives the same.

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

/-- The program; the main term plays no part here. -/
def cmpP : FrontSrc := cmpS (.sort .zero)

#ckpt_lit G12 : cmpP, 10, 12
#ckpt_lit G11 : cmpP, 10, 11
#ckpt_lit G10 : cmpP, 10, 10
#ckpt_lit G9 : cmpP, 10, 9
#ckpt_lit G8 : cmpP, 10, 8
#ckpt_lit G7 : cmpP, 10, 7
#ckpt_lit G6 : cmpP, 10, 6
#ckpt_lit G5 : cmpP, 10, 5
#ckpt_lit G4 : cmpP, 10, 4
#ckpt_lit G3 : cmpP, 10, 3
#ckpt_lit G2 : cmpP, 10, 2
#ckpt_lit G1 : cmpP, 10, 1
#ckpt_lit G0 : cmpP, 10, 0

end Middle.ComposeK.Iface18
