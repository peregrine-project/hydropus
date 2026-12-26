import Middle.ComposeK.Iface18.Env.Lits

/-! # The environment of the small programs that compare: runs 12 to 10

`gₖ`: the generation succeeds on the program without its newest `10 * k` items, with the data of the literal
`Gₖ` (`Ckpt.lean`, `Env/Lits.lean`). The runs of one module are elaborated one after another
(`Elab.async false`), since together they need too much memory.

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

set_option Elab.async false

#ckpt_base G12 g12 : cmpP, 10, 12
#ckpt_step G11 g11 from G12 g12 : cmpP, 10, 11
#ckpt_step G10 g10 from G11 g11 : cmpP, 10, 10

end Middle.ComposeK.Iface18
