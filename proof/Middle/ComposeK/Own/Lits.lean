import Middle.ComposeK.Own.Progs

/-! # The environment of `listMain`: the literals

`Lₖ`: the data of the environment of the program without its newest `10 * k` items, computed by the compiled
generator (`Iface18/Ckpt.lean`). `GenA` and `GenB` prove that the kernel's generation gives the same.

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Own

open Middle.ComposeK.Iface18

#ckpt_lit L6 : listMainS, 10, 6
#ckpt_lit L5 : listMainS, 10, 5
#ckpt_lit L4 : listMainS, 10, 4
#ckpt_lit L3 : listMainS, 10, 3
#ckpt_lit L2 : listMainS, 10, 2
#ckpt_lit L1 : listMainS, 10, 1
#ckpt_lit L0 : listMainS, 10, 0

end Middle.ComposeK.Own
