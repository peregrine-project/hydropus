import Middle.ComposeK.Iface18.CkptGen
import Middle.ComposeK.Iface18.ReplCF

/-! # The environment of `constFoldMain`: the literals

As `Env/Lits.lean`.

Counterpart: none (a test program). -/

open Lean EraseProof Middle.FrontProg.EnvLit Middle.FrontProg.Closed EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface18

#ckpt_lit K9 : cfP, 10, 9
#ckpt_lit K8 : cfP, 10, 8
#ckpt_lit K7 : cfP, 10, 7
#ckpt_lit K6 : cfP, 10, 6
#ckpt_lit K5 : cfP, 10, 5
#ckpt_lit K4 : cfP, 10, 4
#ckpt_lit K3 : cfP, 10, 3
#ckpt_lit K2 : cfP, 10, 2
#ckpt_lit K1 : cfP, 10, 1
#ckpt_lit K0 : cfP, 10, 0

end Middle.ComposeK.Iface18
