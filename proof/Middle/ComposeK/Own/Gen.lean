import Middle.ComposeK.Own.GenB

/-! # The environment of `listMain`

Counterpart: none (a test program). -/

open Middle.FrontProg.Closed

namespace Middle.ComposeK.Own

open Middle.ComposeK.Iface18

/-- The generation succeeds on the whole program, with the data of `L0`. -/
theorem gen_listS : OkAt listMainS.P L0 := l0

end Middle.ComposeK.Own
