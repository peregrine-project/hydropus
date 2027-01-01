import Middle.ComposeK.Iface18.EnvRB.Gen5
import Middle.ComposeK.Iface18.EnvRB.Queries

/-! # The value of `rbLtMain 2`: the conversion checks at `RB.sum`

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface18

open Middle.ComposeK.Iface19

set_option Elab.async false

theorem rb_q6 : askAt rbP rbQ R0.E gen_rbP.props.2 R0.B 6 = true := by decide +kernel
theorem rb_q7 : askAt rbP rbQ R0.E gen_rbP.props.2 R0.B 7 = true := by decide +kernel
theorem rb_q8 : askAt rbP rbQ R0.E gen_rbP.props.2 R0.B 8 = true := by decide +kernel

end Middle.ComposeK.Iface18
