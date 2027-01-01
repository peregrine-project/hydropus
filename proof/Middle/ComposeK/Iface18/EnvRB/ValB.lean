import Middle.ComposeK.Iface18.EnvRB.Gen5
import Middle.ComposeK.Iface18.EnvRB.Queries

/-! # The value of `rbLtMain 2`: the conversion checks at `insLt`

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface18

open Middle.ComposeK.Iface19

set_option Elab.async false

theorem rb_q3 : askAt rbP rbQ R0.E gen_rbP.props.2 R0.B 3 = true := by decide +kernel
theorem rb_q4 : askAt rbP rbQ R0.E gen_rbP.props.2 R0.B 4 = true := by decide +kernel
theorem rb_q5 : askAt rbP rbQ R0.E gen_rbP.props.2 R0.B 5 = true := by decide +kernel

end Middle.ComposeK.Iface18
