import Middle.ComposeK.Iface18.EnvRB.Gen5

/-! # The value of `rbLtMain 2`

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface18

theorem rb_value : evalOn rbP 400 3 R0.ζ R0.E gen_rbP.props.2 R0.B = true := by decide +kernel

end Middle.ComposeK.Iface18
