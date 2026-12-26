import Middle.ComposeK.Iface19.EnvCB.Gen5

/-! # The value of the benchmark `const_fold`: conversion checks 3 to 5

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

set_option Elab.async false

theorem cb_q3 : askAt cbP cbQ J0.E gen_cbP.props.2 J0.B 3 = true := by decide +kernel
theorem cb_q4 : askAt cbP cbQ J0.E gen_cbP.props.2 J0.B 4 = true := by decide +kernel
theorem cb_q5 : askAt cbP cbQ J0.E gen_cbP.props.2 J0.B 5 = true := by decide +kernel

end Middle.ComposeK.Iface19
