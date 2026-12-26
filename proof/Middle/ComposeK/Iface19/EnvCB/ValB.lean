import Middle.ComposeK.Iface19.EnvCB.Gen5

/-! # The value of the benchmark `const_fold`: conversion checks 6 to 12

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

set_option Elab.async false

theorem cb_q6 : askAt cbP cbQ J0.E gen_cbP.props.2 J0.B 6 = true := by decide +kernel
theorem cb_q7 : askAt cbP cbQ J0.E gen_cbP.props.2 J0.B 7 = true := by decide +kernel
theorem cb_q8 : askAt cbP cbQ J0.E gen_cbP.props.2 J0.B 8 = true := by decide +kernel
theorem cb_q9 : askAt cbP cbQ J0.E gen_cbP.props.2 J0.B 9 = true := by decide +kernel
theorem cb_q10 : askAt cbP cbQ J0.E gen_cbP.props.2 J0.B 10 = true := by decide +kernel
theorem cb_q11 : askAt cbP cbQ J0.E gen_cbP.props.2 J0.B 11 = true := by decide +kernel
theorem cb_q12 : askAt cbP cbQ J0.E gen_cbP.props.2 J0.B 12 = true := by decide +kernel

end Middle.ComposeK.Iface19
