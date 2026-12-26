import Middle.ComposeK.Iface19.EnvCB.Gen5

/-! # The value of the benchmark `const_fold`: conversion checks 0 to 2

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

set_option Elab.async false

theorem cb_q0 : askAt cbP cbQ J0.E gen_cbP.props.2 J0.B 0 = true := by decide +kernel
theorem cb_q1 : askAt cbP cbQ J0.E gen_cbP.props.2 J0.B 1 = true := by decide +kernel
theorem cb_q2 : askAt cbP cbQ J0.E gen_cbP.props.2 J0.B 2 = true := by decide +kernel

end Middle.ComposeK.Iface19
