import Middle.ComposeK.Iface18.CkptRun
import Middle.ComposeK.Iface18.EnvCF.Gen4

/-! # The value of `constFoldMain 1`

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface18

theorem cf_value : evalOn cfP 400 4 K0.ζ K0.E gen_cfP.props.2 K0.B = true := by decide +kernel

end Middle.ComposeK.Iface18
