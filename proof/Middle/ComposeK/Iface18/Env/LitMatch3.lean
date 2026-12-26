import Middle.ComposeK.Iface18.CmpValue

/-! # The checks at `litMatch 3`

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface18

set_option Elab.async false

theorem litMatch3_test : TestOn cmp_env (atN ``Iface16.litMatch 3) 0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Middle.ComposeK.Iface18
