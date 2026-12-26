import Middle.ComposeK.Iface18.CmpValue

/-! # The checks at `ltIf 2`

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface18

set_option Elab.async false

theorem ltIf_test : TestOn cmp_env (atN ``Iface16.ltIf 2) 2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Middle.ComposeK.Iface18
