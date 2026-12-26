import Middle.ComposeK.Iface18.CmpValue

/-! # The checks at `beqIf 2`

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface18

set_option Elab.async false

theorem beqIf_test : TestOn cmp_env (atN ``Iface16.beqIf 2) 0 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Middle.ComposeK.Iface18
