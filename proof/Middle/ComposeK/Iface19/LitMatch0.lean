import Middle.ComposeK.Iface18.CmpValue

/-! # The checks at `litMatch 0`

See `LitMatch.lean`. Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

set_option Elab.async false

theorem litMatch0_test : TestOn cmp_env (atN ``Iface16.litMatch 0) 5 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Middle.ComposeK.Iface19
