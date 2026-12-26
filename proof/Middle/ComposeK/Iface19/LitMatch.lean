import Middle.ComposeK.Iface18.CmpValue

/-!
# The checks at `litMatch 2`

`litMatch` has the literal cases `0`, `2`, `5` and a default. At a literal case the branch is a cast along a proof
of an equation between literals, evaluated by `SrcEvalMA.recProof`. `LitMatch5.lean` and `LitMatch0.lean` have the
other two cases, a module each because of the time of the kernel runs. Counterpart: none (a test program).
-/

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface18

set_option Elab.async false

theorem litMatch2_test : TestOn cmp_env (atN ``Iface16.litMatch 2) 7 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Middle.ComposeK.Iface19
