import Middle.Feat.TypOnce.RunSplit
import Middle.ComposeK.Iface19.EnvCB.CompA
import Middle.ComposeK.Iface19.EnvCB.CompB
import Middle.ComposeK.Iface19.EnvCB.CompE

/-! # The benchmark `const_fold`: the run of the compiler

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

open Middle.Feat.TypOnce

theorem cb_run : (Middle.ComposeK.Iface15.runKE 3 cbP).isSome = true :=
  runKE_of_parts (runFront_of cb_K1 cb_eta) cb_mid cb_guard
    (runBack_of cb_codes cb_namesC cb_chainA cb_chainC cb_chainB)

end Middle.ComposeK.Iface19
