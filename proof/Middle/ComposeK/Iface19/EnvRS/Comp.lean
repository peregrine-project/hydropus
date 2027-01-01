import Middle.Feat.TypOnce.RunSplit
import Middle.ComposeK.Iface19.EnvRS.CompA
import Middle.ComposeK.Iface19.EnvRS.CompB
import Middle.ComposeK.Iface19.EnvRS.CompC
import Middle.ComposeK.Iface19.EnvRS.CompD
import Middle.ComposeK.Iface19.EnvRS.CompE

/-! # The benchmark `rbmap_beans`: the run of the compiler

Counterpart: none (a test program). -/

namespace Middle.ComposeK.Iface19

open Middle.Feat.TypOnce

theorem rs_run : (Middle.ComposeK.Iface15.runKE 3 rsP).isSome = true :=
  runKE_of_parts (runFront_of rs_K1 rs_eta) rs_mid rs_guard
    (runBack_of rs_codes rs_namesC rs_chainA rs_chainC rs_chainB)

end Middle.ComposeK.Iface19
