import Middle.ComposeK.Iface18.CmpValue

/-! # The checks at `sortMain 2`

A theorem for each check: together they exceed the heartbeats of one declaration.

Counterpart: none (a test program). -/

open EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.ComposeK.Iface18

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17

set_option Elab.async false

/-- `sortMain 2`. -/
def sortP : Middle.FrontProg.Closed.FrontSrc := withMain cmpP (atN ``sortMain 2)

theorem sort_main : mainB 300 300 G0.E G0.B gen_cmpP.props.2 (atN ``sortMain 2) = true := by decide +kernel
theorem sort_hook : hookOn sortP G0.ζ G0.E gen_cmpP.props.2 G0.B = true := by decide +kernel
theorem sort_value : evalOn sortP 400 1 G0.ζ G0.E gen_cmpP.props.2 G0.B = true := by decide +kernel
theorem sort_front : frontCHB sortP = true := by decide +kernel
theorem sort_run : (runKE 3 sortP).isSome = true := by decide +kernel

theorem sort_test : TestOn cmp_env (atN ``sortMain 2) 1 :=
  ⟨sort_main, sort_hook, sort_value, sort_front, sort_run⟩

end Middle.ComposeK.Iface18
