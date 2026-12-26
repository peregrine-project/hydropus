import Middle.ComposeK.Iface18.ProgsGcd
import Middle.ComposeK.Iface18.Ckpt

/-! # `gcdMain 6`: the front conditions and the run of the compiler

Counterpart: none (a test program). -/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv EraseProof.MachineEnv.DivM

namespace Middle.Prim.Gcd

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

set_option Elab.async false

theorem gcd_front : frontCHB gcdA = true := by decide +kernel
theorem gcd_run : (runKE 3 gcdA).isSome = true := by decide +kernel

/-- The axioms of the compiled program: theorems of Lean. -/
theorem gcdA_axioms : (gcdA.P.filterMap fun | .axiomInfo v => some v.name | _ => none).length = 11 := by
  decide +kernel

end Middle.Prim.Gcd
