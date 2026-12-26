import EraseProof.MachineEnv.EnvBuildLit
import Middle.ComposeK.Iface17.ChainH

/-!
# The compiler theorem with a value, for programs with large literals

`leanVeirValue_of_genHB` (`ChainH.lean`) is the compiler theorem at a typed front program and its
checks. The generator `frontGenL` (`EraseProof/MachineEnv/EnvBuildLit.lean`) makes the typed front
program and types each large literal as a variable, so its fuel does not grow with the literals.
`leanVeirValue_ofHL` combines the two. A constructor may have its fields in any order; a recursive
field before an ordinary one, as in `node (left : Tree) (key : Nat) (right : Tree)`, is admitted.
-/

open Middle.FrontProg.Inst Middle.FrontProg.Closed
open EraseProof.MachineEnv EraseProof.MachineEnv.Lit

namespace Middle.ComposeK.Iface17

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface16

/-- The checks `genHB` on the front program that `frontGenL` generates from the source. -/
def envValBHL (k tk k' fuel n : Nat) (s : FrontSrc) : Bool :=
  k1EnvRunL (fun r => genHB k' fuel n r) k tk s

/-- **The compiler theorem with a value, with the generator that types large literals as
variables.** -/
theorem leanVeirValue_ofHL {s : FrontSrc} {k tk k' fuel n n₀ : Nat} (hcfg : s.cfg = cfgK)
    (he : envValBHL k tk k' fuel n s = true) (hc : frontCHB s = true)
    (hr : (runKE n₀ s).isSome = true) : LeanVeirValue s n₀ n := by
  unfold envValBHL k1EnvRunL at he
  split at he
  · rename_i r _
    exact leanVeirValue_of_genHB r hcfg he hc hr
  · cases he

end Middle.ComposeK.Iface17
