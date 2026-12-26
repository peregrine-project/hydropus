import Middle.ComposeK.Iface18.Ckpt

/-!
# The generated environment in runs of chosen sizes

`k1EnvRun f 300 300 s` generates the environment of `s` and runs the check `f` on it, in one kernel
evaluation. The kernel keeps every intermediate term until the evaluation ends, so the memory is the sum over
all declarations, and each theorem about `s` generates the environment again. Here the generation is cut as in
`Iface18/Ckpt.lean`, but into runs of different sizes, since the cost of a declaration varies (the auxiliary
function of a tree insertion alone takes 2 GB).

* `restL ns P`: the program `P` without its newest items, cut off in the sizes `ns` (the last size
  first); `#cut_lit`, `#cut_base`, `#cut_step`: the literal and the runs.

Counterpart: none.
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed Middle.FrontProg.EnvLit
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV EraseProof.MachineEnv.DivM
open EraseProof.ProgModel.Gen

namespace Middle.ComposeK.Iface19

open Middle.ComposeK.Iface15 Middle.ComposeK.Iface17 Middle.ComposeK.Iface18

/-- `P` without its newest items, cut off in the sizes `ns`, the last one first. -/
def restL : List Nat → List ConstantInfo → List ConstantInfo
  | [], P => P
  | n :: ns, P => (cutN n (restL ns P)).2

/-- `#cut_lit L : s, [n₁, …]`: the literal `L` of `restL [n₁, …] s.P`. -/
macro "#cut_lit " L:ident " : " s:ident ", " ns:term : command =>
  `(#clit $L := clitRun 300 300 (restL $ns (FrontSrc.P $s)).length (restL $ns (FrontSrc.P $s)) over
      sigsOf (restL $ns (FrontSrc.P $s)).length (restL $ns (FrontSrc.P $s)))

/-- `#cut_base L h : s, ns`: the theorem `h : OkAt (restL ns s.P) L`, in one run. -/
macro "#cut_base " L:ident hL:ident " : " s:ident ", " ns:term : command =>
  `(theorem $hL : OkAt (restL $ns (FrontSrc.P $s)) $L := okAt_base (by decide +kernel))

/-- `#cut_step L h from L₀ h₀ : s, n, ns`: the theorem `h : OkAt (restL ns s.P) L`, by a run over `n` items
from the literal `L₀` of `restL (n :: ns) s.P`. -/
macro "#cut_step " L:ident hL:ident " from " L₀:ident h₀:ident " : " s:ident ", " n:num ", " ns:term :
    command =>
  `(theorem $hL : OkAt (restL $ns (FrontSrc.P $s)) $L :=
      okAt_step (n := $n) (L₀ := $L₀) $h₀ (by decide +kernel) (by decide +kernel))

end Middle.ComposeK.Iface19
