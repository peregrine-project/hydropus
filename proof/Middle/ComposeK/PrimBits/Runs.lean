import Middle.ComposeK.PrimBits.Env

/-!
# The three runs of a comparison, as commands

`#dec_prop h o`, `#dec_pf h o`, `#dec_eqn h o`: the theorem `h` that the fields `prop`, `pf`, `eqn` of `DecAt` hold for the
comparison `o` in `L0`. A theorem for each, as the allocations of a run count against the heartbeats of its declaration.

Counterpart: none.
-/

open Lean EraseProof EraseProof.Machine EraseProof.MachineEnv
open EraseProof.Machine.NV Middle.ComposeK.Iface18 Middle.FrontProg.EnvLit

namespace Middle.Prim.Bits

macro "#dec_prop " h:ident o:term:max : command =>
  `(theorem $h : decPart L0.E L0.B $o (fun ηN h => typedB 300 300 L0.E hE0 L0.B (pDec (DecOp.op $o)) (tyP3 ηN h)) = true := by
      decide +kernel)

macro "#dec_pf " h:ident o:term:max : command =>
  `(theorem $h : decPart L0.E L0.B $o (fun ηN h => typedB 300 300 L0.E hE0 L0.B (hDec (DecOp.op $o)) (tyP3 ηN h)) = true := by
      decide +kernel)

macro "#dec_eqn " h:ident o:term:max : command =>
  `(theorem $h : decPart L0.E L0.B $o (fun ηN _ => eqnB 300 300 L0.E hE0 L0.B ηN (DecOp.op $o)) = true := by
      decide +kernel)

end Middle.Prim.Bits
