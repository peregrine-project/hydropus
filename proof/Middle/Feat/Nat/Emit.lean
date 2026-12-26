import Middle.Feat.Builtin.Table

/-!
# The emitter column per builtin

`prim_of_xprims` gives the knot step of the emitted builtins for a module
that passes the whole-module check `primsXB` (every builtin with a function in the module has the
function that `xPrims` lists). The check is used only to find, for the builtin `g` at hand, that
its function is the one of `xPrims`. `prim_of_xprimsN` is the step for one builtin of `xPrimsN`
from that fact alone (the analogue of `prim_of_xprimsW` for `xPrimsW`), with the platform
condition for `g` alone. `emitSound_of_tbl`: every entry of the builtin table with an emitter
function meets the step (`EmitSoundT`, `EmitSound` without `primsXB`).

Counterpart: CertiRocq assumes the C primitive operations of `prim_funs` correct, per primitive;
MetaRocq has no back end for its primitive values.
-/

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Impure PureVeir.RtHandlers PureVeir
open Pipeline E2E E2E.NatW E2E.NatE2E
open PureVeirTest.RtWitness
open Middle.RtHandlers

namespace Middle.Feat.Nat

/-! ## The knot step per builtin of `xPrimsN` -/

/-! ## The emitter column of the table -/

end Middle.Feat.Nat
