import Middle.Feat.Nat.Emit
import Middle.Feat.Nat.KSem
import Middle.Feat.Nat.Unary

/-!
# The feature card `nat` on the builtin table

The card `nat` of the feature-card design: every `Nat` entry of the builtin table
`builtinTbl` (`natTblPart`) with the columns that the stages of the route read, and
one lemma per column proved once per entry:

* the source specification and the λ□ realiser, pass B's λpure builtin and λpure's semantics
  (`BuiltinOp.Sound`);
* the emitter's word operation and the runtime handlers it calls: the knot step per builtin
  (`prim_of_xprimsN`) and `EmitSoundT`, the knot step without the whole-module check `primsXB`
  (`emitSound_of_tbl`, `Emit.lean`);
* the kernel semantics: `BuiltinOp.kdef` (the binary meaning of the entry's kernel definition)
  and `opSem_of_tbl` (`OpSem` of the entry's constant on every environment that passes the
  entry's decided check `kEnvB`; `Nat.add`, `Nat.sub`, `Nat.mul`), `KSem.lean`;
* the unary implementation: `BuiltinOp.unary` (the form of the program's unary λ□ body of the
  entry and its check) and `primRun_of_tbl` (`PrimRun` from it), `primsB_soundR_tbl`
  (`primsB_soundR` with its three hypotheses discharged by the table), `Unary.lean`;
* `NatOp.Correct`, the bundle, and `natTbl_correct`.

Counterpart: CertiRocq's LambdaANF primitives (`Eprim` with the table `prim_funs`: one semantics
per primitive, read by every ANF pass and by the C back end).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.RtHandlers PureVeir

namespace Middle.Feat.Nat

theorem mem_builtinTbl_of_nat {op : Middle.Feat.Builtin.BuiltinOp}
    (h : op ∈ Middle.Feat.Builtin.natTblPart) : op ∈ Middle.Feat.Builtin.builtinTbl := by
  unfold Middle.Feat.Builtin.builtinTbl
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

end Middle.Feat.Nat
