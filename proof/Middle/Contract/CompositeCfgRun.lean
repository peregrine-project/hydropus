import Middle.Contract.Composite
import Middle.InstSpec.Prune
import Middle.InstSpec.Chain
import Middle.FrontProg.Front
import Middle.FrontProg.Closed.BigLit
import Middle.Contract.RunOOM

/-!
# The emitter's theorem with out of memory on the run

The emitter's theorem says "out of memory, or a result that represents the value", where "out of memory"
(`OutOfMemory`) is a property of a model of the run. `RunOOM` is the same property of VeIR's run itself.

* `emit_contract_correct_run3_of`: from the emitter's theorem `EmitContractStatement`, one of three
  outcomes: the run fails, it returns a result that represents the λpure value, or the model is out of
  memory while the run does not fail;
* `emit_contract_correct_run3_cfg`: the same from the statement of the code-level simulation
  (`SimCfgStatement`);
* `emit_contract_correct_run_of_run3`: `ModelAdequate`, which is a hypothesis here, excludes the third
  outcome.
-/


open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat AsmNat.Machine
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E E2E.NatW E2E.NatE2E

namespace Middle.Contract

open LcnfProof.Impure
open RuntimeContract

/-! ## The emitter's theorem without the open step

Without `ModelAdequate`, the run fails, or it returns a result that represents the λpure value,
or the model runs out of memory at every fuel while the run does not fail: the last disjunct is
the gap that the open step closes (`ModelAdequate` excludes it). -/

/-- **The three outcomes of the run**, from the statement `EC` of the back end's theorem. -/
theorem emit_contract_correct_run3_of (EC : EmitContractStatement) (C : RuntimeContract) (l : Nat)
    {ds : Array (Decl .impure)} {q : VProgN} {n : Nat} {w : LcnfProof.Impure.IVal}
    (hk : emitCheckN l ds = true) (hq : emitCompileN ds = .ok q)
    (hw : LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) n
      LcnfProof.PassB.mainName = .ok w) :
    C.RunOOM q l ∨ (∃ r, C.runProgram q l = .ok r ∧ C.Represents ds w r) ∨
      (C.OutOfMemory q l ∧ ¬ C.RunOOM q l) := by
  by_cases hR : C.RunOOM q l
  · exact .inl hR
  · rcases EC C l ds q n w hk hq hw with hO | hr
    · exact .inr (.inr ⟨hO, hR⟩)
    · exact .inr (.inl hr)

/-- **The three outcomes of the run**, from the statement of the code-level simulation. -/
theorem emit_contract_correct_run3_cfg (SIMC : SimCfgStatement) (C : RuntimeContract) (l : Nat)
    {ds : Array (Decl .impure)} {q : VProgN} {n : Nat} {w : LcnfProof.Impure.IVal}
    (hk : emitCheckN l ds = true) (hq : emitCompileN ds = .ok q)
    (hw : LcnfProof.Impure.evalDecl (LcnfProof.PassB.N.progOfDecls ds) n
      LcnfProof.PassB.mainName = .ok w) :
    C.RunOOM q l ∨ (∃ r, C.runProgram q l = .ok r ∧ C.Represents ds w r) ∨
      (C.OutOfMemory q l ∧ ¬ C.RunOOM q l) :=
  emit_contract_correct_run3_of (main_correct_of_cfg SIMC) C l hk hq hw

/-- With the open step the third outcome is excluded. -/
theorem emit_contract_correct_run_of_run3 {C : RuntimeContract} {l : Nat}
    {ds : Array (Decl .impure)} {q : VProgN} {w : LcnfProof.Impure.IVal}
    (h : C.RunOOM q l ∨ (∃ r, C.runProgram q l = .ok r ∧ C.Represents ds w r) ∨
      (C.OutOfMemory q l ∧ ¬ C.RunOOM q l))
    (hA : C.ModelAdequate q l) :
    C.RunOOM q l ∨ ∃ r, C.runProgram q l = .ok r ∧ C.Represents ds w r := by
  rcases h with h | h | ⟨hO, hR⟩
  · exact .inl h
  · exact .inr h
  · exact absurd (hA.fail_run hO) hR

/-! ## The composites -/

end Middle.Contract

section
open Lean Lean.Compiler.LCNF Erasure EraseProof LcnfProof.LBEnv EraseProof.Boundary AsmNat AsmNat.Machine
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline IRSem.LBox E2E E2E.NatW E2E.NatE2E

namespace Middle.InstSpec

open Middle.PG
open LcnfProof.PassB.N (LBEvalS RNatS evalS)

end Middle.InstSpec

end

section
open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E.NatW E2E.NatE2E
open LcnfProof.PassB.N (LBEvalS RNatS evalS evalS_sound)

namespace Middle.FrontProg

end Middle.FrontProg

end

section
open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E.NatW E2E.NatE2E
open LcnfProof.PassB.N (LBEvalS RNatS evalS evalS_sound)

namespace Middle.FrontProg.Closed

end Middle.FrontProg.Closed

end

section
open Lean Erasure EraseProof Metalean AsmNat
open EraseProof.ProgModel EraseProof.ProgModel.Gen EraseProof.ProgModel.SlowF
open LcnfProof.PassB.N (LBEvalS RNatS evalS evalS_sound)
open Middle.FrontProg

namespace Middle.FrontProg.Closed

open Lean.Compiler.LCNF Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E.NatW E2E.NatE2E

end Middle.FrontProg.Closed

end
