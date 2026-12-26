import LcnfProof.PassBN.Hub
import LcnfProof.PassBN.Instance

/-!
# The instances through `lbox_to_pure_num`

For each program of `Instance.lean`: the λ□ derivation under `LBEvalD RNat` (kernel
runs of `evalD`, `evalD_sound`), the λ□env derivation (kernel runs of a fuel evaluator), and
`lbox_to_pure_num`: the λpure program of pass B returns the number.
-/

open Lean EraseProof LcnfProof.LBEnv LcnfProof.Impure LcnfProof.PassB AsmNat AsmNat.NonVacuity

namespace LcnfProof.PassB.N.Instance

theorem pure1 : ∃ n, Impure.evalDecl (progOfDecls out1.decls) n mainName = .ok (.num v1) :=
  lbox_to_pure_num AsmNat.NonVacuity.eval1 ⟨_, Instance.eval1, decV_encV v1⟩ passBOut1 input1

theorem pure2 : ∃ n, Impure.evalDecl (progOfDecls out2.decls) n mainName = .ok (.num v2) :=
  lbox_to_pure_num AsmNat.NonVacuity.eval2 ⟨_, Instance.eval2, decV_encV v2⟩ passBOut2 input2

theorem pureC :
    ∃ n, Impure.evalDecl (progOfDecls outC.decls) n mainName = .ok (.num (2 ^ 100 + 2)) :=
  lbox_to_pure_num (evalD_sound hrunC) ⟨_, evalC, decV_encV _⟩ passBOutC inputC

theorem pure3 :
    ∃ n, Impure.evalDecl (progOfDecls out3.decls) n mainName = .ok (.num (2 ^ 70)) :=
  lbox_to_pure_num lbEvalD3 ⟨_, eval3, decV_encV _⟩ passBOut3 input3

end LcnfProof.PassB.N.Instance
