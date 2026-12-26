import EraseProof.Machine.Hyp

/-!
# The λ□ values that erase a literal

`isNum_erasesM'`: an erasure of a literal that is a λ□ value is the literal's encoding, under the
hypotheses of `MachineEnv` that the literal rules need. Every erasure of a literal evaluates to its
encoding (`erasesM_case_lit`, strong induction through the limb split), and `LBEvalS` is
deterministic (`AsmNat.LBEvalD.deterministic`), so a value among the erasures is the encoding.

Without these hypotheses the claim is false: if `σ` declares `Nat.add` and `Nat.shiftLeft` as
constructors, the limb split of a large literal is a λ□ value other than the encoding.
Counterpart: none (MetaRocq's `erases_firstorder` for the
inductive `nat`, `erasure/theories/ErasureCorrectness.v`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec

namespace EraseProof.Machine

/-- `LBEvalS` is deterministic (through `LBEvalD`). -/
theorem evalS_det' {t v₁ v₂ : LBTerm} {lenv : GlobalDeclarations}
    (h₁ : LBEvalS RNatS defaultFlags lenv t v₁) (h₂ : LBEvalS RNatS defaultFlags lenv t v₂) :
    v₁ = v₂ :=
  AsmNat.LBEvalD.deterministic h₁.toD h₂.toD

/-- **An erasure of a literal that is a λ□ value is the literal's encoding**, under hypotheses on
the kernel table and the λ□ environment. -/
theorem isNum_erasesM' : isNum_erasesM_statement' := by
  intro ζ E B lps σ lenv v vb n hT hN hadd hshl hv h hval _
  unfold IsNum at hv
  subst hv
  exact evalS_det' hval (erasesM_case_lit hT hN hadd hshl n vb h)

end EraseProof.Machine
