import EraseProof.Machine.Deps
import EraseProof.Machine.DepsEval
import EraseProof.Source.Defeq
import Pipeline.Spec.RiskCasesNat
import EraseProof.Machine.CasesSucc
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iota.MR.SpecRiskCasesNat
import EraseProof.Machine.Iota.MR.Hyp
import EraseProof.Machine.Iota.MR.Cases
import EraseProof.Machine.Iota.MR.CasesNat
import EraseProof.Machine.Iota.MR.Deps
import EraseProof.Machine.Iota.MR.Inst
import EraseProof.Machine.Iota.MR.DepsEval

/-!
# The dependencies of an encoded number

`deps_enc`: the λ□ encoding `enc k` of a number `k` has no dependencies in the λ□ environment. The
simulation of `Nat.casesOn` on a successor literal passes such an encoding to the alternative.

Counterpart: none (numbers are CertiRocq's primitive integers in λ□).
-/

open Lean Erasure EraseProof AsmNat
open EraseProof.Partial
open Pipeline.Spec
open Metalean (EnvWF WHRedS)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
variable {P : List ConstantInfo} {lps : List Name} {lenv : GlobalDeclarations}

/-- The encoding of a number has no dependencies. -/
theorem deps_enc {L : GlobalDeclarations} (k : Nat) : ErasesDepsMR E B σ L (enc k) := by
  unfold enc
  split
  · exact .prim
  · refine .lambda ?_
    rw [ErasesDepsMR.mkApps_iff]
    refine ⟨.bvar, fun a ha => ?_⟩
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp ha
    exact .prim


end EraseProof.MachineMR
