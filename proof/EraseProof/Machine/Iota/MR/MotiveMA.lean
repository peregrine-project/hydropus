import EraseProof.Machine.EvalShortMA
import EraseProof.Machine.MotiveMA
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
import EraseProof.Machine.Iota.MR.Closed
import EraseProof.Machine.Iota.MR.Zeta
import EraseProof.Machine.Iota.MR.CasesSpine
import EraseProof.Machine.Iota.MR.CasesCtor
import EraseProof.Machine.Iota.MR.CasesQuot
import EraseProof.Machine.Iota.MR.CasesProj
import EraseProof.Machine.Iota.MR.CasesProjProp
import EraseProof.Machine.Iota.MR.CasesProof
import EraseProof.Machine.Iota.MR.App
import EraseProof.Machine.Iota.MR.Beta
import EraseProof.Machine.Iota.MR.AppCong
import EraseProof.Machine.Iota.MR.AppCongTable
import EraseProof.Machine.Iota.MR.CasesIota0
import EraseProof.Machine.Iota.MR.CasesSucc
import EraseProof.Machine.Iota.MR.Levels
import EraseProof.Machine.Iota.MR.Delta
import EraseProof.Machine.Iota.MR.FixSubstM
import EraseProof.Machine.Iota.MR.DeltaRec
import EraseProof.Machine.Iota.MR.EtaAlt
import EraseProof.Machine.Iota.MR.SimKernelOpApp
import EraseProof.Machine.Iota.MR.SimMACases
import EraseProof.Machine.Iota.MR.SimMACases2
import EraseProof.Machine.Iota.MR.SimMACases3
import EraseProof.Machine.Iota.MR.SimMACases4
import EraseProof.Machine.Iota.MR.SimMACases5
import EraseProof.Machine.Iota.MR.SimMACases6
import EraseProof.Machine.Iota.MR.SimMAEta
import EraseProof.Machine.Iota.MR.DriveMA

/-!
# The head-β motive over `SrcEvalMA`

`SimMH`: every head-β reduct of the evaluated term evaluates to the value and satisfies `SimM`. The
ι case of the simulation needs this for an alternative applied to its fields, because the erased
alternative is related to a head-β reduct of that application (`simMH_ihb`). `SimMH` implies `SimM`
(`simM_of_simMH`), and for a term with no head β-step the converse holds (`simMH_of_noHead`). The
rules whose term can have a head β-step are `beta`, `appCong` and `kernelOpApp`.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
  {lps : List Name} {lenv : GlobalDeclarations}

/-- The head-β motive: every head-β reduct of `e` evaluates to `v` and satisfies `SimM`. -/
def SimMH (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name) (σ : EvalEnv)
    (lenv : GlobalDeclarations) (e v : Lean.Expr) : Prop :=
  ∀ X, HeadBetaA σ (SrcConv E B lps) e X →
    SrcEvalMA σ (SrcConv E B lps) X v ∧ SimM E B lps σ lenv X v

/-- `SimMH` gives the premise of `simM_casesIotaFieldsA`. -/
theorem simMH_ihb {e v : Lean.Expr} (h : SimMH E B lps σ lenv e v) :
    ∀ X, HeadBetaA σ (SrcConv E B lps) e X → SimM E B lps σ lenv X v :=
  fun X hX => (h X hX).2

/-- `SimMH` gives `SimM` at the term itself. -/
theorem simM_of_simMH {e v : Lean.Expr} (h : SimMH E B lps σ lenv e v) : SimM E B lps σ lenv e v :=
  (h e .refl).2

/-- **A term without a head β-step**: `SimMH` from its evaluation and `SimM`. -/
theorem simMH_of_noHead {e v : Lean.Expr}
    (hne : ∀ f a, e = .app f a → ∀ n A b bi, e.getAppFn ≠ .lam n A b bi)
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) (h : SimM E B lps σ lenv e v) :
    SimMH E B lps σ lenv e v := by
  intro X hX
  obtain rfl := hX.eq_of_head hne
  exact ⟨hev, h⟩


end EraseProof.MachineMR
