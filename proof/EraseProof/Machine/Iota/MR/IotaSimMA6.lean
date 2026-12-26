import EraseProof.Machine.Iota.CasesIotaB
import EraseProof.Machine.StatementMA
import EraseProof.Machine.Iota.SimMA6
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
import EraseProof.Machine.Iota.MR.MotiveMA
import EraseProof.Machine.Iota.MR.MotiveKernelOpApp
import EraseProof.Machine.Iota.MR.MotiveAppCong
import EraseProof.Machine.Iota.MR.MotiveBeta
import EraseProof.Machine.Iota.MR.IotaMotiveInd
import EraseProof.Machine.Iota.MR.IotaShortAlt
import EraseProof.Machine.Iota.MR.IotaCasesIotaB
import EraseProof.Machine.Iota.MR.StatementMA

/-!
# The simulation over `SrcEvalMA` from three open cases

The case `CasesIotaH` of the head-β induction `simMH_of_gen` (`IotaMotiveInd.lean`) holds under
`EtaTotal` (`casesIotaH_of`): it is vacuous at `Nat` (`not_ctorValue_nat`), and `simM_casesIotaB`
proves it at every other inductive. Hence `OpenCasesMA6` (`etaNatRec`, `recIota`, `recIotaMut`)
gives the head-β motive (`simMH_ofE6`) and the simulation (`simMA_ofE6`).

Counterpart: MetaRocq's `erases_correct` (MetaRocq's `ErasureCorrectness.v`), case `eval_iota`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **The case `CasesIotaH` of the head-β induction under `EtaTotal`.** -/
theorem casesIotaH_of (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (hT : TableOK σ) (hET : EtaTotal σ) (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls) :
    CasesIotaH E B lps σ lenv := by
  intro c us iv as fs m mv alt v i h0 _ hcs hlen hm hmv hcv halt hv ihm iha
  by_cases hN : iv.name = ``Nat
  · rw [hN] at hcv
    exact absurd hcv (not_ctorValue_nat hT (resMA_of_eval hT hmv))
  refine simM_casesIotaB H sr hT henv hE hsub hbinj harity hN (fun _ => ?_) hcs hlen hm hmv hcv
    halt hv ihm (simMH_ihb iha)
  by_cases hs : SpecialSpine σ alt
  · exact .inr (.inr (.inr ⟨hET, hs⟩))
  · exact .inl hs

/-- **The head-β motive from `OpenCasesMA6`.** -/
theorem simMH_ofE6 (H : MachineEnv E B lps σ lenv) (hT : EtaTotal σ)
    (O : OpenCasesMA6 E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr}
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) : SimMH E B lps σ lenv e v :=
  have sr : SubjRedMA E B lps σ := subjRedMA_holds H (natLitSound_of H.natBinds) henv hE hsub
  simMH_of_gen H hT O
    (casesIotaH_of H sr (tableOK_of H.table H.natDecl hB) hT henv hE hsub hbinj harity)
    henv hE hsub hB hinj hbinj harity hev

/-- **The simulation over `SrcEvalMA` under `EtaTotal`**, from `OpenCasesMA6`. -/
theorem simMA_ofE6 (H : MachineEnv E B lps σ lenv) (hT : EtaTotal σ)
    (O : OpenCasesMA6 E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr}
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) : SimM E B lps σ lenv e v :=
  simM_of_simMH (simMH_ofE6 H hT O henv hE hsub hB hinj hbinj harity hev)

/-- **K1's simulation over the corrected rules, from the open cases `OpenCasesMA6`**
(`etaNatRec`, `recIota`, `recIotaMut`). -/
theorem erases_correct_MA_of_M6
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesMA6 E B lps σ lenv) :
    erases_correct_MA_statementE := by
  intro ζ E B P σ lps lenv e tb v henv hE hsub hinj hbinj har hcl hB H hT t he ht her hdeps hev
  obtain ⟨vb, hvb, hevb, -⟩ :=
    simMA_ofE6 H hT (hO henv hE hsub hinj hbinj har hcl hB H) henv hE hsub hB hinj hbinj har hev
      he ht her hdeps
  exact ⟨vb, hvb, hevb⟩

end EraseProof.MachineMR
