import EraseProof.Machine.SuccConstMA
import EraseProof.Machine.MotiveKernelOpApp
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

/-! Port to the corrected erasure: the declarations of `EraseProof.Machine.MotiveKernelOpApp` that
mention the `ErasesM` family and that the simulation over `SrcEvalMA` uses, in the namespace
`EraseProof.MachineMR`, with `ErasesM`, `ErasesAltM`, `ErasesDepsM`, `ErasesDeclM` replaced by
`ErasesMR`, `ErasesAltMR`, `ErasesDepsMR`, `ErasesDeclMR` (`NatRecSat.lean`, `Base.lean`); the
module docstring below is the original's. -/

/-!
# The head-β motive at the corrected kernel rule

`simMH_kernelOpApp`: the case `SrcEvalMA.kernelOpApp` of the head-β motive `SimMH`. A head-β
reduct of `.app f a` is the application itself, the application of a reduct of `f` (which
evaluates to the same table spine, and is no short special spine: `eval_shortMA`,
`evalMA_succConst`), or a reduct through a λ, which the table spine excludes (`fixedMA_atom`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}



/-- **The head-β motive at `SrcEvalMA.kernelOpApp`.** -/
theorem simMH_kernelOpApp (H : MachineEnv E B lps σ lenv) (hN : NatLitSound E B lps)
    (hE : EnvWF E) (hB : BoolDecl σ) (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {f a v : Lean.Expr} {c : Name} {us : List Level} {op : NatOp} {ys : List Nat} {x : Nat}
    (hns : ¬ ShortSpine σ (.app f a)) (hk : kernelOp? c = some op) (hlen : ys.length + 1 = op.ar)
    (hf : SrcEvalMA σ (SrcConv E B lps) f
      (mkAppN (.const c us) (ys.map fun y => Lean.Expr.lit (.natVal y)).toArray))
    (ha : SrcEvalMA σ (SrcConv E B lps) a (.lit (.natVal x)))
    (hres : resExprA σ c us (ys ++ [x]) (op.f (ys ++ [x])) = some v)
    (ihf : SimMH E B lps σ lenv f
      (mkAppN (.const c us) (ys.map fun y => Lean.Expr.lit (.natVal y)).toArray))
    (iha : SimMH E B lps σ lenv a (.lit (.natVal x))) :
    SimMH E B lps σ lenv (.app f a) v := by
  have hT := tableOK_of H.table H.natDecl hB
  have sa : SrcDefeq.Sound E B lps a (.lit (.natVal x)) := (soundMA_of H hN henv hE hsub ha).1
  intro X hX
  rcases hX.app_inv with rfl | ⟨-, ⟨XF, hXF, rfl⟩ | ⟨n, A, b, bi, hFl, -⟩⟩
  · exact ⟨.kernelOpApp hns hk hlen hf ha hres,
      simM_kernelOpApp_all H hE hB henv hsub hns hk hlen hres hf (soundMA_of H hN henv hE hsub hf)
        sa (simM_of_simMH ihf) (simM_of_simMH iha)⟩
  · obtain ⟨hXFe, hXFs⟩ := ihf XF hXF
    have hns' := not_short_of_table (a := a) H hT hXFe
    exact ⟨.kernelOpApp hns' hk hlen hXFe ha hres,
      simM_kernelOpApp_all H hE hB henv hsub hns' hk hlen hres hXFe
        (soundMA_of H hN henv hE hsub hXFe) sa hXFs (simM_of_simMH iha)⟩
  · obtain ⟨hl, -⟩ := ihf _ hFl
    have := fixedMA_atom (σ := σ) (C := SrcConv E B lps)
      (show SrcAtom (Lean.Expr.lam n A b bi) from trivial) _ hl
    exact absurd this (CasesWhred.ne_mkAppN_const (fun _ _ h => by cases h) ·.symm)

end EraseProof.MachineMR
