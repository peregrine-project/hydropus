import EraseProof.Machine.MotiveKernelOpApp
import EraseProof.Machine.MotiveAppCong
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

/-!
# The head-β motive at `SrcEvalMA.appCong`

`simM_appCong_all`: the case `SrcEvalMA.appCong` of the simulation at every head. No head
evaluates to a spine of a kernel operation with at least the operation's arity of arguments
(`appCongTable_vacuous`). `simMH_appCong`: the case of the head-β motive. A
reduct `.app XF a` keeps the head's value, which blocks no congruence, so `XF` is no short special
spine (a short spine evaluates to a λ: `eval_shortMA`, `evalMA_succConst`); a reduct through a λ
is excluded the same way.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- The `appCong` case of the simulation at every head. -/
theorem simM_appCong_all (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    {f a f' a' : Lean.Expr} (hns : ¬ ShortSpine σ (.app f a)) (hnk : ¬ KernelFull (.app f' a'))
    (hf : SrcEvalMA σ (SrcConv E B lps) f f') (hnb : ¬ BlocksCong σ f')
    (ha : SrcEvalMA σ (SrcConv E B lps) a a')
    (ihf : SimM E B lps σ lenv f f') (iha : SimM E B lps σ lenv a a') :
    SimM E B lps σ lenv (.app f a) (.app f' a') := by
  by_cases ht : ∃ c us op, f'.getAppFn = .const c us ∧ kernelOp? c = some op
  · obtain ⟨c, us, op, hfn, hk⟩ := ht
    by_cases hp : f'.getAppNumArgs + 1 < op.ar
    · exact simM_appCongPartialA H sr henv hE hsub hns hnk hf hnb ha hfn hk hp ihf iha
    · rcases Nat.lt_or_ge op.ar (f'.getAppNumArgs + 1) with hlt | hge
      · exact (appCongTable_vacuous (tableOK_of H.table H.natDecl hB) hfn hk hlt hf).elim
      · exact absurd (kernelFull_app_of_table hfn hk (by omega)) hnk
  · exact simM_appCongA H sr henv hE hsub hB hns hnk hf hnb ha ht ihf iha


/-- **The head-β motive at `SrcEvalMA.appCong`.** -/
theorem simMH_appCong (H : MachineEnv E B lps σ lenv) (hN : NatLitSound E B lps)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    {f a f' a' : Lean.Expr} (hns : ¬ ShortSpine σ (.app f a)) (hnk : ¬ KernelFull (.app f' a'))
    (hf : SrcEvalMA σ (SrcConv E B lps) f f') (hnb : ¬ BlocksCong σ f')
    (ha : SrcEvalMA σ (SrcConv E B lps) a a')
    (ihf : SimMH E B lps σ lenv f f') (iha : SimMH E B lps σ lenv a a') :
    SimMH E B lps σ lenv (.app f a) (.app f' a') := by
  have hT := tableOK_of H.table H.natDecl hB
  have sr : SubjRedMA E B lps σ := subjRedMA_holds H hN henv hE hsub
  intro X hX
  rcases hX.app_inv with rfl | ⟨-, ⟨XF, hXF, rfl⟩ | ⟨n, A, b, bi, hFl, -⟩⟩
  · exact ⟨.appCong hns hnk hf hnb ha,
      simM_appCong_all H sr henv hE hsub hB hns hnk hf hnb ha (simM_of_simMH ihf)
        (simM_of_simMH iha)⟩
  · obtain ⟨hXFe, hXFs⟩ := ihf XF hXF
    have hns' := not_short_of_noBlock (a := a) H hT hXFe hnb
    exact ⟨.appCong hns' hnk hXFe hnb ha,
      simM_appCong_all H sr henv hE hsub hB hns' hnk hXFe hnb ha hXFs (simM_of_simMH iha)⟩
  · obtain ⟨hl, -⟩ := ihf _ hFl
    have := fixedMA_atom (σ := σ) (C := SrcConv E B lps)
      (show SrcAtom (Lean.Expr.lam n A b bi) from trivial) _ hl
    subst this
    exact absurd trivial hnb

end EraseProof.MachineMR
