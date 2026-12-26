import EraseProof.Machine.MotiveAppCong
import EraseProof.Machine.MotiveBeta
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

/-! Port to the corrected erasure: the declarations of `EraseProof.Machine.MotiveBeta` that
mention the `ErasesM` family and that the simulation over `SrcEvalMA` uses, in the namespace
`EraseProof.MachineMR`, with `ErasesM`, `ErasesAltM`, `ErasesDepsM`, `ErasesDeclM` replaced by
`ErasesMR`, `ErasesAltMR`, `ErasesDepsMR`, `ErasesDeclMR` (`NatRecSat.lean`, `Base.lean`); the
module docstring below is the original's. -/

/-!
# The head-β motive at `beta`

`simMH_beta`: the case `SrcEvalMA.beta` of the head-β motive `SimMH`, from the `eta` case of the
simulation (`hET`; `simM_etaA` and the open `etaNatRec` give it). Run 1's `sim`
(`EraseProof/Simulation/Main.lean`) at `beta`, with `eval_shortMA` and `evalMA_succConst_eta`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **The head-β motive at `SrcEvalMA.beta`.** -/
theorem simMH_beta (H : MachineEnv E B lps σ lenv) (hN : NatLitSound E B lps)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hET : ∀ {c : Name} {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr},
      σ.etaSpine? c us as = some e' → SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) e')
    {f a a' b v A : Lean.Expr} {x : Name} {bi : BinderInfo} (hns : ¬ ShortSpine σ (.app f a))
    (hf : SrcEvalMA σ (SrcConv E B lps) f (.lam x A b bi))
    (ha : SrcEvalMA σ (SrcConv E B lps) a a')
    (hb : SrcEvalMA σ (SrcConv E B lps) (b.instantiate1' a') v)
    (ihf : SimMH E B lps σ lenv f (.lam x A b bi)) (iha : SimMH E B lps σ lenv a a')
    (ihb : SimMH E B lps σ lenv (b.instantiate1' a') v) :
    SimMH E B lps σ lenv (.app f a) v := by
  have hT := tableOK_of H.table H.natDecl hB
  have sr : SubjRedMA E B lps σ := subjRedMA_holds H hN henv hE hsub
  intro X hX
  rcases hX.app_inv with rfl | ⟨hfix, ⟨XF, hXF, rfl⟩ | ⟨n', A', b', bi', hFl, hX'⟩⟩
  · exact ⟨.beta hns hf ha hb, simM_betaA H sr henv hE hsub hB hns (binderNameOf_ne_limbs _) hf ha hb
      (simM_of_simMH ihf) (simM_of_simMH iha) (simM_of_simMH ihb)⟩
  · have haa : a' = a := hfix _ ha
    subst haa
    obtain ⟨hXFe, hXFs⟩ := ihf XF hXF
    by_cases hsh : ShortSpine σ (.app XF a')
    · obtain ⟨c, us, ar, as, rfl, har, hle⟩ := short_headA hsh
      obtain ⟨⟨cz, hcz, -, -, hzp, hzf⟩, ⟨cs, hcs, -, -, hsp, hsf⟩⟩ := H.natDecl
      have heta : σ.etaSpine? c us as = some (.lam x A b bi) := by
        by_cases hs : c = ``Nat.succ
        · subst hs
          rw [show specialArity σ ``Nat.succ = some (cs.numParams + cs.numFields) by
            unfold specialArity; rw [hcs]] at har
          cases har
          rw [hsp, hsf] at hle
          obtain rfl : as = List.nil := List.eq_nil_of_length_eq_zero (by omega)
          exact evalMA_succConst_eta hT hXFe
        by_cases hz : c = ``Nat.zero
        · subst hz
          rw [show specialArity σ ``Nat.zero = some (cz.numParams + cz.numFields) by
            unfold specialArity; rw [hcz]] at har
          cases har
          omega
        exact eval_shortMA hT hXFe har (by omega) hz hs
      obtain ⟨ar', har', -, hstep1, hstep2⟩ := SimIota.etaSpine?_snoc a' heta
      rw [har] at har'
      cases har'
      rw [SrcDefeq.mkAppN_snoc] at *
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · have he' := hstep1 hlt
        obtain ⟨y, A₁, b₁, bi₁, hlam⟩ := SimInd.etaSpine?_lam he'
        have hvv : v = b.instantiate1' a' :=
          fixedMA_atom (by rw [hlam]; trivial) _ hb
        subst hvv
        rw [← SrcDefeq.mkAppN_snoc]
        exact ⟨.eta he', hET he'⟩
      · rw [← hstep2 heq]
        exact ihb _ .refl
    · exact ⟨.beta hsh hXFe ha hb, simM_betaA H sr henv hE hsub hB hsh (binderNameOf_ne_limbs _) hXFe
        ha hb hXFs (simM_of_simMH iha) (simM_of_simMH ihb)⟩
  · obtain ⟨hl, -⟩ := ihf _ hFl
    have hll := fixedMA_atom (σ := σ) (C := SrcConv E B lps)
      (show SrcAtom (Lean.Expr.lam n' A' b' bi') from trivial) _ hl
    cases hll
    have haa : a' = a := hfix _ ha
    subst haa
    exact ihb X hX'

end EraseProof.MachineMR
