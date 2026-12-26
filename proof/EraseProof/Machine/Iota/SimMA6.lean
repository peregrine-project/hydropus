import EraseProof.Machine.Iota.CasesIotaB
import EraseProof.Machine.StatementMA

/-!
# The simulation over `SrcEvalMA` without the field `casesIota`

The case `CasesIotaH` of the head-β induction `simMH_of_gen` (`MotiveInd.lean`) under `EtaTotal`
(`casesIotaH_of`): `simM_casesIota0A`/`simM_casesIotaRedA` (through `simM_casesIota_orA`),
`not_ctorValue_nat` at `Nat`, and `simM_casesIotaB` at every other constructor with fields, its
reduced erasure at a special-spine alternative through `shortDrive` (`ShortAlt.lean`). Hence
`OpenCasesMA6` (`OpenCasesMA5` without `casesIota`: `etaNatRec`, `recIota`, `recIotaMut`) gives the
simulation (`simMA_ofE6`) and the statement `erases_correct_MA_statementE`
(`erases_correct_MA_of_M6`). `OpenCasesMA6` is implied by `OpenCasesMA5`.

Counterpart: MetaRocq `erases_correct` (`ErasureCorrectness.v`), case `eval_iota`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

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

end EraseProof.Machine
