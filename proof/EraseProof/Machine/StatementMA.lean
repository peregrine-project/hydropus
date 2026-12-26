import EraseProof.Machine.CasesIotaSatA
import EraseProof.Machine.EtaTotal

/-!
# K1's simulation statement over the corrected rules

`erases_correct_MA_statementE`: the simulation statement under `EtaTotal`, over the corrected
source semantics `SrcEvalMA` (in place of `SrcEvalM`). `erases_correct_MA_of_M5`: it
holds in every environment whose open cases `OpenCasesMA5` hold (`simMA_ofE5`): `etaNatRec`,
`casesIota` at a constructor with fields (outside `SatAltNE`), `recIota`, `recIotaMut`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

/-- The simulation statement under `EtaTotal`, over `SrcEvalMA`. -/
def erases_correct_MA_statementE : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
    {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations} {e : Lean.Expr} {tb : LBTerm}
    {v : Lean.Expr},
    ProgEnv P ζ E B → Metalean.EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
    BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
    MachineEnv E B lps σ lenv → EtaTotal σ →
    ∀ {t : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) →
      ErasesM E B lps σ .nil List.nil e tb → ErasesDepsM E B σ lenv tb →
      SrcEvalMA σ (SrcConv E B lps) e v →
      ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧
        LBEvalS RNatS defaultFlags lenv tb vb

/-- **K1's simulation over the corrected rules, from the open cases `OpenCasesMA5`.** -/
theorem erases_correct_MA_of_M5
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesMA5 E B lps σ lenv) :
    erases_correct_MA_statementE := by
  intro ζ E B P σ lps lenv e tb v henv hE hsub hinj hbinj har hcl hB H hT t he ht her hdeps hev
  obtain ⟨vb, hvb, hevb, -⟩ :=
    simMA_ofE5 H hT (hO henv hE hsub hinj hbinj har hcl hB H) henv hE hsub hB hinj hbinj har hev
      he ht her hdeps
  exact ⟨vb, hvb, hevb⟩

end EraseProof.Machine
