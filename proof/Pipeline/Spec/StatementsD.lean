import EraseProof.Machine.Rec.MR.Statement
import EraseProof.Machine.FrontD
import EraseProof.Machine.IsNum
import Pipeline.Spec.CasesShape
import EraseProof.Machine.Iface2.NatRecSuccTyped

/-!
# The simulation of the kernel front K1

`erases_correct_MR_statement`: the forward simulation from the source semantics `SrcEvalMA` to λ□,
for the erasure relation `ErasesMR` and the dependency relation `ErasesDepsMR` of the front.
Among its hypotheses are `MachineEnv`, on the environments and the erased declarations, and
`EtaTotal`, on the evaluation environment. `erases_correct_MR` proves it.

Reference: MetaRocq's `erases_correct` (`E/ErasureCorrectness.v:51`) and `erase_correct`
(`E/ErasureFunctionProperties.v:657`); CertiRocq's `correct_erase`
(`Compiler/pipeline_correctness.v`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace Pipeline.Spec

/-- **K1, the simulation, over the pass's relations**: the statement
`erases_correct_MR_statement7`. Reference: MetaRocq's `erases_correct`
(`E/ErasureCorrectness.v:51`). -/
def erases_correct_MR_statement : Prop := EraseProof.Machine.erases_correct_MR_statement7

/-- **K1, the erasure, over `erasePureD` and the pass's relations** (decisions 1–3): at
`nat := .machine`, for a program whose pre-definitions are well formed and whose recognized
`casesOn` definitions have their Π-telescope (`PreDefsOKC`), the output of `erasePureD` on the
closure of the `.machine` fragment test is an erasure (`ErasesMR`) of the input with erased
dependencies (`ErasesDepsMR`) in a closed environment, well formed (`WfLB`), with the λ□ part of
the environment hypotheses (`MachineLenv`). Reference: `erase_correct`, its erasure part
(`MR E/ErasureFunctionProperties.v:172`). -/
def erasePureD_erasesMR_statement : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
    {lps : List Name} {e : Lean.Expr} {view : EnvView} {cfg : ErasureConfig} {p : Program}
    {inl : List Kername},
    ProgEnv P ζ E B → Metalean.EnvWF E → ViewAgrees view P → PreDefsOKC E B view cfg P →
    cfg.nat = .machine →
    ∀ {t : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) →
      collectDepsMachine view cfg e = .ok decls → erasePureD view cfg decls e = .ok (p, inl) →
      ∃ lenv tb, p = .untyped lenv (some tb) ∧
        EraseProof.Machine.ErasesMR E B lps (evalEnvOf view cfg decls) .nil List.nil e tb ∧
        EraseProof.Machine.ErasesDepsMR E B (evalEnvOf view cfg decls) lenv tb ∧
        LenvClosed lenv ∧ WfLB (lenv, tb) ∧
        EraseProof.Machine.MachineLenv E B (evalEnvOf view cfg decls) lenv

/-- **K1, the values of type `Nat`, over `ErasesMR`** (`isNum_erasesM_statement'` with the pass's
relation). Reference: none (MetaRocq's `erases_firstorder`). -/
def isNum_erasesMR_statement : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}
    {lenv : GlobalDeclarations} {v : Lean.Expr} {vb : LBTerm} {n : Nat},
    TablePlain σ → NatNotErasable E B lps →
    lookupConst lenv (toKername ``Nat.add) = some ⟨none⟩ →
    lookupConst lenv (toKername ``Nat.shiftLeft) = some ⟨none⟩ →
    IsNum σ v n → EraseProof.Machine.ErasesMR E B lps σ .nil List.nil v vb →
    LBEvalS RNatS defaultFlags lenv vb vb → vb ≠ .box →
    vb = enc n

/-- **The values of type `Nat` over `ErasesMR`** (from `isNum_erasesM'` through
`ErasesMR.toM`). -/
theorem isNum_erasesMR : isNum_erasesMR_statement :=
  fun hT hN hadd hshl hv h hval hne =>
    EraseProof.Machine.isNum_erasesM' hT hN hadd hshl hv h.toM hval hne

/-- **K1, the front form over the pinned `frontM`** (`erasePureD`) with the `casesOn`
shape of the program, over the source language `LeanMN` (`SrcEvalMA`):
`K1_front_statement''` with `CasesShapeOK p.P` added to the precondition. Reference:
`erase_correct` (`MR E/ErasureFunctionProperties.v:657`). -/
def K1_frontM_statement : Prop :=
  ∀ (p : FrontProg) (q : LProg), FrontHyp p → p.cfg.nat = .machine →
    EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P → frontM p = .ok q →
      WfLB q ∧ ∀ n, LeanMN.Eval p n → LBoxN.Eval q n

/-- **K1, the front form over `LeanMNP`** (`SrcEvalM`): `K1_frontM_statement` of the older form.
Reference: as `K1_frontM_statement`. -/
def K1_frontM_statementP : Prop :=
  ∀ (p : FrontProg) (q : LProg), FrontHyp p → p.cfg.nat = .machine →
    EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg → CasesShapeOK p.P → frontM p = .ok q →
      WfLB q ∧ ∀ n, LeanMNP.Eval p n → LBoxN.Eval q n

/-- `K1_front_statement''` (over the pinned `frontM` and `LeanMNP`) gives the front form over
`LeanMNP` with the added precondition. -/
theorem K1_frontM_of'' (h : EraseProof.Machine.K1_front_statement'') : K1_frontM_statementP :=
  fun p q hp hnat hS hC _ hq => h p q hp hnat hS hC hq

/-- **K1, the corrected form**: the simulation, the erasure, the values of type
`Nat` (proved), and the front form. Reference: `erase_correct`
(`MR E/ErasureFunctionProperties.v:657`); CertiRocq `correct_erase`
(`Compiler/pipeline_correctness.v`). -/
def K1_statementD : Prop :=
  erases_correct_MR_statement ∧ erasePureD_erasesMR_statement ∧ isNum_erasesMR_statement ∧
    K1_frontM_statement

/-- **K1 as a pass over the pinned `frontM`** (`compile := frontM`, precondition
`FrontHyp ∧ nat = .machine ∧ MachineSrc ∧ CollectMHyp ∧ CasesShapeOK`, postcondition `WfLB`). -/
def k1PassD (H : K1_frontM_statement) : PassI LeanMN LBoxN where
  Err := EraseError
  compile := frontM
  pre p := FrontHyp p ∧ p.cfg.nat = .machine ∧ EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ ∧
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg ∧ CasesShapeOK p.P
  post := WfLB
  Rel _ n m := m = n
  wf := fun hp hq => (H _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hq).1
  correct := fun {p q n} hp hq hv =>
    ⟨n, (H p q hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hq).2 n hv, rfl⟩

/-- **K1 as a pass over the pinned `frontM` and `LeanMNP`** (`k1PassD` of the older form). -/
def k1PassDP (H : K1_frontM_statementP) : PassI LeanMNP LBoxN where
  Err := EraseError
  compile := frontM
  pre p := FrontHyp p ∧ p.cfg.nat = .machine ∧ EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ ∧
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg ∧ CasesShapeOK p.P
  post := WfLB
  Rel _ n m := m = n
  wf := fun hp hq => (H _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hq).1
  correct := fun {p q n} hp hq hv =>
    ⟨n, (H p q hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 hq).2 n hv, rfl⟩

/-- **The simulation over the pass's relations from the open cases** (`OpenCasesMR8`):
`erases_correct_MR_of_M8'`. -/
theorem erases_correct_MR_of_open
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      EraseProof.Machine.MachineEnv E B lps σ lenv →
      EraseProof.MachineMR.OpenCasesMR8 E B lps σ lenv) :
    erases_correct_MR_statement :=
  EraseProof.Machine.erases_correct_MR_of_M8' hO

/-- **The simulation over the pass's relations from `RecFixSubstS`** (`Iface2`,
`erases_correct_MR_of_recFixSubst`): the open cases of `OpenCasesMR8` at `Nat` hold, and
`RecFixSubstS` is the one premise. -/
theorem erases_correct_MR_of_recFixSubstS
    (hRS : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      EraseProof.Machine.MachineEnv E B lps σ lenv →
      EraseProof.Machine.Rec.RecFixSubstS E B σ lenv) :
    erases_correct_MR_statement :=
  EraseProof.MachineMR.Rec.erases_correct_MR_of_recFixSubst hRS

/-- **The simulation over the pass's relations holds** (`erases_correct_MR_holds`): the
cases of the recursor of `Nat` (`simM_recIotaNat_zero`, `simM_recIotaNat_succ`) and the transfer
of a recursor's fixpoint from the minors' values to their terms (`recFixSubstSM_holds`). -/
theorem erases_correct_MR : erases_correct_MR_statement :=
  EraseProof.MachineMR.Rec.erases_correct_MR_holds

/-- **`K1_statementD` from its two open parts**: the erasure statement and the front statement;
the simulation (`erases_correct_MR`) and the conjunct `isNum_erasesMR_statement` are proved. -/
theorem K1_statementD_of (hE : erasePureD_erasesMR_statement) (hF : K1_frontM_statement) :
    K1_statementD :=
  ⟨erases_correct_MR, hE, isNum_erasesMR, hF⟩

/-- **`K1_statementD` over `LeanMNP`** (`SrcEvalM`): the form of the older form. -/
def K1_statementDP : Prop :=
  erases_correct_MR_statement ∧ erasePureD_erasesMR_statement ∧ isNum_erasesMR_statement ∧
    K1_frontM_statementP

/-- `K1_statementDP` from its two open parts. -/
theorem K1_statementDP_of (hE : erasePureD_erasesMR_statement) (hF : K1_frontM_statementP) :
    K1_statementDP :=
  ⟨erases_correct_MR, hE, isNum_erasesMR, hF⟩

end Pipeline.Spec
