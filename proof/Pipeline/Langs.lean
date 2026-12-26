import Pipeline.Pass
import IRSem.LBox.Equiv
import IRSem.Pure.Ref
import LBBoundary.Front
import LcnfProof.PassB.Compile

/-!
# The languages of the pipeline

Each language uses the reference semantics of `IRSem/`, restricted to first-order results where
the passes' theorems are first-order:
* `LBoxFO`: λ□ programs (environment, main term), `Ref = LBEval defaultFlags`, results
  saturated first-order values (`FoSat`, Peregrine's `fo_sat (fo_arity env)`);
* `EnvFO`: the same programs in λ□env (`EvalEnv` from the empty environment), first-order values
  (`FOVal`);
* `PureL`: λpure programs, the entry `mainName` under `IRSem.Pure.Ref`;
* `EBoxFO`: programs of the full transcription of `EWcbvEval.eval` (`EEval defaultFlags`), results
  satisfying `EFoSat`.
-/

open Lean EraseProof LcnfProof.LBEnv

namespace Pipeline

/-- λ□ with the reference semantics and saturated first-order results. -/
def LBoxFO : Lang where
  Prog := GlobalDeclarations × LBTerm
  Val := LBTerm
  Eval p w := IRSem.LBox.Ref p.1 p.2 w ∧ Boundary.FoSat p.1 w

/-- λ□env with first-order results. -/
def EnvFO : Lang where
  Prog := GlobalDeclarations × LBTerm
  Val := EVal
  Eval p v := EvalEnv p.1 [] p.2 v ∧ FOVal v

/-- λpure, run at the entry `mainName`. -/
def PureL : Lang where
  Prog := LcnfProof.Impure.IProg
  Val := LcnfProof.Impure.IVal
  Eval P w := IRSem.Pure.Ref P LcnfProof.PassB.mainName w

/-- The full λ□ evaluation (`EEval defaultFlags`) with saturated first-order results. -/
def EBoxFO : Lang where
  Prog := Boundary.EEnv × Boundary.ETerm
  Val := Boundary.ETerm
  Eval p w := Boundary.EEval defaultFlags p.1 p.2 w ∧ Boundary.EFoSat p.1 w

/-- A saturated first-order λ□ value is a first-order term. -/
theorem foSat_foTerm {lenv : GlobalDeclarations} {w : LBTerm} (h : Boundary.FoSat lenv w) :
    FOTerm w := by
  induction h with
  | box => exact .box
  | prim => exact .prim _
  | construct _ _ ih => exact .ctor ih

end Pipeline
