import Middle.LPure.Rel

/-!
# Known-function calls: value relation

`VR ar`: the source and target values agree, except that the body of a join point is translated
by `knownC ar` with some `K` that holds in its environment (`Inv K env`). It is the λpure passes'
relation `LPure.V` with the same arguments of partial applications (`eqP`), no ghost variable
and the invariant `JK ar`; `VRE ar` relates environments on every variable.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Known

open LcnfProof.Impure

/-- The invariant of a join point of the known-call pass. -/
def JK (ar : Name → Option Nat) : LPure.JInv := fun G env _ ps body body' =>
  (∀ x, ¬ G x) ∧ ∃ K, Inv K env ∧ body' = knownC ar (killAll ps K) body

/-- Source and target values of the known-call pass. -/
abbrev VR (ar : Name → Option Nat) : IVal → IVal → Prop := LPure.V LPure.eqP (JK ar)
abbrev VRL (ar : Name → Option Nat) : List IVal → List IVal → Prop := LPure.VL LPure.eqP (JK ar)
/-- Environments related on every variable. -/
abbrev VRE (ar : Name → Option Nat) (ρ ρ' : IEnv) : Prop :=
  LPure.EnvV LPure.eqP (JK ar) LPure.noG ρ ρ'

/-- A join point of the known-call pass. -/
theorem VR.jp {ar : Name → Option Nat} {env env' : IEnv} {ps : List FVarId} {body : Code .impure}
    {K : KEnv} (hE : VRE ar env env') (hK : Inv K env) :
    VR ar (.jp env ps body) (.jp env' ps (knownC ar (killAll ps K) body)) :=
  LPure.V.jp hE ⟨fun _ h => h, K, hK, rfl⟩

end Middle.Known
