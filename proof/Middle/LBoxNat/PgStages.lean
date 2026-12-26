import Middle.LBoxNat.ShrinkSPass
import Middle.Peregrine.Mid
import LcnfProof.PassBN.FuelS

/-!
# The stages of `pgProg n` over the strict binary semantics

`pgProg n` is nine stages (`Peregrine/Mid.lean`): recursor inlining `recProg`, `n`
rounds of shrinking, applied lets `alProg`, case/function permutation `cfProg`, `n` rounds of
shrinking, common subexpressions `cseProg`, dead arguments `deargProg`, identity cases `cidProg`,
constant lifting `liftProg`. `StageV R I f q` says that the stage `f` preserves the strict
evaluation of `q` to every argument value (`RArg I w`). `shrIter_stageV` proves it for the two
shrinking stages, for a well-formed realizer, a closed program with closed bodies, and no binder
`limbs` in the rounds. `LBoxNat/PgRoute.lean` assembles the nine stages (`pgProg_evalV`).
-/

open Lean EraseProof
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS evalS evalS_sound)

namespace Middle.LBoxNat

open Middle.PG (recProg alProg cfProg cseProg deargProg cidProg liftProg pgProg)

/-- The program `q` evaluates strictly to the encoding of `v`. -/
abbrev EvS (q : GlobalDeclarations × LBTerm) (v : Nat) : Prop :=
  LBEvalS RNatS defaultFlags q.1 q.2 (AsmNat.enc v)

/-- A stage `f` preserves the strict evaluation of `q` to encodings. -/
abbrev StageS (f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm)
    (q : GlobalDeclarations × LBTerm) : Prop :=
  ∀ v, EvS q v → EvS (f q) v

/-- The program `q` evaluates strictly to the encoding of `v`, with the realizer `R`. -/
abbrev EvR (R : Realizer) (q : GlobalDeclarations × LBTerm) (v : Nat) : Prop :=
  LBEvalS R defaultFlags q.1 q.2 (AsmNat.enc v)

/-- A stage `f` preserves the strict evaluation of `q` to encodings, with the realizer `R`
(`StageS` is `StageR RNatS`). -/
abbrev StageR (R : Realizer) (f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm)
    (q : GlobalDeclarations × LBTerm) : Prop :=
  ∀ v, EvR R q v → EvR R (f q) v

/-- A stage `f` preserves the strict evaluation of `q` to every argument value `RArg I w`
(encodings, primitives, `□`, constructor spines of `I` over these). -/
abbrev StageV (R : Realizer) (I : InductiveId → Bool)
    (f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm)
    (q : GlobalDeclarations × LBTerm) : Prop :=
  ∀ w, RArg I w → LBEvalS R defaultFlags q.1 q.2 w → LBEvalS R defaultFlags (f q).1 (f q).2 w

/-- A stage on argument values is a stage on encodings. -/
theorem StageV.enc {R : Realizer} {I : InductiveId → Bool}
    {f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm}
    {q : GlobalDeclarations × LBTerm} (h : StageV R I f q) : StageR R f q :=
  fun v hv => h _ (rarg_enc v) hv

theorem shrIter_stageV {R : Realizer} [RealizerWF R] {I : InductiveId → Bool} {n : Nat}
    {q : GlobalDeclarations × LBTerm} (h1 : shrinkCheck q = true)
    (h2 : noLimbsStages {} n q = true) : StageV R I (shrIter {} n) q := by
  intro w hw hv
  simp only [shrinkCheck, Bool.and_eq_true] at h1
  exact shrIter_evalV {} n hw (NaturalModel.LBEvalFuel.bodiesClosed_of_B h1.2) h1.1
    (noLimbsStages_spec h2) hv

theorem shrIter_stageR {R : Realizer} [RealizerWF R] {n : Nat} {q : GlobalDeclarations × LBTerm}
    (h1 : shrinkCheck q = true) (h2 : noLimbsStages {} n q = true) : StageR R (shrIter {} n) q :=
  (shrIter_stageV (I := fun _ => false) h1 h2).enc

theorem shrIter_stageS {n : Nat} {q : GlobalDeclarations × LBTerm} (h1 : shrinkCheck q = true)
    (h2 : noLimbsStages {} n q = true) : StageS (shrIter {} n) q :=
  shrIter_stageR h1 h2

/-- A stage on a concrete program, from two runs of the fuel evaluator. -/
theorem stage_of_runsR {R : Realizer} {f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm}
    {q : GlobalDeclarations × LBTerm} {k₁ k₂ a : Nat}
    (h₁ : evalS R k₁ q.1 q.2 = some (AsmNat.enc a))
    (h₂ : evalS R k₂ (f q).1 (f q).2 = some (AsmNat.enc a)) : StageR R f q := by
  intro v hv
  have e := AsmNat.LBEvalD.deterministic hv.toD (evalS_sound h₁).toD
  rw [AsmNat.enc_injective e]
  exact evalS_sound h₂

/-- A stage on a concrete program, from two runs of the fuel evaluator. -/
theorem stage_of_runs {f : GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm}
    {q : GlobalDeclarations × LBTerm} {k₁ k₂ a : Nat}
    (h₁ : evalS RNatS k₁ q.1 q.2 = some (AsmNat.enc a))
    (h₂ : evalS RNatS k₂ (f q).1 (f q).2 = some (AsmNat.enc a)) : StageS f q :=
  stage_of_runsR h₁ h₂

end Middle.LBoxNat
