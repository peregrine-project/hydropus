import Pipeline.Composite
import EraseProof.Test.NV1Final
import LcnfProof.PassB3.Instance

/-!
# Non-vacuity of the composite from Lean to λpure

The program of `EraseProof/Test/NV1Data.lean`: the Lean term `B.neg B.f` over the inductive
`B := f | t`, whose value is `B.t`. Every hypothesis of `erase_correct_firstorder` is discharged
in `EraseProof/Test/NV1Final.lean` and `NV1Model.lean`; here they form `FrontHypS` of the source
program `nv1`. The run of the front, `envCheck`, `inputCheck` and the success of
pass B are kernel runs; `lean_pure_correct_checked` then applies with no other hypothesis.
`nv1_run` evaluates the λpure program by a kernel run (`checkB_sound`) and finds the value
related by `W` to the λ□env value `con iidB 1 []`.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof LcnfProof.LBEnv

namespace Pipeline.NV1

open LcnfProof.PassB LcnfProof.PassB.Instance3 IRSem.LBox EraseProof.Test.NV1

/-- The test term as a source program of the front. -/
def nv1 : FrontProg where
  P := P
  ζ := ζ3
  E := E
  B := B
  view := view
  cfg := cfg
  lps := []
  e := e
  t := tE

/-- `FrontHypS` of `nv1`, from the hypotheses discharged in `NV1Final.lean`. -/
theorem nv1_hyp : FrontHypS nv1 := ⟨henv, hwf, hview, hpre, he, hty⟩

/-- The emitted λ□ environment of `nv1`. -/
def lenv0 : GlobalDeclarations :=
  [(toKername `B.neg, .constantDecl ⟨some negL⟩),
    (mutualBlockKername [`B], .inductiveDecl ⟨.finite, 0, [bodyB]⟩)]

theorem p0_eq : p0 = .untyped lenv0 (some t0) := rfl

theorem nv1_front : frontCompile nv1 = .ok (lenv0, t0) := by
  simp only [frontCompile, nv1, hcollect, hpure]
  rfl

theorem nv1_envCheck : envCheck lenv0 t0 = true := by decide +kernel

theorem nv1_inputCheck : inputCheck lenv0 t0 = true := by decide +kernel

/-- The output of pass B on `nv1`. -/
def out0 : PassBOut := outOf (passBOut lenv0 t0)

theorem nv1_passB : passBOut lenv0 t0 = .ok out0 := eq_ok_outOf (by decide +kernel)

/-- **The composite on `nv1`**: every hypothesis of `lean_pure_correct_checked` discharged. -/
theorem nv1_correct :
    ∃ n w, LcnfProof.Impure.evalDecl (progOfDecls out0.decls) n mainName = .ok w ∧
      ∃ rv, FOVal rv ∧ rbE rv = foErase nv1.σ cT List.nil ∧ PassBRel lenv0 rv w :=
  lean_pure_correct_checked nv1_hyp nv1_front nv1_envCheck nv1_inputCheck nv1_passB hev fo_cT

/-- The structural erasure of `B.t` is the λ□ constructor `1` of `B`'s block. -/
theorem nv1_foErase : foErase nv1.σ cT List.nil = .construct iidB 1 List.nil := by
  rfl

/-- The λpure run on `nv1`, by a kernel run: the value is `W`-related to `con iidB 1 []`, whose
read-back is `.construct iidB 1 []`. -/
theorem nv1_run : ∃ out w, passBOut lenv0 t0 = .ok out ∧
    LcnfProof.Impure.evalDecl (progOfDecls out.decls) 1000 mainName = .ok w ∧
    W lenv0 (originOf out) (.con iidB 1 List.nil) w :=
  LcnfProof.PassB.Example.checkB_sound (by decide +kernel)

end Pipeline.NV1
