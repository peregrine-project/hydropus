import Middle.ComposeK.Pipeline
import Middle.ComposeK.PassBNoTag

/-!
# From a λpure program to VeIR

`veirNum_of_pure`: if a λpure program evaluates to the number `n` and is emitted to a VeIR module,
then VeIR's run of the module returns a value that realises `n`, or the model of the Lean runtime
fails at every fuel (`VeirNum`). The hypotheses on the program are `WfPure` and `primsB`, a check on
the names it calls and defines. The hypotheses on the module are `EmitRes`, a bound on its start
memory, and `ParsedOK`, a check of the parsed module. The proof uses the emitter's statement
`e_statement_p`.

CertiRocq's end-to-end theorem `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v`) has no
counterpart of the conditions `EmitRes` and `ParsedOK`.
-/

open Lean Lean.Compiler.LCNF EraseProof
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E PureVeir.Proof PureVeir.Compiler
open Middle.M4 Middle.EmitWf

namespace Middle.ComposeK

/-! ## `primsB` of the pipeline's output -/

/-- The output of `compileK4` is P1–P5's output on pass B's output. -/
theorem compileK4_ok {n₀ : Nat} {p : FrontProg} {ds : Array (Decl .impure)}
    (hc : compileK4 n₀ p = .ok ds) :
    ∃ (L : LProg) (out : LcnfProof.PassB.PassBOut),
      LcnfProof.PassB.N.passBOut L.1 L.2 = .ok out ∧ ds = m4Ds out.decls := by
  unfold compileK4 at hc
  obtain ⟨d4, h4, h5⟩ := compileComp_ok.mp hc
  obtain ⟨d3, h3, hg⟩ := compileComp_ok.mp h4
  obtain ⟨L, -, hb⟩ := compileComp_ok.mp h3
  obtain ⟨-, rfl⟩ := chainGuardCompile_ok hg
  obtain ⟨out, ho, rfl⟩ := LcnfProof.PassB.N.WfB.passBCompile_ok hb
  cases h5
  exact ⟨L, out, ho, rfl⟩

/-- **`primsB` of the pipeline's output**, from `WfPure` of it. -/
theorem primsB_compileK4 {n₀ : Nat} {p : FrontProg} {ds : Array (Decl .impure)}
    (hc : compileK4 n₀ p = .ok ds) (hw : WfPure ds) : primsB ds = true := by
  obtain ⟨L, out, ho, rfl⟩ := compileK4_ok hc
  exact LcnfProof.PassB.N.WfB.NT.primsB_m4Ds_passBOut ho hw

/-! ## The emitter -/

/-- From `PureN.Eval`, `WfPure`, `primsB` and the module conditions: the emitter's
statement `e_statement_p` and its simulation `emitNR`. -/
theorem veirNum_of_pure (l : Nat) {ds : Array (Decl .impure)} {q : VProgN} {n : Nat}
    (hm : PureN.Eval ds n) (hwf : WfPure ds) (hpr : primsB ds = true)
    (hq : emitCompileN ds = .ok q) (hl : EmitRes l q) (hpo : ParsedOK q) (rt : LeanRt) :
    VeirNum rt l ds q n := by
  have hchk : emitCheckN l ds = true := e_statement_p l ds q hwf hpr hq hl hpo
  rcases (emitNR rt l).correct (p := ds) (q := q) (v := .num n) hchk hq hm with
    ⟨r, hr, hER⟩ | hF'
  · obtain ⟨d, rty, hs, rv, h1, h2⟩ := hER
    exact .inl ⟨r, hr, d, rty, hs, rv, h1, by simpa [tv] using h2⟩
  · exact .inr hF'

/-- **The goal statement**: the precondition of `k1PassM''`, a successful compilation, a
successful emission with `EmitRes` and `ParsedOK`, a source evaluation to `n`; VeIR's module
returns a value realising `n`, or the run-time model fails at every fuel. -/
def lean_veir_correct_statement4 : Prop :=
  ∀ (p : FrontProg), FrontHyp p → p.cfg.nat = .machine →
    EraseProof.Machine.MachineSrc p.E p.B p.lps p.σ →
    EraseProof.Machine.CollectMHyp p.P p.view p.cfg →
    ∀ (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN),
      compileK4 n₀ p = .ok ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
      ∀ n, LeanMNP.Eval p n → ∀ rt, VeirNum rt l ds q n

/-- **Lean to VeIR, kernel front, from K1's front statement alone.** -/
theorem lean_veir_correct_of4 (hK : EraseProof.Machine.K1_front_statement'') :
    lean_veir_correct_statement4 := by
  intro p hF hnat hM hC n₀ l ds q hc hq hl hpo n hv rt
  obtain ⟨hm, hwf⟩ := pipelineK4_correct hK n₀ (p := p) ⟨hF, hnat, hM, hC⟩ hc hv
  exact veirNum_of_pure l hm hwf (primsB_compileK4 hc hwf) hq hl hpo rt

end Middle.ComposeK
