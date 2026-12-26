import Middle.EmitWf.CloProg
import Middle.EmitWf.Prog

/-!
# The module-side conjuncts of the emitter's check

`moduleBN l q` (`e2e/E2E/EmitterNat.lean`) has seven conjuncts. Per conjunct:

* `closB q.dsW q.cs`: proved from `WfPure` by the structure of `compileProg`
  (`closB_of_wfPure`): every companion that the emitter records is the target of a `pap` in the
  compiled code (`compileProg_cloIn`), and in the fragment (`InFragment`) such a target is a
  declaration (`papsIn_of_codeOKB`).
* `decide (nextBase < 2 ^ 64)`: `EmitRes l q` (`nextBase_of_emitRes`).
* `q.ps.all (goodW.contains ·)`: false in general (`Counter.lean`, `dsU`).
* `shapesB`, `funcShapedA` (of the emitted function `pg_apply_1`), the runtime symbol `pg_alloc` not a
  function, the runtime entry points not functions: statements about the module
  `moduleEnv q.ctx q.mop` that VeIR's parser returns from the printed text; the
  parser (`Veir.Parser`, `partial def`s) and `moduleEnv`'s `topOps` (`partial def`) are opaque to the kernel, so no theorem about `compileProg` reaches them.

Counterpart: CertiRocq has no printing and parsing step between its code generator and the
semantics of the emitted code (CertiRocq's `CertiRocq_pipeline_correct`,
`Compiler/pipeline_correctness.v:417`).
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Compiler PureVeir.Proof PureVeir.Impure
open E2E.NatW E2E.NatE2E Pipeline.Spec

namespace Middle.EmitWf

/-- The emitter's result: the compiled module, the translated declarations and the companions. -/
theorem emitCompileN_ok' {ds : Array (Decl .impure)} {q : VProgN} (h : emitCompileN ds = .ok q) :
    ∃ C, emitCN ds = .ok C ∧ q.dsW = wrapDs ds ∧ q.cs = C.clos.map (·.2) := by
  unfold emitCompileN at h
  split at h
  · cases h
  · rename_i C hC
    split at h
    · cases h
    · cases h
      exact ⟨C, hC, rfl, rfl⟩

/-- The declarations of the fragment have declarations as `pap` targets. -/
theorem papsIn_of_inFragment {R : RtCtx} {dsW : List (Decl .impure)}
    (hf : InFragment R (IProg.ofDeclsP dsW) dsW = true) {f : Name} {d : Decl .impure}
    (hd : (IProg.ofDeclsP dsW).decl? f = some d) :
    ∀ b, d.value = .code b → PapsIn (IsDecl (IProg.ofDeclsP dsW)) b := by
  intro b hb
  obtain ⟨hmem, -⟩ := IProg.ofDeclsP_decl hd
  obtain ⟨body, tys, rt, hv, -, -, Γ, Δ, -, hc⟩ := InFragment.sound hf d hmem
  rw [hb] at hv
  cases hv
  rcases hc with ⟨-, hc⟩ | ⟨-, hc⟩
  · exact papsIn_of_codeOKB hc
  · exact papsIn_of_codeOKB hc

/-- **`closB` from `WfPure`.** Every companion of the emitted module names a translated
declaration. -/
theorem closB_of_wfPure {ds : Array (Decl .impure)} {q : VProgN} (hw : WfPure ds)
    (hq : emitCompileN ds = .ok q) : closB q.dsW q.cs = true := by
  obtain ⟨C, hC, hdsW, hcs⟩ := emitCompileN_ok' hq
  obtain ⟨ms, hms, hclos⟩ := compileProg_cloIn (S := IsDecl (IProg.ofDeclsP (wrapDs ds))) _ _ _ _ _
    (fun f d hd => papsIn_of_inFragment hw.frag hd) hC
  rw [hdsW, hcs, hclos]
  simp only [closB, List.map_map, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  intro c hc
  simp only [List.mem_map, Function.comp_apply, Array.mem_toList_iff] at hc
  obtain ⟨f, hf, rfl⟩ := hc
  obtain ⟨d, hd⟩ := hms f hf
  exact ⟨d, (IProg.ofDeclsP_decl hd).1, (IProg.ofDeclsP_decl hd).2⟩

/-- The start-memory conjunct of `moduleBN` is `EmitRes`. -/
theorem nextBase_of_emitRes {l : Nat} {q : VProgN} (h : EmitRes l q) :
    decide ((Veir.MemoryState.ofModule (PureVeirTest.VeirCheck.moduleEnv q.ctx q.mop) l).nextBase
      < 2 ^ 64) = true :=
  decide_eq_true h

end Middle.EmitWf
