import Pipeline.Spec.Wf

/-!
# The emitter's program-side check from `WfPure`

`WfPure ds` (`Pipeline/Spec/Wf.lean`) is the program-side condition of the emitter: the six
conjuncts of `progBN` at the widths `EmitRelN.widthsN ds` that the emitter chooses. The emitter's
check `emitCheckN` evaluates `progBN` at the widths of the compiled program `q.widths`, which are
the same widths whenever the emitter succeeds (`widthsN_eq`).

* `progBN_of_wfPure`: `WfPure ds → progBN ds (EmitRelN.widthsN ds) = true`.
* `progBN_of_wfPure_ok`: `WfPure ds → emitCompileN ds = .ok q → progBN ds q.widths = true`, the
  program-side conjunct of `emitCheckN`.

Counterpart: CertiRocq's back end has no program-side check of this kind
(CertiRocq's `CertiRocq_pipeline_correct`, `Compiler/pipeline_correctness.v:417`); its preconditions on the
λANF program are the invariants of `LambdaANF/toplevel_theorems.v` that the earlier passes carry.
-/

open Lean Lean.Compiler.LCNF
open E2E.NatW E2E.NatE2E Pipeline.Spec

namespace Middle.EmitWf

/-- `WfPure` gives the program-side check at the emitter's widths. -/
theorem progBN_of_wfPure {ds : Array (Decl .impure)} (h : WfPure ds) :
    progBN ds (EmitRelN.widthsN ds) = true :=
  (wfPure_iff ds).mp h

/-- The widths of a successful emission are `EmitRelN.widthsN`. -/
theorem widthsN_eq {ds : Array (Decl .impure)} {q : VProgN} (hq : emitCompileN ds = .ok q) :
    EmitRelN.widthsN ds = q.widths := by
  obtain ⟨C, hC, -, hwd, -, -⟩ := emitCompileN_ok hq
  simp [EmitRelN.widthsN, hC, hwd]

/-- **`WfPure` at the compiled program.** The program-side conjunct of `emitCheckN`. -/
theorem progBN_of_wfPure_ok {ds : Array (Decl .impure)} {q : VProgN} (h : WfPure ds)
    (hq : emitCompileN ds = .ok q) : progBN ds q.widths = true := by
  rw [← widthsN_eq hq]
  exact progBN_of_wfPure h

end Middle.EmitWf
