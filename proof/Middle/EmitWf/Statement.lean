import Middle.EmitWf.Module
import Middle.EmitWf.Counter
import Pipeline.PassInv

/-!
# The emitter's check from `WfPure` and conditions on the emitted module

`WfPure` and `EmitRes` alone do not imply the emitter's check `emitCheckN`: `dsU` (`Counter.lean`)
satisfies `WfPure`, and its emission (evaluated) satisfies `EmitRes` but calls the builtin
`getObjTagNat` outside `goodW`, which `moduleBN` refuses. Of the seven conjuncts of `moduleBN`,
two follow from `WfPure` and `EmitRes` (`Module.lean`); the builtin conjunct does not follow; four
concern the module that VeIR's parser returns and cannot be proved about `compileProg` while the
parser is `partial`.

* `ParsedOK q`: the four conjuncts on the parsed module (`shapesB` of the model functions,
  `funcShapedA` of the emitted function `pg_apply_1`, the runtime symbol `pg_alloc` and the runtime
  entry points not functions of the module). A Boolean validation of the parser's output, evaluated per program.
* `PrimsGood q`: the emitted builtins lie in `goodW`, the builtins for which `LeanRt.spec` holds.
* `E_statement_c`: `WfPure ds → emitCompileN ds = .ok q → EmitRes l q → ParsedOK q →
  PrimsGood q → emitCheckN l ds = true`, proved (`e_statement_c`).

Counterpart: CertiRocq's `CertiRocq_pipeline_correct` (`Compiler/pipeline_correctness.v:417`), whose hypotheses
on the emitted code are resource bounds only (`EmitRes` here); `ParsedOK` has no counterpart
there, because CertiRocq's back end does not print and parse its output.
-/

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Proof PureVeir.Impure
open E2E.NatW E2E.NatE2E Pipeline Pipeline.Spec

namespace Middle.EmitWf

/-- The conjuncts of `moduleBN` on the module that VeIR's parser returns: the shapes of the model
functions and of `pg_apply_1`, `pg_alloc` external, the runtime entry points not functions. -/
def parsedB (q : VProgN) : Bool :=
  let M := PureVeirTest.VeirCheck.moduleEnv q.ctx q.mop
  shapesB M E2E.Tm (tyOf2P q.fns) q.fns &&
    funcShapedA M E2E.Tm tyPtrAll applyFnLit (vmList M applyFnLit) (ptrList M applyFnLit) &&
    (M.functions[sym "pg_alloc"]?).isNone &&
    (rtNames.all fun s => (M.functions[sym s]?).isNone)

/-- The parser validation holds on `q`. -/
def ParsedOK (q : VProgN) : Prop := parsedB q = true

/-- The emitted builtins lie in `goodW`. -/
def PrimsGood (q : VProgN) : Prop := (q.ps.all fun g => goodW.contains g) = true

/-- `moduleBN` from its conjuncts. -/
theorem moduleBN_of {l : Nat} {q : VProgN} (hc : closB q.dsW q.cs = true) (hp : ParsedOK q)
    (hg : PrimsGood q) (hl : EmitRes l q) : moduleBN l q = true := by
  unfold ParsedOK parsedB at hp
  unfold PrimsGood at hg
  simp only [Bool.and_eq_true] at hp
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
  simp only [moduleBN, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨hc, h1⟩, h2⟩, h3⟩, h4⟩, hg⟩, nextBase_of_emitRes hl⟩

/-- **The statement of E, the emitter**: the emitter's check holds on the emission of a program with
`WfPure`, under the resource bounds `EmitRes`, the parser validation `ParsedOK` and the builtin condition
`PrimsGood`. -/
def E_statement_c : Prop :=
  ∀ (l : Nat) (ds : Array (Decl .impure)) (q : VProgN), WfPure ds → emitCompileN ds = .ok q →
    EmitRes l q → ParsedOK q → PrimsGood q → emitCheckN l ds = true

/-- **The statement of E holds.** -/
theorem e_statement_c : E_statement_c := by
  intro l ds q hw hq hl hp hg
  unfold emitCheckN
  rw [hq, Bool.and_eq_true]
  exact ⟨progBN_of_wfPure_ok hw hq, moduleBN_of (closB_of_wfPure hw hq) hp hg hl⟩

/-- The pinned `E_statement` holds exactly on the emissions with `ParsedOK` and `PrimsGood`:
it is equivalent to `E_statement_c` with these two conclusions added to `emitCheckN`. -/
theorem e_statement_iff (l : Nat) (ds : Array (Decl .impure)) (q : VProgN) (hw : WfPure ds)
    (hq : emitCompileN ds = .ok q) (hl : EmitRes l q) :
    emitCheckN l ds = true ↔ ParsedOK q ∧ PrimsGood q := by
  constructor
  · intro h
    unfold emitCheckN at h
    rw [hq] at h
    simp only [Bool.and_eq_true, moduleBN] at h
    obtain ⟨-, ⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩, hg⟩, -⟩⟩ := h
    refine ⟨?_, hg⟩
    unfold ParsedOK parsedB
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · rintro ⟨hp, hg⟩
    exact e_statement_c l ds q hw hq hl hp hg

/-- The precondition of E: `WfPure`, and on the emitted module the resource condition `EmitRes`,
the parser validation and the builtin condition. -/
def EmitPre (l : Nat) (ds : Array (Decl .impure)) : Prop :=
  WfPure ds ∧ ∀ q, emitCompileN ds = .ok q → EmitRes l q ∧ ParsedOK q ∧ PrimsGood q

/-- **The pass E with invariants** (`PassIR`, refinement with the allowed failures of `VeirNL`):
`pre := EmitPre l`, `post := True`, the relation of `emitNR`; no Boolean check. Counterpart: the
last step of `CertiRocq_pipeline_correct`. -/
def emitPassC (rt : LeanRt) (l : Nat) : PassIR PureNL (VeirNL rt l) where
  Err := E2E.EmitErr
  compile := emitCompileN
  pre := EmitPre l
  post _ := True
  Rel := EmitRelN rt
  wf := fun _ _ => trivial
  correct := by
    intro ds q v hp hq hv
    obtain ⟨hw, hr⟩ := hp
    obtain ⟨hl, hpo, hg⟩ := hr q hq
    exact (emitNR rt l).correct (e_statement_c l ds q hw hq hl hpo hg) hq hv

/-- The pinned statement fails at `dsU` exactly through `PrimsGood`: there `ParsedOK` holds by
evaluation (`Counter.lean`) and `PrimsGood` fails (the builtin `getObjTagNat`). -/
theorem not_primsGood_of_mem {q : VProgN} (hg : `getObjTagNat ∈ q.ps) : ¬ PrimsGood q := by
  intro h
  unfold PrimsGood at h
  have := List.all_eq_true.mp h _ hg
  revert this
  decide

end Middle.EmitWf
