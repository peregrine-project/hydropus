import Middle.EmitWf.Prog
import Pipeline.Spec.Statements

/-!
# A program with `WfPure` whose emission the module-side check refuses

`moduleBN` requires the builtins of the emitted module to lie in `goodW` (the fifteen `Nat`
operations whose runtime models `LeanRt.spec` provides). `WfPure` does not imply this: `wcheck`
refuses only the operations of `AsmNat.natOps` outside `goodW` (`bad`), and the fragment check
`InFragment` admits a direct call `fap g` of every builtin `g` of `specPrims` with a signature.
Of `specPrims`, exactly `getObjTagNat` is neither in `natOps` nor in `goodW` (`specPrims_gap`).

`dsU` is the program `main := let x0 := 5; let x1 := 3; let x2 := getObjTagNat x0 x1; x2`.

* `wfPure_dsU : WfPure dsU` (kernel).
* `emitCheckN_of_prim`: an emission whose builtins include one outside `goodW` fails `emitCheckN`.
* `E_statement_dsU`: under its hypothesis `hE` (an emission statement), `emitCompileN dsU = .ok q`
  and `getObjTagNat ∈ q.ps` give `¬ EmitRes l q`.

VeIR's parser is not reduced by the kernel (it is `partial`), and neither is `compileProg` (its
worklist loop over `[0:100000]` is `Std.Range.forIn'`, defined by well-founded recursion, on which
`decide +kernel` gets stuck). That the emitter and the parser succeed on `dsU`, that the emitted
builtins are `[getObjTagNat]` and that `EmitRes (2 ^ 20) q` holds is therefore evaluated (`#eval` below: `ok`, start memory
below `2 ^ 64`, every other conjunct of `moduleBN` `true`, `emitCheckN` `false`). With these
evaluations `dsU` is a counterexample to the hypothesis `hE`.

Counterpart: none; CertiRocq's back end has no runtime table of its own.
-/

open Lean Lean.Compiler.LCNF
open E2E.NatW E2E.NatE2E Pipeline.Spec

namespace Middle.EmitWf

/-- The builtins of `specPrims` that `wcheck` admits and that are outside `goodW`. -/
theorem specPrims_gap :
    PureVeir.Proof.specPrims.filter (fun g => !(AsmNat.natOps.any (·.name == g)) && !goodW.contains g)
      = [`getObjTagNat] := by
  decide +kernel

def cx0 : FVarId := ⟨`emitwf.x0⟩
def cx1 : FVarId := ⟨`emitwf.x1⟩
def cx2 : FVarId := ⟨`emitwf.x2⟩

/-- `main := let x0 := 5; let x1 := 3; let x2 := getObjTagNat x0 x1; x2`. -/
def mainC : Code .impure :=
  .let { fvarId := cx0, binderName := `x, type := LcnfProof.PassB.tobjTy, value := .lit (.nat 5) }
    (.let { fvarId := cx1, binderName := `x, type := LcnfProof.PassB.tobjTy, value := .lit (.nat 3) }
      (.let { fvarId := cx2, binderName := `x, type := LcnfProof.PassB.tobjTy,
              value := .fap `getObjTagNat #[.fvar cx0, .fvar cx1] }
        (.return cx2)))

/-- The program of the counterexample. -/
def dsU : Array (Decl .impure) := #[LcnfProof.PassB.mkDecl LcnfProof.PassB.mainName List.nil mainC]

/-- The program-side checks hold on `dsU` (kernel). -/
theorem progBN_dsU : progBN dsU (EmitRelN.widthsN dsU) = true := by
  decide +kernel

theorem wfPure_dsU : WfPure dsU :=
  (wfPure_iff dsU).mpr progBN_dsU

/-- **The emitter's check refuses an emission with a builtin outside `goodW`.** -/
theorem emitCheckN_of_prim {ds : Array (Decl .impure)} (l : Nat) {q : VProgN}
    (hq : emitCompileN ds = .ok q) {g : Name} (hg : g ∈ q.ps) (hgw : g ∉ goodW) :
    emitCheckN l ds = false := by
  have hall : (q.ps.all fun g => goodW.contains g) = false := by
    rw [List.all_eq_false]
    exact ⟨g, hg, by simpa using hgw⟩
  unfold emitCheckN
  rw [hq]
  simp only [moduleBN, hall, Bool.and_false, Bool.false_and]

/-- **The emission statement assumed as `hE` fails at `dsU`** unless the emitter, the parser or `EmitRes` fails
there, or the emitted builtins avoid `getObjTagNat`; the evaluation below shows the emitter and the
parser succeed with the builtins `[getObjTagNat]` and `EmitRes` holding at `l = 2 ^ 20`. -/
theorem E_statement_dsU (hE : E_statement) (l : Nat) {q : VProgN}
    (hq : emitCompileN dsU = .ok q) (hg : `getObjTagNat ∈ q.ps) : ¬ EmitRes l q := by
  intro hl
  have h1 := hE l dsU q wfPure_dsU hq hl
  rw [emitCheckN_of_prim l hq hg (by decide)] at h1
  cases h1

open Veir PureVeir.Compiler PureVeir.Proof in
/-- The evaluation of the emitter, the parser and the module-side conjuncts on `dsU`, heap limit
`2 ^ 20`: `closB`, `shapesB`, `funcShapedA`, `pg_alloc` external, the runtime entry points not
functions, the builtins in `goodW`, `EmitRes`. -/
def evalU (l : Nat) : String :=
  match emitCompileN dsU with
  | .ok q =>
    let M := PureVeirTest.VeirCheck.moduleEnv q.ctx q.mop
    s!"ok ps {q.ps}: {closB q.dsW q.cs} {shapesB M E2E.Tm (tyOf2P q.fns) q.fns} " ++
    s!"{funcShapedA M E2E.Tm tyPtrAll applyFnLit (vmList M applyFnLit) (ptrList M applyFnLit)} " ++
    s!"{(M.functions[sym "pg_alloc"]?).isNone} {rtNames.all fun s => (M.functions[sym s]?).isNone} " ++
    s!"{q.ps.all (fun g => goodW.contains g)} " ++
    s!"{decide ((MemoryState.ofModule M l).nextBase < 2 ^ 64)}; emitCheckN {emitCheckN l dsU}"
  | .error (.emit _) => "emit error"
  | .error (.parse _) => "parse error"

/-- info: "ok ps [getObjTagNat]: true true true true true false true; emitCheckN false" -/
#guard_msgs in
#eval evalU (2 ^ 20)

end Middle.EmitWf
