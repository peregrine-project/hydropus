import E2E.Composite
import LcnfProof.PassB5.ModelAdd

/-!
# Non-vacuity: `add 2 1` from Lean source to VeIR

The Lean definition of addition by `Nat.rec` (`InstanceSrc.lean`) applied to the constructor
numerals `2` and `1` (the instance of `LcnfProof/PassB5/ModelAdd.lean`, with its Metalean model and
source evaluation), through the eraser (kernel run), pass B (`passBOut`, kernel run), the emitter
`compileProg` and VeIR's parser.

Pass B's output for this program builds partial applications and applies them (`pap`, `fvar`):
the emitted module calls the runtime function `pg_apply_1`, so the emitter pass uses the model with
closures (`knotCall2S`). The program-side checks (`progB`: `InFragment`, `srcProgB`, `namesB2`, `arB`, the
signature of the entry) hold by `decide +kernel`. The module-side checks (`moduleB`: `closB`,
`shapesB`, `funcShapedA` of `pg_apply_1`, `pg_alloc` external, VeIR's start memory) and the
success of the emitter and parser run on strings and `Std.HashMap`s, which the kernel does not
reduce; they are hypotheses of `add_veir` and are evaluated to `true` below (`#guard_msgs`).
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof LcnfProof.LBEnv
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline LcnfProof.PassB5.ModelAdd

namespace E2E.AddTwoOne

/-- The λpure declarations of `add 2 1` (pass B's output). -/
abbrev dsA : Array (Decl .impure) := outAN.decls

set_option maxRecDepth 100000 in
/-- The program-side checks, by the kernel. -/
theorem progB_dsA : progB dsA = true := by decide +kernel

theorem hrunA' : eraseEntry (LcnfProof.PassB5.InstanceSrc.viewOf PAN) LcnfProof.PassB5.InstanceSrc.cfg eAN =
    pure (.untyped (LcnfProof.PassB5.InstanceSrc.lenvOf rAN.1) (some (LcnfProof.PassB5.InstanceSrc.tbOf rAN.1)), rAN.2) := by
  rw [← hpAN]
  exact hrunAN

theorem emitCheck_dsA {l : Nat} {q : VProg} (hq : emitCompile dsA = .ok q)
    (hm : moduleB l dsA q = true) : emitCheck l dsA = true := by
  unfold emitCheck
  rw [progB_dsA, hq]
  exact hm

/-- **`add 2 1`, Lean to VeIR.** For the module `q` that the emitter and VeIR's parser return
(`hq`) and that passes the module-side checks (`hm`, evaluated below): the λpure program
evaluates to `w`, which represents a first-order λ□env value whose read-back is the structural
erasure of `succ^3 zero`; every run of the model fails or returns a value realising `w`; every
terminating run of the model is VeIR's run. -/
theorem add_veir (l : Nat) {q : VProg} (hq : emitCompile dsA = .ok q)
    (hm : moduleB l dsA q = true) :
    ∃ n w, LcnfProof.Impure.evalDecl (LcnfProof.PassB.progOfDecls dsA) n
        LcnfProof.PassB.mainName = .ok w ∧
      (∃ rv, FOVal rv ∧ rbE rv = foErase σA (LcnfProof.PassB5.InstanceSrc.natE 3) List.nil ∧
        PassBRel (LcnfProof.PassB5.InstanceSrc.lenvOf rAN.1) rv w) ∧
      ∃ d rt, SigT (pg dsA) LcnfProof.PassB.mainName d List.nil rt ∧
      (∀ k, OkOrFail (q.model l k) fun r => Extends (q.m₀ l) r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧ Rv (rtD dsA) r.1 rt (toPV w) rv) ∧
      (∀ k r, q.model l k = .ok r →
        interpretSym q.M rootSym #[] (q.m₀ l) = .ok r ∧ Extends (q.m₀ l) r.1 ∧ HeapInv r.1 ∧
        ∃ rv, r.2 = #[rv] ∧ Rv (rtD dsA) r.1 rt (toPV w) rv) :=
  lean_veir_correct l henvA wfA hviewAN ((LcnfProof.PassB5.InstanceSrc.hpre_of nopreAN (by decide)).toB henvA) tr_eA ⟨_, tEA_typed⟩ fragAN
    hrunA' hevA foAN outAN_eq hq (emitCheck_dsA hq hm)

/-! ## The evaluated checks -/

/-- The emitter, VeIR's parser and the module-side checks on `add 2 1`, heap limit `l`. -/
def checkA (l : Nat) : String :=
  match emitCompile dsA with
  | .ok q => s!"emitCompile ok, {q.fns.length} model functions, moduleB {moduleB l dsA q}"
  | .error (.emit _) => "emitter error"
  | .error (.parse e) => s!"parse error {e.take 100}"

/-- info: "emitCompile ok, 16 model functions, moduleB true" -/
#guard_msgs in
#eval checkA (2 ^ 20)

end E2E.AddTwoOne
