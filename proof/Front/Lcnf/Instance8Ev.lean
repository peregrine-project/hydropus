import Front.Lcnf.Instance8
import LcnfProof.Keq.EvalRec

/-!
# The LCNF front on `Arith`: the kernel evaluation

`ev8`: the kernel semantics `SrcEval` evaluates `arithEx = benchArith 0` to `8`, written
`Nat.succ` applied eight times to `Nat.zero`. The derivation is the soundness of the checked
evaluator `evalR` (`LcnfProof/Keq/EvalRec.lean`) applied to its kernel evaluation `evR8`.
`front8_run` discharges the last premise of `front8`.
-/

open Lean Erasure EraseProof EraseProof.Nest LcnfProof.Keq Pipeline

namespace Front.Lcnf.Ex8

/-- `Nat.succ` iterated `k` times on `Nat.zero`. -/
def succs : Nat → Expr
  | 0 => .const `Nat.zero []
  | k + 1 => .app (.const `Nat.succ []) (succs k)

theorem evR8 : evalR σ8 200 (.const `Front.Lcnf.Ex8.arithEx []) = some (succs 8) := by
  rfl

/-- **The kernel semantics evaluates `arithEx` to `8`.** -/
theorem ev8 : SrcEval σ8 Ex3.Ctriv (.const `Front.Lcnf.Ex8.arithEx []) (succs 8) :=
  evalR_sound σ8 _ (cRec_true σ8) 200 _ _ evR8

theorem foR8 : foB σ8 20 (succs 8) = true := rfl

theorem fo8 : FirstOrderValue σ8 (succs 8) := foB_sound σ8 20 _ foR8

/-- **The LCNF front on `Arith`** (`benchArith 0`, trivial conversion): for every result
of the translation, the λ□ program evaluates, with the builtins realized (`natRealizer`), to the
reading of the kernel value `8`. -/
theorem front8_run {q : LBoxPT.Prog} (hq : lcnfFront.compile (src8 Ex3.Ctriv) = .ok q) :
    ∃ w, LBoxPT.Eval q w ∧ w = srcErase σ8 (succs 8) [] :=
  front8 Ex3.Ctriv hq ⟨ev8, fo8⟩

end Front.Lcnf.Ex8
