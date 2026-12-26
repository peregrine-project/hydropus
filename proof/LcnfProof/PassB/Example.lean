import LcnfProof.PassB.Check
import LcnfProof.LBEnv.Example

/-!
# Pass B: instances of its correctness checked by the kernel

`checkB lenv t v fuel` compiles `(lenv, t)` with `passBOut`, runs the entry with `evalDecl`, and
checks the result against the λ□env value `v` with the decision procedure `wB` of `W`
(`checkB_sound`). For the two programs `triangle_rec 4` and `list_sum_foldl 3`, the λ□env
derivations are `triangle_EvalEnv` and `listSum_EvalEnv` (kernel runs of `evalF`) and the λpure
side is a kernel run of `checkB` (`rfl`): both sides are computed by the kernel.
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.Example

open LcnfProof.LBEnv LcnfProof.LBEnv.Example LcnfProof.Impure

/-- Compile, run, and check the result against `v` with `wB`. -/
def checkB (lenv : GlobalDeclarations) (t : LBTerm) (v : EVal) (fuel : Nat) : Bool :=
  match passBOut lenv t with
  | .ok out =>
    match Impure.evalDecl (progOfDecls out.decls) fuel mainName with
    | .ok w => wB lenv (originOf out) v w
    | _ => false
  | .error _ => false

theorem checkB_sound {lenv : GlobalDeclarations} {t : LBTerm} {v : EVal} {fuel : Nat}
    (h : checkB lenv t v fuel = true) :
    ∃ out w, passBOut lenv t = .ok out ∧
      Impure.evalDecl (progOfDecls out.decls) fuel mainName = .ok w ∧
      W lenv (originOf out) v w := by
  unfold checkB at h
  split at h
  · rename_i out hout
    split at h
    · rename_i w hw
      exact ⟨out, w, hout, hw, wB_sound _ _ _ _ h⟩
    · cases h
  · cases h

/-- `triangle_rec 4`: λ□env evaluates to `natV 6`, and the λpure program of `passB` to a
value related to it by `W`. -/
theorem triangle_passB :
    EvalEnv triangleProg.1 [] triangleIn (natV 6) ∧
    ∃ out w, passBOut triangleProg.1 triangleIn = .ok out ∧
      Impure.evalDecl (progOfDecls out.decls) 1000 mainName = .ok w ∧
      W triangleProg.1 (originOf out) (natV 6) w :=
  ⟨triangle_EvalEnv, checkB_sound (by decide +kernel)⟩

/-- `list_sum_foldl 3`, likewise. -/
theorem listSum_passB :
    EvalEnv listSumProg.1 [] listSumIn (natV 3) ∧
    ∃ out w, passBOut listSumProg.1 listSumIn = .ok out ∧
      Impure.evalDecl (progOfDecls out.decls) 1000 mainName = .ok w ∧
      W listSumProg.1 (originOf out) (natV 3) w :=
  ⟨listSum_EvalEnv, checkB_sound (by decide +kernel)⟩

end LcnfProof.PassB.Example
