import LcnfProof.LBEnv.FirstOrder
import LcnfProof.LBEnv.Fuel
import LcnfProof.LBEnv.Guarded
import NaturalModel.LBEvalFuel.Reflect

/-!
# Pass A: non-vacuity on a program of the corpus

`triangle_rec` of `benchmarks/FromLeanCommon.lean` (structural recursion on `Nat`), erased as the
the λ□ evaluator tests erase (`lb_program`, unary `Nat`), applied to `4`; and `list_sum_foldl` (recursion
on `List`) applied to `3`. Both evaluations are kernel runs
(`rfl`) of the fuel evaluators, turned into derivations by their soundness theorems:
* `triangle_LBEval`: `LBEval unguardedFlags` (substitution, unguarded fixpoints) to `lbNat 6`;
* `triangle_EvalEnv`: `EvalEnv` in the empty environment to the constructor value `natV 6`.

`triangle_passA` instantiates `lbox_env_correct_fo` with the first derivation; the value it
yields is `natV 6`, the value of the second run (`Repr.fo_unique`). `triangle_passA_guarded`
instantiates `lbox_env_correct_guarded_fo` with the guarded run (`LBEval defaultFlags`, the flags of
the erasure theorems), with the condition `wfix` decided by the kernel.
-/

open Lean EraseProof NaturalModel.LBEvalFuel

namespace LcnfProof.LBEnv.Example

/-- `triangle_rec` of `benchmarks/FromLeanCommon.lean`. -/
def triangle_rec : Nat → Nat
  | 0 => 0
  | n + 1 => triangle_rec n + n

/-- `list_sum_foldl` of `benchmarks/FromLeanCommon.lean` (`List.replicate`, `List.foldl`). -/
def list_sum_foldl (n : Nat) : Nat := List.replicate n 1 |>.foldl Nat.add 0

end LcnfProof.LBEnv.Example

lb_program triangleProg := LcnfProof.LBEnv.Example.triangle_rec
lb_program listSumProg := LcnfProof.LBEnv.Example.list_sum_foldl

namespace LcnfProof.LBEnv.Example

/-- The program applied to the input `4`. -/
def triangleIn : LBTerm := .app triangleProg.2 (lbNat 4)

/-- `k` as a λ□env constructor value (unary). -/
def natV : Nat → EVal
  | 0 => .con natIid 0 []
  | k + 1 => .con natIid 1 [natV k]

theorem fo_lbNat : ∀ k, FOTerm (lbNat k)
  | 0 => FOTerm.ctor (args := []) (fun _ h => by cases h)
  | k + 1 => by
    show FOTerm (mkApps (.construct natIid 1 []) [lbNat k])
    exact FOTerm.ctor fun a ha => by
      rw [List.mem_singleton.mp ha]; exact fo_lbNat k

theorem foVal_natV : ∀ k, FOVal (natV k)
  | 0 => .con fun _ h => by cases h
  | k + 1 => .con fun w hw => by
    rw [List.mem_singleton.mp hw]; exact foVal_natV k

theorem rbE_natV : ∀ k, rbE (natV k) = lbNat k
  | 0 => rfl
  | k + 1 => by
    show mkApps (.construct natIid 1 []) [rbE (natV k)] = lbNat (k + 1)
    rw [rbE_natV k]; rfl

/-- The substitution evaluation (unguarded), by a kernel run. -/
theorem triangle_LBEval : LBEval unguardedFlags triangleProg.1 triangleIn (lbNat 6) :=
  lbEvalFuelU_sound (n := 200) rfl

/-- The environment evaluation, by a kernel run. -/
theorem triangle_EvalEnv : EvalEnv triangleProg.1 [] triangleIn (natV 6) :=
  evalF_sound (n := 200) rfl

theorem triangle_closed : closedn 0 triangleIn = true := rfl

theorem triangle_bodiesClosed : BodiesClosedL triangleProg.1 :=
  bodiesClosed_of_B (lenv := triangleProg.1) rfl

/-- `lbox_env_correct_fo` on the first run: an environment evaluation to a first-order value
whose read-back is `lbNat 6`; that value is `natV 6`, the result of the second run. -/
theorem triangle_passA :
    ∃ rv, EvalEnv triangleProg.1 [] triangleIn rv ∧ FOVal rv ∧ rbE rv = lbNat 6 ∧
      rv = natV 6 := by
  obtain ⟨rv, d, hfo, hrb, huniq⟩ :=
    lbox_env_correct_fo triangle_bodiesClosed triangle_LBEval triangle_closed (fo_lbNat 6)
  refine ⟨rv, d, hfo, hrb, (huniq (natV 6) ?_).symm⟩
  have := (foVal_natV 6).repr
  rwa [rbE_natV] at this

/-- The guarded substitution evaluation (`defaultFlags`, the flags of the erasure theorems) of the
same program, by the checked machine: the same result. -/
theorem triangle_LBEval_guarded : LBEval defaultFlags triangleProg.1 triangleIn (lbNat 6) :=
  lbEvalEnv_sound (n := 200) rfl

/-- Pass A from the guarded run: `lbox_env_correct_guarded_fo`, its conditions (`wfix` of the
program and of the constant bodies) decided by the kernel; the value is again `natV 6`. -/
theorem triangle_passA_guarded :
    ∃ rv, EvalEnv triangleProg.1 [] triangleIn rv ∧ FOVal rv ∧ rbE rv = lbNat 6 ∧
      rv = natV 6 := by
  obtain ⟨rv, d, hfo, hrb, huniq⟩ :=
    lbox_env_correct_guarded_fo triangle_bodiesClosed (lenvWfix_of_B rfl) triangle_LBEval_guarded
      triangle_closed rfl (fo_lbNat 6)
  refine ⟨rv, d, hfo, hrb, (huniq (natV 6) ?_).symm⟩
  have := (foVal_natV 6).repr
  rwa [rbE_natV] at this

/-! ## `list_sum_foldl 3` -/

/-- The program applied to the input `3`. -/
def listSumIn : LBTerm := .app listSumProg.2 (lbNat 3)

theorem listSum_LBEval : LBEval unguardedFlags listSumProg.1 listSumIn (lbNat 3) :=
  lbEvalFuelU_sound (n := 200) rfl

theorem listSum_EvalEnv : EvalEnv listSumProg.1 [] listSumIn (natV 3) :=
  evalF_sound (n := 200) rfl

theorem listSum_passA :
    ∃ rv, EvalEnv listSumProg.1 [] listSumIn rv ∧ FOVal rv ∧ rbE rv = lbNat 3 ∧
      rv = natV 3 := by
  obtain ⟨rv, d, hfo, hrb, huniq⟩ :=
    lbox_env_correct_fo (bodiesClosed_of_B (lenv := listSumProg.1) rfl) listSum_LBEval rfl
      (fo_lbNat 3)
  refine ⟨rv, d, hfo, hrb, (huniq (natV 3) ?_).symm⟩
  have := (foVal_natV 3).repr
  rwa [rbE_natV] at this

end LcnfProof.LBEnv.Example
