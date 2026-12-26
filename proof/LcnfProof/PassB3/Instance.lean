import LcnfProof.PassB3.Single
import LcnfProof.PassB3.FirstOrder
import LcnfProof.PassB.Example
import FromLeanCommon
import NaturalModel.EraseSim3.InstNatRun

/-!
# Non-vacuity of the correctness of pass B

Two programs of the eraser's corpus, erased as the corpus is (`lb_program`, unary
`Nat`):
* `demo0 ()` of `benchmarks/FromLeanCommon.lean` (`[(), (), ()]`: constructors applied with `app`,
  a constant, a closed `λ` applied);
* `predC 3` of `NaturalModel/EraseSim3/InstNatRun.lean` (`Nat.casesOn`: a `case` on a constructor
  value, a constant, a closed `λ` applied).

For each: the λ□env derivation is a kernel run of `evalF` (`evalF_sound`); `passBOut`
succeeds and every hypothesis of the correctness of pass B is discharged (`progHyp_single`, from the Boolean
checks `progCheck`, `wrapsOK`, the single origin, by kernel runs); the theorem gives a λpure value
related by `W`. The λpure run itself is also a kernel run (`checkB`). For `predC 3` the
result is first-order and `passB_correct_fo` applies.
-/

open Lean EraseProof NaturalModel.LBEvalFuel

namespace LcnfProof.PassB.Instance3

open LcnfProof.LBEnv LcnfProof.LBEnv.Example LcnfProof.PassB LcnfProof.PassB.Example
  LcnfProof.Impure

end LcnfProof.PassB.Instance3

lb_program demo0Prog := demo0
lb_program predCProg := NaturalModel.EraseSim3.InstNatRun.predC

namespace LcnfProof.PassB.Instance3

open LcnfProof.LBEnv LcnfProof.LBEnv.Example LcnfProof.PassB LcnfProof.PassB.Example
  LcnfProof.Impure

/-- The output of a successful compilation. -/
def outOf : Except PassBError PassBOut → PassBOut
  | .ok o => o
  | .error _ => ⟨#[], List.nil⟩

def isOkB : Except PassBError PassBOut → Bool
  | .ok _ => true
  | .error _ => false

theorem eq_ok_outOf {x : Except PassBError PassBOut} (h : isOkB x = true) : x = .ok (outOf x) := by
  cases x <;> simp_all [isOkB, outOf]

/-- The value of a fuel run, if any. -/
def valOf : Option EVal → EVal
  | some v => v
  | none => .box

theorem eq_some_valOf {x : Option EVal} (h : x.isSome = true) : x = some (valOf x) := by
  cases x <;> simp_all [valOf]

/-! ## `demo0 ()` -/

def demo0In : LBTerm := .app demo0Prog.2 .box
def demo0Out : PassBOut := outOf (passBOut demo0Prog.1 demo0In)
def demo0V : EVal := valOf (evalF 200 demo0Prog.1 List.nil demo0In)

theorem demo0_EvalEnv : EvalEnv demo0Prog.1 List.nil demo0In demo0V :=
  evalF_sound (n := 200) (eq_some_valOf (by decide +kernel))

theorem demo0_passBOut : passBOut demo0Prog.1 demo0In = .ok demo0Out :=
  eq_ok_outOf (by decide +kernel)

theorem demo0_hyp : ProgHyp demo0Prog.1 demo0In demo0Out :=
  progHyp_single (kn := ⟨.MPfile List.nil, "demo0"⟩) demo0_passBOut (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The correctness of pass B on `demo0 ()`, every hypothesis discharged. -/
theorem demo0_correct :
    ∃ n w, Impure.evalDecl (progOfDecls demo0Out.decls) n mainName = .ok w ∧
      W demo0Prog.1 (originOf demo0Out) demo0V w :=
  passB_correct demo0_EvalEnv demo0_passBOut demo0_hyp

/-- The λpure side by a kernel run (`checkB`). -/
theorem demo0_run : ∃ out w, passBOut demo0Prog.1 demo0In = .ok out ∧
    Impure.evalDecl (progOfDecls out.decls) 1000 mainName = .ok w ∧
    W demo0Prog.1 (originOf out) demo0V w :=
  checkB_sound (by decide +kernel)

/-! ## `predC 3` -/

def predCIn : LBTerm := .app predCProg.2 (lbNat 3)
def predCOut : PassBOut := outOf (passBOut predCProg.1 predCIn)

theorem predC_EvalEnv : EvalEnv predCProg.1 List.nil predCIn (natV 2) :=
  evalF_sound (n := 200) rfl

theorem predC_passBOut : passBOut predCProg.1 predCIn = .ok predCOut :=
  eq_ok_outOf (by decide +kernel)

theorem predC_hyp : ProgHyp predCProg.1 predCIn predCOut :=
  progHyp_single (kn := ⟨.MPdot (.MPdot (.MPdot (.MPfile List.nil) "NaturalModel") "EraseSim3")
      "InstNatRun", "predC"⟩) predC_passBOut (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The correctness of pass B on `predC 3`, every hypothesis discharged. -/
theorem predC_correct :
    ∃ n w, Impure.evalDecl (progOfDecls predCOut.decls) n mainName = .ok w ∧
      W predCProg.1 (originOf predCOut) (natV 2) w :=
  passB_correct predC_EvalEnv predC_passBOut predC_hyp

/-- The first-order corollary on `predC 3`: the λpure value is the one every `W` relates to
`natV 2`. -/
theorem predC_correct_fo :
    ∃ n w, Impure.evalDecl (progOfDecls predCOut.decls) n mainName = .ok w ∧
      ∀ (O : Name → Option Origin) (w' : IVal), W predCProg.1 O (natV 2) w' → w' = w :=
  passB_correct_fo predC_EvalEnv predC_passBOut predC_hyp (foVal_natV 2)

/-- The λpure side by a kernel run (`checkB`). -/
theorem predC_run : ∃ out w, passBOut predCProg.1 predCIn = .ok out ∧
    Impure.evalDecl (progOfDecls out.decls) 1000 mainName = .ok w ∧
    W predCProg.1 (originOf out) (natV 2) w :=
  checkB_sound (by decide +kernel)

end LcnfProof.PassB.Instance3
