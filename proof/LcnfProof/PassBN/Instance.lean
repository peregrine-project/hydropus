import LcnfProof.PassBN.FirstOrder
import LcnfProof.PassBN.Fuel
import LcnfProof.PassB3.Instance
import Asm.Nat.NonVacuity
import Asm.Nat.CaseRun

/-!
# Non-vacuity of pass B with `Nat` primitives

Four λ□ programs over numbers above the machine range, through `PassB.N.passBOut`:

* `L1`/`T1`: `Nat.add (Nat.pow 2 100) 1` and `L2`/`T2`: `Nat.gcd (Nat.mul (Nat.pow 2 100) 3)
  (Nat.mul (Nat.pow 2 90) 9)`, both emitted by the eraser under `nat := .machine`
  (`hpure1`, `hpure2`);
* `LC`/`TC`: `Nat.casesOn (2 ^ 100 + 1) 7 (fun m => Nat.add m 2)`, emitted by the eraser
  (`hpureC`): a `let`, a `case` on `Nat.beq` (a `Bool` result), a `λ` applied to `Nat.sub`;
* `LR3`/`TR3`: `pow2 70` with `pow2 n = if n == 0 then 1 else 2 * pow2 (n - 1)`, a fixpoint over
  `Nat.beq`, `Nat.sub`, `Nat.mul` (written in the shapes of the eraser's output; the eraser leaves
  `Nat.rec` unrealised); its result `2 ^ 70` is above `2 ^ 64`.

For each: the λ□env derivation is a kernel run of a fuel evaluator (`evalF_sound`); `passBOut`
succeeds and `inputCheck` holds (kernel runs); `passB_correct_fo'` applies with no other
hypothesis; the λpure program, run by the kernel, returns the number (`run*`). For `TR3` the λ□
evaluation `evalD RNat` (the evaluator for `LBEvalD RNat`) returns `enc (2 ^ 70)`.
-/

open Lean EraseProof LcnfProof.LBEnv LcnfProof.Impure LcnfProof.PassB AsmNat AsmNat.NonVacuity
open LcnfProof.PassB.Instance3 (outOf isOkB eq_ok_outOf)

namespace LcnfProof.PassB.N.Instance

/-- The λpure run of a compiled program returns `w`. -/
def runB (lenv : GlobalDeclarations) (t : LBTerm) (fuel : Nat) : Option IVal :=
  match passBOut lenv t with
  | .ok out =>
    match Impure.evalDecl (progOfDecls out.decls) fuel mainName with
    | .ok w => some w
    | _ => none
  | .error _ => none

theorem runB_sound {lenv : GlobalDeclarations} {t : LBTerm} {fuel : Nat} {w : IVal}
    (h : runB lenv t fuel = some w) :
    ∃ out, passBOut lenv t = .ok out ∧ Impure.evalDecl (progOfDecls out.decls) fuel mainName = .ok w := by
  unfold runB at h
  split at h
  · rename_i out hout
    split at h
    · rename_i w' hw
      cases h
      exact ⟨out, hout, hw⟩
    · cases h
  · cases h

/-! ## `2 ^ 100 + 1` -/

def out1 : PassBOut := outOf (passBOut L1 T1)

theorem eval1 : EvalEnv L1 List.nil T1 (encV v1) := evalF_sound (n := 10) (by krfl)

theorem passBOut1 : passBOut L1 T1 = .ok out1 := eq_ok_outOf (by decide +kernel)

theorem input1 : inputCheck L1 T1 = true := by decide +kernel

/-- `passB_correct_fo'` on `T1`. -/
theorem correct1 :
    ∃ n w, Impure.evalDecl (progOfDecls out1.decls) n mainName = .ok w ∧
      ∀ (O : Name → Option Origin) (w' : IVal), W L1 O (encV v1) w' → w' = w :=
  passB_correct_fo' eval1 passBOut1 input1 (.num (decV_encV v1))

/-- The λpure run (kernel). -/
theorem run1 : runB L1 T1 20 = some (.num 1267650600228229401496703205377) := by krfl

/-- The λpure result is the number `v1`, the one that `correct1` predicts. -/
theorem result1 : ∃ n, Impure.evalDecl (progOfDecls out1.decls) n mainName = .ok (.num v1) := by
  obtain ⟨n, w, hn, hw⟩ := correct1
  exact ⟨n, (hw (fun _ => none) (.num v1) (.num (decV_encV v1))) ▸ hn⟩

/-! ## The gcd of two 31-digit numbers -/

def out2 : PassBOut := outOf (passBOut L2 T2)

theorem eval2 : EvalEnv L2 List.nil T2 (encV v2) := evalF_sound (n := 20) (by krfl)

theorem passBOut2 : passBOut L2 T2 = .ok out2 := eq_ok_outOf (by decide +kernel)

theorem input2 : inputCheck L2 T2 = true := by decide +kernel

theorem correct2 :
    ∃ n w, Impure.evalDecl (progOfDecls out2.decls) n mainName = .ok w ∧
      ∀ (O : Name → Option Origin) (w' : IVal), W L2 O (encV v2) w' → w' = w :=
  passB_correct_fo' eval2 passBOut2 input2 (.num (decV_encV v2))

theorem run2 : runB L2 T2 30 = some (.num 3713820117856140824697372672) := by krfl

/-! ## `Nat.casesOn` above the machine range -/

def outC : PassBOut := outOf (passBOut LC TC)

theorem evalC : EvalEnv LC List.nil TC (encV (2 ^ 100 + 2)) := evalF_sound (n := 20) (by krfl)

theorem passBOutC : passBOut LC TC = .ok outC := eq_ok_outOf (by decide +kernel)

theorem inputC : inputCheck LC TC = true := by decide +kernel

theorem correctC :
    ∃ n w, Impure.evalDecl (progOfDecls outC.decls) n mainName = .ok w ∧
      ∀ (O : Name → Option Origin) (w' : IVal), W LC O (encV (2 ^ 100 + 2)) w' → w' = w :=
  passB_correct_fo' evalC passBOutC inputC (.num (decV_encV _))

theorem runC : runB LC TC 50 = some (.num (2 ^ 100 + 2)) := by krfl

/-! ## A recursion to `2 ^ 70` -/

/-- `Nat.beq`, `Nat.sub`, `Nat.mul` as axioms, and `Bool` as the eraser registers it. -/
def LR3 : GlobalDeclarations :=
  List.cons (kN "beq", .constantDecl ⟨none⟩) <| List.cons (kN "sub", .constantDecl ⟨none⟩) <|
    List.cons (kN "mul", .constantDecl ⟨none⟩) <|
    List.cons (boolInd.mutualBlockName, .inductiveDecl ⟨.finite, 0, List.cons bodyBool List.nil⟩)
      List.nil

/-- `pow2 n = if n == 0 then 1 else 2 * pow2 (n - 1)`: index 0 of the body is `n`, index 1 the
fixpoint; branch 0 of the `case` on `Bool` is `false`. -/
def pow2Body : LBTerm :=
  .lambda (.named "n")
    (.case (boolInd, 0) (binT "beq" (.bvar 0) (primN 0))
      (List.cons (List.nil, binT "mul" (primN 2) (.app (.bvar 1) (binT "sub" (.bvar 0) (primN 1))))
        (List.cons (List.nil, primN 1) List.nil)))

def TR3 : LBTerm :=
  .app (.fix (List.cons { name := .named "pow2", body := pow2Body } List.nil) 0) (primN 70)

theorem pow2_70 : (2 : Nat) ^ 70 = 1180591620717411303424 ∧ 2 ^ 64 < 2 ^ 70 := by decide

/-- The λ□ evaluation under `LBEvalD RNat` (kernel run of `evalD`). -/
theorem evalD3 : evalD RNat 1000 LR3 TR3 = some (enc (2 ^ 70)) := by krfl

theorem lbEvalD3 : LBEvalD RNat defaultFlags LR3 TR3 (enc (2 ^ 70)) := evalD_sound evalD3

def out3 : PassBOut := outOf (passBOut LR3 TR3)

theorem eval3 : EvalEnv LR3 List.nil TR3 (encV (2 ^ 70)) := evalF_sound (n := 1000) (by krfl)

theorem passBOut3 : passBOut LR3 TR3 = .ok out3 := eq_ok_outOf (by decide +kernel)

theorem input3 : inputCheck LR3 TR3 = true := by decide +kernel

theorem correct3 :
    ∃ n w, Impure.evalDecl (progOfDecls out3.decls) n mainName = .ok w ∧
      ∀ (O : Name → Option Origin) (w' : IVal), W LR3 O (encV (2 ^ 70)) w' → w' = w :=
  passB_correct_fo' eval3 passBOut3 input3 (.num (decV_encV _))

theorem run3 : runB LR3 TR3 2000 = some (.num 1180591620717411303424) := by krfl

/-- The output of `TR3` has a fixpoint global. -/
theorem hasFix3 : out3.origins.any (fun p => match p.2 with | .fix .. => true | _ => false) = true := by
  decide +kernel

end LcnfProof.PassB.N.Instance
