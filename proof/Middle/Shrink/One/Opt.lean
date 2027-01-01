import Middle.Shrink.One.Pass
import Middle.Shrink.One.Step
import Middle.Shrink.Red.Opt

/-!
# The pass for types with one kept field, with its guard, preserves values and well-formedness

* `oneStep_cases`, `oneStep_size`: the results of the step with its guard; it never makes the program larger;
* `optBox1K_eval`, `optBox1_eval`: the optional λ□ passes with this one;
* `optBox1_wf`, `optBox1K_natChecks`, `optBox1_wfE3B`, `optBox1_backOK`, `optBox1_size`: what the later stages need, from the guard.
-/

open Lean EraseProof
open LcnfProof.PassB.N (natChecks)
open LcnfProof.PassB.N.WfB (wfE3B)
open Pipeline Pipeline.Spec

namespace Middle.One

open Middle.LBoxNat
open Middle.Red

variable {K : Keep}

/-- **The results of `oneStep`**: `q`, or a program that is not larger and that the guard accepts: the reduced result of the pass, or M1–M9 of it. -/
theorem oneStep_cases (K : Keep) (n : Nat) (q₀ q : LProg) :
    oneStep K n q₀ q = q ∨ boxSize (oneStep K n q₀ q) ≤ boxSize q ∧ boxOK q₀ (oneStep K n q₀ q) = true ∧
      (oneStep K n q₀ q = redRun (ofProg K (pruneC q)) ∨
        frontCheckS (redRun (ofProg K (pruneC q))) = true ∧
          m4ProgK K n (redRun (ofProg K (pruneC q))) = some (oneStep K n q₀ q)) := by
  have ho : ∀ r, orSmaller q₀ q r = q ∨ boxSize (orSmaller q₀ q r) ≤ boxSize q ∧ boxOK q₀ (orSmaller q₀ q r) = true ∧ orSmaller q₀ q r = r := by
    intro r
    unfold orSmaller orElseOf
    split
    · split
      · exact .inr ⟨‹_›, ‹_›, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  have ho' := ho (redRun (ofProg K (pruneC q)))
  unfold oneStep
  dsimp only
  split
  · exact .inl rfl
  · split
    · rename_i hf
      split
      · rename_i q' hq
        split
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact .inr ⟨hc.1, hc.2, .inr ⟨hf, hq⟩⟩
        · exact ho'.imp_right fun h => ⟨h.1, h.2.1, .inl h.2.2⟩
      · exact ho'.imp_right fun h => ⟨h.1, h.2.1, .inl h.2.2⟩
    · exact .inl rfl

/-- **The step never makes the program larger**, on the declarations that the program reaches. -/
theorem oneStep_size (K : Keep) (n : Nat) (q₀ q : LProg) : boxSize (oneStep K n q₀ q) ≤ boxSize q := by
  rcases oneStep_cases K n q₀ q with e | h
  · rw [e]
  · exact h.1

section
variable (hK : KeepsRes LcnfProof.PassB.N.RNatS K) {I : InductiveId → Bool}
  (hKI : ∀ i, I i = true → K i.mutualBlockName = true) {w : LBTerm} (hw : RArg I w)
include hK hKI hw

/-- The pass with the reducer and M1–M9 after it keeps argument values. -/
theorem oneStep_eval {n : Nat} {q₀ q : LProg} (h : EvalW q w) : EvalW (oneStep K n q₀ q) w := by
  have hp : EvalW (pruneC q) w := by
    have := pruneC_eval (t := q.2) id h
    rwa [← pruneC_main q] at this
  have e : EvalW (redRun (ofProg K (pruneC q))) w := redRun_eval hw (ofProg_eval hK hKI hw hp)
  rcases oneStep_cases K n q₀ q with e' | ⟨-, -, e' | ⟨hc, hq⟩⟩
  · rw [e']; exact h
  · rw [e']; exact e
  · exact m4ProgK_eval hK hKI hw hc hq e

/-- **Values**, of every program with an argument value whose blocks the keep set keeps: `optBoxK_eval` with the pass for one field. -/
theorem optBox1K_eval {one : Bool} {o : BoxOpts} {n : Nat} {q₀ : LProg} (h : EvalW q₀ w) : EvalW (optBox1K K one o n q₀) w := by
  have hi := ite_ind (fun q => EvalW q w) (c := o.inst) (instStep_eval hK hKI hw (n := n) h) h
  have h1 := ite_ind (fun q => EvalW q w) (c := one) (oneStep_eval hK hKI hw (n := n) (q₀ := q₀) hi) hi
  exact ite_ind (fun q => EvalW q w) (c := o.fixConst) (fcStep_eval hw (q₀ := q₀) h1) h1

end

/-- **Values that are numbers**: `optBox_eval` with the pass for one field. -/
theorem optBox1_eval {one : Bool} {o : BoxOpts} {n : Nat} {q₀ : LProg} {v : Nat} (h : LBoxN.Eval q₀ v) :
    LBoxN.Eval (optBox1 one o n q₀) v :=
  optBox1K_eval keepsRes_natKeep (I := fun _ => false) (fun _ h => by cases h) (rarg_enc v) h

/-! ## What the guard gives -/

/-- A property that `q` has and that the guard gives, holds after the step. -/
theorem oneStep_ind {P : LProg → Prop} {K : Keep} {n : Nat} {q₀ q : LProg} (h : P q) (hg : ∀ q, boxOK q₀ q = true → P q) :
    P (oneStep K n q₀ q) := by
  rcases oneStep_cases K n q₀ q with e | h'
  · rw [e]; exact h
  · exact hg _ h'.2.1

/-- A property that `q₀` has and that the guard gives, holds after the passes. -/
theorem optBox1_ind {P : LProg → Prop} {K : Keep} {one : Bool} {o : BoxOpts} {n : Nat} {q₀ : LProg} (h : P q₀)
    (hg : ∀ q, boxOK q₀ q = true → P q) : P (optBox1K K one o n q₀) := by
  have hi : P (if o.inst then instStep K n q₀ else q₀) :=
    optBox_ind (P := P) (K := K) (o := { inst := o.inst, fixConst := false, oneField := false }) (n := n) h hg
  have h2 := ite_ind P (c := one) (oneStep_ind (K := K) (n := n) hi hg) hi
  have ho : ∀ q r, P q → P (orElseOf q₀ q r) := fun q r hq => by
    unfold orElseOf; split
    · exact hg _ ‹_›
    · exact hq
  exact ite_ind P (c := o.fixConst) (by unfold fcStep; exact ho _ _ h2) h2

/-- **Well-formedness.** -/
theorem optBox1_wf {one : Bool} {o : BoxOpts} {n : Nat} {q₀ : LProg} (h : WfLB q₀) : WfLB (optBox1 one o n q₀) :=
  optBox1_ind h fun _ hq => wfLB_of_checks (boxOK_spec hq).1 (boxOK_spec hq).2.1

/-- The check that the compiler front has as a field. -/
theorem optBox1K_natChecks {K : Keep} {one : Bool} {o : BoxOpts} {n : Nat} {q₀ : LProg} (h : natChecks q₀.1 q₀.2 = true) :
    natChecks (optBox1K K one o n q₀).1 (optBox1K K one o n q₀).2 = true :=
  optBox1_ind (P := fun q => natChecks q.1 q.2 = true) h fun _ hq => (boxOK_spec hq).2.1

/-- The passes never make the check before pass B fail. -/
theorem optBox1_wfE3B {one : Bool} {o : BoxOpts} {n : Nat} {q₀ : LProg} (h : wfE3B q₀ = true) : wfE3B (optBox1 one o n q₀) = true :=
  optBox1_ind (P := fun q => wfE3B q = true) h fun _ hq => (boxOK_spec hq).2.2.1

/-- The passes never make pass B or the check after it fail. -/
theorem optBox1_backOK {one : Bool} {o : BoxOpts} {n : Nat} {q₀ : LProg} (h : backOK q₀ = true) : backOK (optBox1 one o n q₀) = true :=
  optBox1_ind (P := fun q => backOK q = true) h fun _ hq => (boxOK_spec hq).2.2.2.2

/-- **The bound on the growth**, on the declarations that the program reaches. -/
theorem optBox1_size (one : Bool) (o : BoxOpts) (n : Nat) (q₀ : LProg) : boxSize (optBox1 one o n q₀) ≤ 2 * boxSize q₀ :=
  optBox1_ind (P := fun q => boxSize q ≤ 2 * boxSize q₀) (by omega) fun _ hq => (boxOK_spec hq).2.2.2.1

end Middle.One
