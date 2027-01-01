import Middle.Shrink.One.Pass
import Middle.Shrink.Red.Box
import Middle.Shrink.Red.Pass
import Middle.Shrink.Div.FixConstVal
import Middle.LBoxNat.RealizerRoute
import Middle.LBoxWf.Compose
import Middle.Shrink.Unrec.Pass

/-!
# The optional λ□ passes preserve values and well-formedness

* `optBox_eval`: values, with no premise on the program: every check is in the function; `optBoxK_eval`: values that are constructor trees;
* `optBox_wf`, `optBox_natChecks`, `optBox_wfE3B`: the conditions of the later stages;
* `optBox_size`: the growth is at most twofold; `redRun_size`, `oneStep_size`: the reducer and the pass `oneField` do not grow the program;
* `boxPass o n`: `unrecProg`, M1–M9 and the optional passes as one pass of the pipeline, in the place of `Middle.Unrec.boxPass n`;
* `boxCompile_off`: with all options off it compiles as `Middle.Unrec.boxPass n`.
-/

open Lean EraseProof
open Pipeline Pipeline.Spec
open LcnfProof.PassB.N (natChecks)
open LcnfProof.PassB.N.WfB (wfE3B)
open Middle.LBoxNat (StageV frontCheckS inv0 Keep KeepsRes RArg m4ProgK)
open Middle.Div (fcProg fcProg_stageV)
open Middle.One (keepData keepData_of keepsRes_keepData ofProg ofProg_eval pruneC pruneC_eval pruneC_main)

namespace Middle.Red

/-! ## Values -/

/-- The strict value of a λ□ program with the operations of `Nat`. -/
abbrev EvalW (q : LProg) (w : LBTerm) : Prop := LcnfProof.PassB.N.LBEvalS LcnfProof.PassB.N.RNatS defaultFlags q.1 q.2 w

/-- **The results of `oneStep`**: `q`, or a program that is not larger and that the guard accepts: the reduced result of the pass, or M1–M9 of it. -/
theorem oneStep_cases (K : Keep) (n : Nat) (q₀ q : LProg) :
    oneStep K n q₀ q = q ∨ boxSize (oneStep K n q₀ q) ≤ boxSize q ∧ boxOK q₀ (oneStep K n q₀ q) = true ∧
      (oneStep K n q₀ q = redRun (ofProg (keepData K) (pruneC q)) ∨
        frontCheckS (redRun (ofProg (keepData K) (pruneC q))) = true ∧
          m4ProgK K n (redRun (ofProg (keepData K) (pruneC q))) = some (oneStep K n q₀ q)) := by
  have ho : ∀ r, orSmaller q₀ q r = q ∨ boxSize (orSmaller q₀ q r) ≤ boxSize q ∧ boxOK q₀ (orSmaller q₀ q r) = true ∧ orSmaller q₀ q r = r := by
    intro r
    unfold orSmaller orElseOf
    split
    · split
      · exact .inr ⟨‹_›, ‹_›, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  have ho' := ho (redRun (ofProg (keepData K) (pruneC q)))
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

/-- **The pass `oneField` never makes the program larger**, on the declarations that the program reaches. -/
theorem oneStep_size (K : Keep) (n : Nat) (q₀ q : LProg) : boxSize (oneStep K n q₀ q) ≤ boxSize q := by
  rcases oneStep_cases K n q₀ q with e | h
  · rw [e]
  · exact h.1

section
variable {K : Keep} (hK : KeepsRes LcnfProof.PassB.N.RNatS K) {I : InductiveId → Bool}
  (hKI : ∀ i, I i = true → K i.mutualBlockName = true) {w : LBTerm} (hw : RArg I w)

include hK hKI hw in
/-- M1–M9 keep an argument value whose blocks `K` keeps, from the check on the input. -/
theorem m4ProgK_eval {n : Nat} {p q : LProg} (hc : frontCheckS p = true) (hq : m4ProgK K n p = some q) (h : EvalW p w) : EvalW q w :=
  Middle.LBoxNat.lboxHypV hK hKI n hw h hq (Middle.LBoxNat.frontCheckS_eq p ▸ hc) _ h

include hw in
theorem redRun_eval {q₀ : LProg} (h : EvalW q₀ w) : EvalW (redRun q₀) w := by
  unfold redRun
  split
  · exact redIter_stageV (I := I) 4 ‹_› w hw h
  · exact h

theorem orElse_eval {q₀ r : LProg} (h : EvalW q₀ w) (hr : EvalW r w) : EvalW (orElse q₀ r) w := by
  unfold orElse orElseOf; split
  · exact hr
  · exact h

include hK hKI hw in
theorem instStep_eval {n : Nat} {q₀ : LProg} (h : EvalW q₀ w) : EvalW (instStep K n q₀) w := by
  have e := redRun_eval hw h
  unfold instStep
  dsimp only
  split
  · split
    · split
      · exact m4ProgK_eval hK hKI hw ‹_› ‹_› e
      · exact orElse_eval h e
    · exact orElse_eval h e
  · exact h

include hK hKI hw in
theorem oneStep_eval {n : Nat} {q₀ q : LProg} (h : EvalW q w) : EvalW (oneStep K n q₀ q) w := by
  have hp : EvalW (pruneC q) w := by
    have := pruneC_eval (t := q.2) id h
    rwa [← pruneC_main q] at this
  have e : EvalW (redRun (ofProg (keepData K) (pruneC q))) w :=
    redRun_eval hw (ofProg_eval (keepsRes_keepData hK) (fun i hi => keepData_of (hKI i hi)) hw hp)
  rcases oneStep_cases K n q₀ q with e' | ⟨-, -, e' | ⟨hc, hq⟩⟩
  · rw [e']; exact h
  · rw [e']; exact e
  · exact m4ProgK_eval hK hKI hw hc hq e

include hw in
theorem fcStep_eval {q₀ q : LProg} (h : EvalW q w) : EvalW (fcStep q₀ q) w := by
  unfold fcStep orElseOf
  split
  · exact fcProg_stageV (I := I) _ w hw (unshadowProg_stageV (I := I) q w hw h)
  · exact h

end

theorem ite_ind (P : LProg → Prop) {c : Bool} {a b : LProg} (ha : P a) (hb : P b) : P (if c then a else b) := by
  cases c
  · exact hb
  · exact ha

/-- **Values**, of every program with an argument value whose blocks the keep set keeps. The route from λ□ files uses this theorem. -/
theorem optBoxK_eval {K : Keep} (hK : KeepsRes LcnfProof.PassB.N.RNatS K) {I : InductiveId → Bool}
    (hKI : ∀ i, I i = true → K i.mutualBlockName = true) {w : LBTerm} (hw : RArg I w) {o : BoxOpts} {n : Nat} {q₀ : LProg}
    (h : EvalW q₀ w) : EvalW (optBoxK K o n q₀) w := by
  have hi := ite_ind (fun q => EvalW q w) (c := o.inst) (instStep_eval hK hKI hw (n := n) h) h
  have h1 := ite_ind (fun q => EvalW q w) (c := o.oneField) (oneStep_eval hK hKI hw (n := n) (q₀ := q₀) hi) hi
  exact ite_ind (fun q => EvalW q w) (c := o.fixConst) (fcStep_eval hw (q₀ := q₀) h1) h1

/-- **Values that are numbers.** Both fronts use this theorem. -/
theorem optBox_eval {o : BoxOpts} {n : Nat} {q₀ : LProg} {v : Nat} (h : LBoxN.Eval q₀ v) :
    LBoxN.Eval (optBox o n q₀) v :=
  optBoxK_eval Middle.LBoxNat.keepsRes_natKeep (I := fun _ => false) (fun _ h => by cases h) (Middle.LBoxNat.rarg_enc v) h

/-! ## What the guard gives -/

/-- A property that `q₀` has and that the guard gives, holds after the passes. -/
theorem optBox_ind {P : LProg → Prop} {K : Keep} {o : BoxOpts} {n : Nat} {q₀ : LProg} (h : P q₀)
    (hg : ∀ q, boxOK q₀ q = true → P q) : P (optBoxK K o n q₀) := by
  have ho : ∀ r, P (orElse q₀ r) := fun r => by
    unfold orElse orElseOf; split
    · exact hg _ ‹_›
    · exact h
  have hi : P (instStep K n q₀) := by
    unfold instStep
    dsimp only
    split
    · split
      · split
        · exact hg _ ‹_›
        · exact ho _
      · exact ho _
    · exact h
  have hf : ∀ q, P q → P (fcStep q₀ q) := fun q hq => by
    unfold fcStep orElseOf
    split
    · exact hg _ ‹_›
    · exact hq
  have ho1 : ∀ q, P q → P (oneStep K n q₀ q) := fun q hq => by
    rcases oneStep_cases K n q₀ q with e | h'
    · rw [e]; exact hq
    · exact hg _ h'.2.1
  have hi := ite_ind P (c := o.inst) hi h
  have h1 := ite_ind P (c := o.oneField) (ho1 _ hi) hi
  exact ite_ind P (c := o.fixConst) (hf _ h1) h1

theorem boxOK_spec {q₀ q : LProg} (h : boxOK q₀ q = true) :
    frontCheckS q = true ∧ natChecks q.1 q.2 = true ∧ wfE3B q = true ∧ boxSize q ≤ 2 * boxSize q₀ ∧ backOK q = true := by
  simp only [boxOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.1.1.1.1, h.1.2⟩

/-- **Well-formedness.** -/
theorem optBox_wf {o : BoxOpts} {n : Nat} {q₀ : LProg} (h : WfLB q₀) : WfLB (optBox o n q₀) :=
  optBox_ind h fun _ hq => wfLB_of_checks (boxOK_spec hq).1 (boxOK_spec hq).2.1

/-- The check that the compiler front has as a field (`LcnfPure.natOK`). -/
theorem optBox_natChecks {K : Keep} {o : BoxOpts} {n : Nat} {q₀ : LProg} (h : natChecks q₀.1 q₀.2 = true) :
    natChecks (optBoxK K o n q₀).1 (optBoxK K o n q₀).2 = true :=
  optBox_ind (P := fun q => natChecks q.1 q.2 = true) h fun _ hq => (boxOK_spec hq).2.1

/-- **The passes never make the check before pass B fail.** -/
theorem optBox_wfE3B {o : BoxOpts} {n : Nat} {q₀ : LProg} (h : wfE3B q₀ = true) : wfE3B (optBox o n q₀) = true :=
  optBox_ind (P := fun q => wfE3B q = true) h fun _ hq => (boxOK_spec hq).2.2.1

/-- **The passes never make pass B or the check after it fail.** -/
theorem optBox_backOK {o : BoxOpts} {n : Nat} {q₀ : LProg} (h : backOK q₀ = true) : backOK (optBox o n q₀) = true :=
  optBox_ind (P := fun q => backOK q = true) h fun _ hq => (boxOK_spec hq).2.2.2.2

/-! ## Size -/

/-- **The bound on the growth**, on the declarations that the program reaches. -/
theorem optBox_size (o : BoxOpts) (n : Nat) (q₀ : LProg) : boxSize (optBox o n q₀) ≤ 2 * boxSize q₀ :=
  optBox_ind (P := fun q => boxSize q ≤ 2 * boxSize q₀) (by omega) fun _ hq => (boxOK_spec hq).2.2.2.1

/-- The reducer does not grow the program. -/
theorem redRun_size (q₀ : LProg) : progSize (redRun q₀) ≤ progSize q₀ := by
  unfold redRun; split
  · exact redIter_size 4 q₀
  · exact Nat.le_refl _

/-! ## M1–M9 and the optional passes, for the compiler front -/

/-- With both options off the function is that of M1–M9. -/
theorem boxRun_off (n : Nat) (p : LProg) : boxRun .off n p = Middle.M4.m4Prog n p := by
  have h : optBox .off n = id := rfl
  rw [boxRun, h, Option.map_id, id]

/-- **Values**, from the check on the output of the front. -/
theorem boxRun_eval {o : BoxOpts} {n : Nat} {p q : LProg} {v : Nat} (hc : frontCheckS p = true)
    (hq : boxRun o n p = some q) (h : LBoxN.Eval p v) : LBoxN.Eval q v := by
  obtain ⟨q₀, h0, rfl⟩ := Option.map_eq_some_iff.mp hq
  exact optBox_eval (m4ProgK_eval Middle.LBoxNat.keepsRes_natKeep (I := fun _ => false) (fun _ h => by cases h) (Middle.LBoxNat.rarg_enc v)
    hc h0 h)

/-! ## The pass of the pipeline -/

/-- The compiler of `boxPass`: `unrecProg`, M1–M9, the optional passes. -/
def boxCompile (o : BoxOpts) (n : Nat) (p : LProg) : Except Unit LProg := (Middle.Unrec.boxCompile n p).map (optBox o n)

theorem boxCompile_ok {o : BoxOpts} {n : Nat} {p q : LProg} (h : boxCompile o n p = .ok q) :
    ∃ q₀, Middle.Unrec.boxCompile n p = .ok q₀ ∧ q = optBox o n q₀ := by
  unfold boxCompile at h
  cases e : Middle.Unrec.boxCompile n p with
  | error _ => rw [e] at h; cases h
  | «ok» q₀ => rw [e] at h; cases h; exact ⟨q₀, rfl, rfl⟩

/-- With both options off the compiler is that of `Middle.Unrec.boxPass`. -/
theorem boxCompile_off (n : Nat) (p : LProg) : boxCompile .off n p = Middle.Unrec.boxCompile n p := by
  unfold boxCompile
  cases Middle.Unrec.boxCompile n p <;> rfl

/-- **`unrecProg`, M1–M9 and the optional passes as a pass.** -/
def boxPass (o : BoxOpts) (n : Nat) : PassI LBoxN LBoxN where
  Err := Unit
  compile := boxCompile o n
  pre := WfLB
  post := WfLB
  Rel _ v m := m = v
  wf := fun hp hq => by
    obtain ⟨q₀, h0, rfl⟩ := boxCompile_ok hq
    exact optBox_wf ((Middle.Unrec.boxPass n).wf hp h0)
  correct := fun hp hq hv => by
    obtain ⟨q₀, h0, rfl⟩ := boxCompile_ok hq
    obtain ⟨m, hm, e⟩ := (Middle.Unrec.boxPass n).correct hp h0 hv
    exact ⟨m, optBox_eval hm, e⟩

end Middle.Red
