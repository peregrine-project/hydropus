import NaturalModel.LBEvalFuel.Basic

/-!
# Monotonicity of the λ□ fuel evaluator in the fuel

`lbEvalFuel_mono`: a result of the fuel evaluator at fuel `n` is its result at every fuel `m ≥ n`:
more fuel gives the same result. From `step_mono`: `step` is monotone in the evaluator of its
premises for the order `EvLe` (every result of the first is a result of the second).
-/

open Lean EraseProof

namespace NaturalModel.LBEvalFuel

set_option linter.unnecessarySimpa false

/-- `ev'` extends `ev`. -/
def EvLe (ev ev' : LBTerm → Option LBTerm) : Prop := ∀ t v, ev t = some v → ev' t = some v

theorem appStep_mono {lenv} {ev ev' : LBTerm → Option LBTerm} (H : EvLe ev ev') {f' a' v : LBTerm}
    (h : appStep ev lenv f' a' = some v) : appStep ev' lenv f' a' = some v := by
  unfold appStep at h ⊢
  repeat' split
  all_goals first
    | exact H _ _ (by simpa [*] using h)
    | simpa [*] using h
    | (simp_all; obtain ⟨⟨_, _, _⟩, _⟩ := h; omega)
    | (simp_all; done)

theorem caseStep_mono {lenv} {ev ev' : LBTerm → Option LBTerm} (H : EvLe ev ev') {ind pars brs}
    {dv v : LBTerm} (h : caseStep ev lenv ind pars brs dv = some v) :
    caseStep ev' lenv ind pars brs dv = some v := by
  unfold caseStep at h ⊢
  repeat' split
  all_goals first
    | exact H _ _ (by simpa [*] using h)
    | simpa [*] using h
    | (simp_all; obtain ⟨⟨_, _, _⟩, _⟩ := h; omega)
    | (simp_all; done)

theorem projStep_mono {lenv} {ev ev' : LBTerm → Option LBTerm} (H : EvLe ev ev') {p}
    {dv v : LBTerm} (h : projStep ev lenv p dv = some v) : projStep ev' lenv p dv = some v := by
  unfold projStep at h ⊢
  repeat' split
  all_goals first
    | exact H _ _ (by simpa [*] using h)
    | simpa [*] using h
    | (simp_all; obtain ⟨⟨_, _, _⟩, _⟩ := h; omega)
    | (simp_all; done)

theorem step_mono {lenv} {ev ev' : LBTerm → Option LBTerm} (H : EvLe ev ev') :
    EvLe (step ev lenv) (step ev' lenv) := by
  intro t v h
  cases t with
  | const kn =>
    simp only [step] at h ⊢
    repeat' split
    all_goals first
      | exact H _ _ (by simpa [*] using h)
      | simpa [*] using h
  | letIn na b0 b1 =>
    simp only [step] at h ⊢
    split at h
    · rename_i v0 h0
      rw [H _ _ h0]
      exact H _ _ h
    · cases h
  | app f a =>
    simp only [step] at h ⊢
    split at h
    · rename_i f' a' hf ha
      rw [H _ _ hf, H _ _ ha]
      exact appStep_mono H h
    · cases h
  | case ip discr brs =>
    obtain ⟨ind, pars⟩ := ip
    simp only [step] at h ⊢
    split at h
    · rename_i dv hd
      rw [H _ _ hd]
      exact caseStep_mono H h
    · cases h
  | proj p discr =>
    simp only [step] at h ⊢
    split at h
    · rename_i dv hd
      rw [H _ _ hd]
      exact projStep_mono H h
    · cases h
  | _ => exact h

theorem lbEvalFuel_succ {n : Nat} {lenv : GlobalDeclarations} :
    EvLe (lbEvalFuel n lenv) (lbEvalFuel (n + 1) lenv) := by
  induction n with
  | zero => intro t v h; cases h
  | succ n ih => exact step_mono ih

/-- More fuel gives the same result. -/
theorem lbEvalFuel_mono {n m : Nat} {lenv : GlobalDeclarations} {t v : LBTerm} (hnm : n ≤ m)
    (h : lbEvalFuel n lenv t = some v) : lbEvalFuel m lenv t = some v := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact lbEvalFuel_succ _ _ ih

end NaturalModel.LBEvalFuel
