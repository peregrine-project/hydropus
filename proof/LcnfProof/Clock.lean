import LcnfProof.Semantics

/-!
# Clock monotonicity

If an evaluation succeeds with clock `n`, it succeeds with the same value with any larger clock:
`evalCode_mono`, `evalLet_mono`, `applyVal_mono`, and `evalDecl_mono`. The proof is one induction
on the clock for the three mutually recursive functions (`mono_aux`); in each case the two sides
have the same shape except for the clock passed to recursive calls, and the tactic `mono_step`
splits the matches of both sides together and closes the leaves with the induction hypotheses.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof

theorem Res.bind_mono {α β} {r r' : Res α} {f g : α → Res β} {v : β}
    (hr : ∀ w, r = .ok w → r' = .ok w) (hf : ∀ a w, f a = .ok w → g a = .ok w) :
    (r >>= f) = .ok v → (r' >>= g) = .ok v := by
  intro h
  cases r with
  | ok a => rw [hr a rfl]; exact hf a v h
  | stuck => cases h
  | timeout => cases h

theorem Res.ofOption_mono {α} {o : Option α} : ∀ w, Res.ofOption o = .ok w → Res.ofOption o = .ok w :=
  fun _ => id

set_option hygiene false in
/-- Closes `lhs = .ok v → rhs = .ok v` where `rhs` is `lhs` with clock `m` in place of `n` in
recursive calls, using the induction hypotheses `ihc`, `ihl`, `iha` and `hn : n ≤ m`. -/
syntax "mono_step" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| mono_step) => `(tactic| first
      | exact id
      | (intro hk; cases hk)
      | exact ihc _ hn _ _ _
      | exact ihl _ hn _ _ _
      | exact iha _ hn _ _ _
      | (refine Res.bind_mono (ihl _ hn _ _) ?_; intro _ _; mono_step)
      | (refine Res.bind_mono (ihc _ hn _ _) ?_; intro _ _; mono_step)
      | (refine Res.bind_mono (fun _ => id) ?_; intro _ _; mono_step)
      | (split <;> mono_step))

/-- Clock monotonicity for the three mutually recursive functions, by induction on the clock. -/
theorem mono_aux (P : Prog) : ∀ n,
    (∀ m, n ≤ m → ∀ ρ c v, evalCode P n ρ c = .ok v → evalCode P m ρ c = .ok v) ∧
    (∀ m, n ≤ m → ∀ ρ e v, evalLet P n ρ e = .ok v → evalLet P m ρ e = .ok v) ∧
    (∀ m, n ≤ m → ∀ f vs v, applyVal P n f vs = .ok v → applyVal P m f vs = .ok v) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> intro m _ _ _ _ h <;> simp [evalCode, evalLet, applyVal] at h
  | succ n ih =>
    obtain ⟨ihc, ihl, iha⟩ := ih
    refine ⟨?_, ?_, ?_⟩ <;> intro m hm <;> obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩ <;>
      have hn : n ≤ m := by omega
    · intro ρ c v
      cases c <;> simp only [evalCode] <;> mono_step
    · intro ρ e v
      cases e
      case lit l => cases l <;> simp only [evalLet] <;> mono_step
      all_goals simp only [evalLet] <;> mono_step
    · intro f vs v
      cases f <;> cases vs <;> simp only [applyVal] <;> mono_step

theorem evalCode_mono {P : Prog} {n m : Nat} {ρ : Env} {c : Code .pure} {v : Val}
    (h : evalCode P n ρ c = .ok v) (hnm : n ≤ m) : evalCode P m ρ c = .ok v :=
  (mono_aux P n).1 m hnm ρ c v h

theorem evalLet_mono {P : Prog} {n m : Nat} {ρ : Env} {e : LetValue .pure} {v : Val}
    (h : evalLet P n ρ e = .ok v) (hnm : n ≤ m) : evalLet P m ρ e = .ok v :=
  (mono_aux P n).2.1 m hnm ρ e v h

theorem applyVal_mono {P : Prog} {n m : Nat} {f : Val} {vs : List Val} {v : Val}
    (h : applyVal P n f vs = .ok v) (hnm : n ≤ m) : applyVal P m f vs = .ok v :=
  (mono_aux P n).2.2 m hnm f vs v h

theorem evalDecl_mono {P : Prog} {n m : Nat} {c : Name} {v : Val}
    (h : evalDecl P n c = .ok v) (hnm : n ≤ m) : evalDecl P m c = .ok v := by
  revert h; unfold evalDecl
  split
  · split
    · split
      · exact fun h => evalCode_mono h hnm
      · exact id
    · exact id
  · exact id

end LcnfProof
